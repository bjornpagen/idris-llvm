"""Extract the closed recursive path from a saved, pre-allocation owner graph.
Use the native decoder, linkage verifier and printer as an independent check.
"""
from pathlib import Path
import hashlib,re,runpy,sys

assert __debug__
original=Path('../laid.txt').read_text()
assert hashlib.sha256(original.encode()).hexdigest()=='a08c3e8244a689fd20a8b3767a1642041fccae278e305586982631a2899293df'
def n(v):return bytes([v]) if 0<=v<128 else bytes([128|(v&127)])+n(v>>7)
def num(v):return b'\0\0' if v==0 else b'\0\1'+n(v)
def seq(xs):return n(len(xs))+b''.join(xs)
def ids(xs):return seq([n(x) for x in xs])
def string(s):return ids(list(map(ord,s)))
def ty(t):
    if t.startswith('sum#'):return n(9)+n(int(t[4:]))
    if t.startswith('ioarr<'):return n(15)+ty(t[6:-1])
    return {'i32':b'\2\2\0','i64':b'\2\3\0','u64':b'\2\3\1','u32':b'\2\2\1','bool':b'\1','big':b'\5','unit':b'\0'}[t]
def location(s):
    file,line,col=s.rsplit(':',2)
    return string(file.strip('"'))+n(int(line))+n(int(col))
def op(ins,t):
    a=ins.split()
    if a[0]=='const':
        if t=='bool':return 0,b'\1'+n(int(a[1]=='true'))
        if a[1].startswith('atom#'):return 0,b'\7'+b''.join(n(int(x)) for x in re.findall(r'\d+',a[1]))
        return 0,ty(t)+num(int(a[1].split('#')[1]))
    if a[0]=='ext_call':
        if a[1].startswith('@rust:'):return 44,b'\0'+string(a[1][6:])+ty(t)
        assert a[1]=='@builtin:idris_rt_big_cmp'
        return 44,b'\1\x09'+ty(t)
    if a[0].startswith('alu.'):return 2,n({'sle':46,'slt':45,'eq':43,'not':2,'max':54,'add':24,'ne':44}[a[0][4:]])+ty(t)
    if a[0]=='where':return 4,ty(t)
    if a[0]=='jump':return 7,n(int(a[1][1:]))
    if a[0]=='switch':
        arms=[num(int(x))+n(int(y)) for x,y in re.findall(r'(\d+)=>r(\d+)',ins)]
        return 8,seq(arms)+n(int(ins.split('default=>r')[1]))
    if a[0]=='tag':return 18,b''
    if a[0]=='cast.num_widen':return 3,n(8)+ty(t)
    if a[0]=='cast.num_narrow':return 3,n(9)+ty(t)
    if a[0]=='field':return 17,b''.join(n(int(i)) for i in re.findall(r'\d+',ins))+ty(t)
    if a[0]=='load':return 30,ty(t)
    if a[0]=='store':return 31,b''
    if a[0]=='guard':
        kind,loc=a[1].split('@')
        assert kind=='in_bounds!index_out_of_bounds'
        return 12,b'\1\1'+location(loc)+ty(t)
    if a[0]=='crash':
        kind,loc=a[1].split('@')
        assert kind=='premise_false'
        return 13,n(11)+location(loc)
    if a[0]=='con':return 16,b''.join(n(int(i)) for i in re.findall(r'\d+',ins))+n(int('static' in a))
    if a[0]=='return':return 9,b''
    if a[0] in ('call','tail_call'):
        f,loc=a[1].split('@')
        tail=a[0]=='tail_call'
        return (11 if tail else 10),n(int(f[1:]))+b'\1'+location(loc)+(b'' if tail else ty(t))
    raise ValueError(ins)
def block(k,name,ret,body):
    ops=[];regions=[]
    for group in re.finditer(r'^  r(\d+)\[(fn|arm|join)\](?:\^r(\d+))?\((.*?)\):\n((?:    [^\n]+\n)+)',body,re.M):
        idx=int(group[1])
        params=[]
        for v,mode,t in re.findall(r'v(\d+) : (own|borrow|uniq) ([^, ]+)',group[4]):
            params.append(n(int(v))+ty(t)+n(['borrow','own','uniq'].index(mode)))
        for row in group[5].splitlines():
            if row.startswith('    stmts '):
                stmts=list(map(int,re.findall(r'v(\d+)',row)))
                decl=[n(int(i))+n(int(k)) for i,k in re.findall(r'(\d+)=>r(\d+)',row)]
            else:
                v,ins,t=re.fullmatch(r'    v(\d+) = (.+) : (\S+)',row).groups()
                src=re.search(r' \((v\d+(?:, v\d+)*)\)$',ins)
                args=list(map(int,re.findall(r'v(\d+)',src[1]))) if src else []
                opcode,payload=op(ins[:src.start()] if src else ins,t)
                ops.append(n(int(v))+n(opcode)+n(idx)+ids(args)+payload)
        par=b'\1'+n(int(group[3])) if group[3] else b'\0'
        regions.append(n(idx)+par+n({'fn':0,'join':1,'arm':3}[group[2]])+seq(params)+seq(decl)+ids(stmts)+n(int(v)))
    assert len(ops)==body.count(' = ')
    return n(int(k))+string(name)+ty(ret)+n(0)+seq(ops)+seq(regions)
def fixtures():
    order=['159','157','158','211','212','145','86','160','146','87','147','88','149','89','91','161','162','163']
    order=order[:3]+order[5:]+order[3:5]
    sums=[l for l in original.splitlines() if re.match('sum #(2|4|5|6|13|15|17) = ',l)]
    fns={k:full for full,k in re.findall(r'^(fn f(\d+) [^}]+\})',original,re.M)}
    def render(order,edit={}):
        raw='\n'.join(['; roots f159 ',*sums,*[edit[k] if k in edit else fns[k] for k in order]])+'\n'
        return re.sub(r'\bf(\d+)(?=[@ ])',lambda m:'f'+str(order.index(m[1])),raw)
    yield 'original',render(order)
    yield 'permuted',re.sub(r'@idr_\S+ ',lambda m:'@t'+hashlib.sha256(m[0].encode()).hexdigest()+' ',render(order[:1]+order[1:-2][::-1]+order[-2:]))
    def change(k,*edits):
        s=fns[k]
        for old,new in edits:
            assert s.count(old)==1,(k,old,s.count(old))
            s=s.replace(old,new)
        return render(order,{k:s})
    yield 'signed',change('159',('v2 = cast.num_widen (v8)','v2 = cast.num_widen (v12)'))
    yield 'client',change('158',('v1 = alu.eq','v1 = alu.ne'))
    yield 'wide',change('159',('v2 = cast.num_widen (v8)','v16 = const u64#0 : u64\n    v2 = cast.num_widen (v16)'))
    yield 'first',change('159',('v7 = const big#0','v7 = const big#1'))
    yield 'limit',change('159',('v11, v14, v7, v2, v13','v2, v14, v7, v2, v13'))
    yield 'version',change('159',('v11, v3, v4','v11, v14, v4'))
    yield 'effect',change('159',('v4 = alu.add','v16 = call f86@Main.idr:57:25 (v11, v3, v7, v12) : sum#4\n    v4 = alu.add'),('stmts [v2, v3]','stmts [v2, v3, v16]'),('v11, v3, v4','v11, v16, v4'))
    yield 'seed',change('211',('v19, v22, v21, v20, v12, v24','v19, v21, v22, v20, v12, v24'))
    yield 'polarity',change('212',('switch [0=>r2]', 'switch [1=>r2]'))
    yield 'handoff',change('212',('v3, v4, v5, v8, v6','v3, v5, v4, v8, v6'))
    yield 'resume',change('157',('v2 = const big#0', 'v2 = const big#1'))
    yield 'resumeN',change('157',('v3, v5, v0, v4','v2, v5, v0, v4'))
    yield 'old',change('157',('v3, v5, v0, v4','v3, v5, v5, v4'))
    yield 'owner',change('163',('v18 : uniq','v18 : own'))
    yield 'dispatch',change('86',('v3 = alu.slt','v3 = alu.eq'))
    yield 'reader',change('145',('v3 = alu.slt','v3 = alu.sle'))
    yield 'logical',change('87',('v6 = alu.slt','v6 = alu.eq'))
    yield 'negative',change('146',('v9 = alu.sle','v9 = alu.slt'))
    yield 'skip',change('146',('const i64#0','const i64#1'))
    yield 'choice',change('145',('v20 = con sum#15.c0','v20 = con sum#15.c1'))
    yield 'edge',change('86',('v25, v28, v27, v26, v30','v27, v28, v25, v26, v30'))
    yield 'index',change('89',('v3 = cast.num_narrow (v12)','v14 = const big#0 : big\n    v3 = cast.num_narrow (v14)'))
    yield 'write',change('89',('v10 = store (v2, v9, v13)','v14 = const i64#0 : i64\n    v10 = store (v2, v9, v14)'))
    yield 'order',change('160',('v3 = alu.slt','v3 = alu.eq'))
    yield 'branch',change('161',('switch [0=>r2]','switch [1=>r2]'))
    yield 'read',change('162',('v2, v6, v3','v2, v6, v4'))
    yield 'destination',change('163',('v0 = call','v20 = ext_call @rust:idris_rt_big_pred (v15) : big\n    v0 = call'),('v13, v18, v15, v17','v13, v18, v20, v17'),('stmts [v0, v1, v3, v6]','stmts [v20, v0, v1, v3, v6]'),('decls [3=>r1]','decls [4=>r1]'))
    yield 'alias',change('163',('v13, v0, v14, v16','v13, v18, v14, v16'))
    yield 'payload',change('163',('v13, v18, v15, v17','v13, v18, v15, v16'))
    yield 'step',change('163',('const big#1','const big#2'))
    yield 'pred',change('163',('big_pred (v14)','big_pred (v15)'))
    yield 'bound',change('163',('v13, v1, v3, v19','v19, v1, v3, v13'))
    yield 'zero',change('163',('v13, v1, v3, v19','v13, v1, v5, v19'))
    yield 'poison',change('163',('v3 = ext_call','v20 = call f86@Main.idr:58:16 (v13, v1, v5, v16) : sum#4\n    v3 = ext_call'),('stmts [v0, v1, v3, v6]','stmts [v0, v1, v20, v3, v6]'),('decls [3=>r1]','decls [4=>r1]'),('v13, v1, v3, v19','v13, v20, v3, v19'))
    def extra(number,name,*edits):
        text=fns[number]
        new=text.replace('fn f'+number+' ', 'fn f1001 ').replace(' @idr_', ' @'+name+'_')
        for before,after in edits:
            assert new.count(before)==1
            new=new.replace(before,after)
        return render(order+['1001'],{'1001':new})
    yield 'sharedFirst',extra('159','secondCaller')
    yield 'sharedSecond',extra('211','secondTail')
    yield 'unrelated',extra('157','unrelated')
    shadow=extra('145','otherReader',('v3 = alu.slt','v3 = alu.sle'))
    right=shadow.split('fn f13 ')[1].split('}')[0]
    assert right.count('call f3@')==1
    yield 'redirect',shadow.replace(right,right.replace('call f3@','call f18@'))
    # Body unchanged except for the addition of an unused formal. Every old
    # caller still has its original definition, and its signature is now stale.
    yield 'signature',change('158',('v6 : uniq sum#4):','v6 : uniq sum#4, v9 : own i64):'))
    ordinary=fns['159'].replace('call f211@','call f160@').replace('v7, v2, v13)','v7, v2)')
    assert 'f211@' not in ordinary
    yield 'prior',render(order[:-2],{'159':ordinary})

def build(text):
    sums=[]
    for k,s in re.findall(r'^sum #(\d+) = (.+)$',text,re.M):
        cs=[seq([ty(t) for t in row.strip('()').split(', ') if t]) for row in s.split(' | ')]
        sums.append(n(int(k))+seq(cs))
    blocks=[block(*m) for m in re.findall(r'^fn f(\d+) @(\S+) -> (\S+) \[root=r0\] \{\n([^}]+)\}',text,re.M)]
    assert len(blocks) in (16,18,19)
    return b'UIRM\x14'+n(0)+ids([])+seq(sums)+n(0)+seq(blocks)

if sys.argv[1]=='make':
    rd=runpy.run_path('../wire.py')['parse']
    for case,text in fixtures():
        p=Path(case+'.uir')
        p.write_bytes(build(text))
        assert len(list(rd(p).bodies()))==sum(l.startswith('fn f') for l in text.splitlines())
elif sys.argv[1]=='compare':
    expected=next(fixtures())[1]
    def same(t):
        return [l for l in t.splitlines() if l.strip() and not l.startswith(';')]
    got=Path('observed.txt').read_text()
    assert same(expected)==same(got)
    print('Original eighteen printed bodies and declarations agree with laid.txt after relocation.')
else:raise ValueError(sys.argv)
