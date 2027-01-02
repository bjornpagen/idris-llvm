"""Rebuild the closed path from the saved predecessor, before the owner offer.
Use the native decoder, linkage verifier and printer as an independent check.
"""
from pathlib import Path
import hashlib,re,runpy,sys

assert __debug__
laid=Path('../laid.txt').read_text()
assert hashlib.sha256(laid.encode()).hexdigest()=='a08c3e8244a689fd20a8b3767a1642041fccae278e305586982631a2899293df'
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

original=Path('calls.txt').read_text()
assert hashlib.sha256(original.encode()).hexdigest()=='9cd05a1988aae15e6552b0feadc2f0700c222bf951d786a1da536b8f036525e2'
order=['159','157','158','145','86','160','146','87','147','88','149','89','91','161','162','163','148','151']
def render(text, order, edit={}):
    sums=[l for l in text.splitlines() if re.match('sum #(2|4|5|6|13|15|17|21) = ',l)]
    fns={k:full for full,k in re.findall(r'^(fn f(\d+) [^}]+\})',text,re.M)}
    raw='\n'.join(['; roots f157',*sums,*[edit.get(k,fns.get(k)) for k in order if edit.get(k,fns.get(k))]])+'\n'
    return re.sub(r'\bf(\d+)(?=[@ ])',lambda m:'f'+str(order.index(m[1])),raw)

def fixtures():
    yield 'original',render(original,order)
    def change(k,*edits):
        s=re.search(r'^fn f'+k+r' [^}]+\}',original,re.M)[0]
        for old,new in edits:
            assert s.count(old)==1,(k,old,s.count(old))
            s=s.replace(old,new)
        return render(original,order,{k:s})
    shuffled=order[:2]+order[2:][::-1]
    yield 'permuted',re.sub(r'@idr_\S+ ',lambda m:'@t'+hashlib.sha256(m[0].encode()).hexdigest()+' ',render(original,shuffled))
    yield 'signed',change('159',('v2 = cast.num_widen (v8)','v2 = cast.num_widen (v12)'))
    yield 'client',change('158',('v5 = alu.eq','v5 = alu.ne'))
    yield 'limit',change('159',('v11, v14, v7, v2','v2, v14, v7, v2'))
    yield 'version',change('159',('v11, v3, v4','v11, v14, v4'))
    yield 'write',change('163',('v15, v2, v16, v18','v15, v2, v16, v0'))
    yield 'step',change('163',('const big#1','const big#2'))
    yield 'bound',change('163',('v15, v3, v5, v20','v20, v3, v5, v20'))
    yield 'index',change('89',('v3 = cast.num_narrow (v12)','v14 = const big#0 : big\n    v3 = cast.num_narrow (v14)'))
    yield 'poison',change('163',('v5 = ext_call','v21 = call f86@Main.idr:58:16 (v15, v3, v7, v18) : sum#4\n    v5 = ext_call'),('stmts [v0, v1, v2, v3, v5, v8]','stmts [v0, v1, v2, v3, v21, v5, v8]'),('decls [5=>r1]','decls [6=>r1]'),('v15, v3, v5, v20','v15, v21, v5, v20'))
    shadow=re.search(r'^fn f86 [^}]+\}',original,re.M)[0].replace('fn f86 @idr_', 'fn f1001 @shadow_').replace('v3 = alu.slt','v3 = alu.eq')
    caller=re.search(r'^fn f163 [^}]+\}',original,re.M)[0].replace('v2 = call f86@','v2 = call f1001@')
    yield 'redirect',render(original,order+['1001'],{'1001':shadow,'163':caller})
def build(text):
    sums=[]
    for k,s in re.findall(r'^sum #(\d+) = (.+)$',text,re.M):
        cs=[seq([ty(t) for t in row.strip('()').split(', ') if t]) for row in s.split(' | ')]
        sums.append(n(int(k))+seq(cs))
    blocks=[block(*m) for m in re.findall(r'^fn f(\d+) @(\S+) -> (\S+) \[root=r0\] \{\n([^}]+)\}',text,re.M)]
    assert len(blocks) in (16,18,19)
    return b'UIRM\x14'+n(1)+ids([])+seq(sums)+n(0)+seq(blocks)

if sys.argv[1]=='make':
    rd=runpy.run_path('../wire.py')['parse']
    for case,text in fixtures():
        p=Path(case+'.uir')
        p.write_bytes(build(text))
        reader=rd(p)
        assert reader.roots==(1,)
        fs=list(reader.bodies())
        assert len(fs)==sum(l.startswith('fn f') for l in text.splitlines())
        print(case,len(fs),sum(len(row[4]) for row in fs),p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())
elif sys.argv[1]=='compare':
    def lines(t):return [l.strip() for l in t.splitlines() if l.strip()]
    before=lines(next(fixtures())[1])
    after=lines(render(laid,order+['211','212']))
    assert before==lines(Path('original.prior.txt').read_text())
    assert after==lines(Path('original.before.txt').read_text())
    print('Verified 18 original and 18 offered bodies with declarations, locations and root after relocation.')
else:raise ValueError(sys.argv)
