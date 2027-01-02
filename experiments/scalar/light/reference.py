"""Compare native-printed checked graphs at the original callback boundary.
Only the closed opcode fragment encountered in the fixture is modeled.
"""
from dataclasses import dataclass
from itertools import permutations
from itertools import product
from pathlib import Path
import collections, re, sys

@dataclass
class Body:
    ret:str
    root:str
    regions:dict
    types:dict
    nodes:dict
    @property
    def params(self):return self.regions[self.root][0]
    def shape(self):return [self.types[v] for v in self.params]

def parse(text):
    functions={}
    for m in re.finditer(r"^fn (f\d+) @\S+ -> (\S+) \[root=(r\d+)\] \{\n([^}]+)\}",text,re.M):
        f=functions[m[1]]=Body(m[2],m[3],{},{},{})
        for line in m[4].splitlines():
            arm=re.fullmatch(r'  (r\d+)\[[^\]]+\](?:\^r\d+)?\((.*)\):',line)
            if arm:
                args=re.findall(r'(v\d+) : (\w+ \S+?)(?=, |$)',arm[2])
                f.types.update(args)
                seq=[]
                f.regions[arm[1]]=[list(dict(args)),seq]
            elif line.startswith('    stmts '):
                seq.extend(re.findall(r'v\d+',line.split(']')[0]))
            elif line.strip():
                ident,ins,ty=re.fullmatch(r'    (v\d+) = (.+) : (\S+)',line).groups()
                if ins.startswith(('return ','tail_call ','crash ','jump ','switch ')):seq.append(ident)
                src=re.search(r' \((v\d+(?:, v\d+)*)\)$',ins)
                f.nodes[ident]=(ins[:src.start()] if src else ins,src[1].split(', ') if src else [],ty)
    roots=re.findall(r'f\d+',text.splitlines()[0])
    sums={'sum#'+i:[tuple(filter(None,x.strip('()').split(', '))) for x in row.split(' | ')]
          for i,row in re.findall(r'^sum #(\d+) = (.*)$',text,re.M)}
    return functions,sums,roots

def target(op):
    m=re.match(r'(?:tail_)?call (f\d+p?)@',op)
    if m:return m[1]

class Trap(Exception):
    pass

def integer(x):
    return (x + 2**63) % 2**64 - 2**63

def evaluate(fs, entry, callback, sample):
    count, h, n, words, missing = sample
    mem = list(words)
    visits = []
    activity = []
    def call(name, args):
        if name == callback:
            return ('callback', *args)
        f = fs[name]
        assert len(args) == len(f.params)
        env = dict(zip(f.params,args))
        def get(x):
            if x in env:
                return env[x]
            assert f.nodes[x][0].startswith(('alu.', 'const ', 'where'))
            return value(x)
        def value(x):
            op,src,ty = f.nodes[x]
            a = [get(v) for v in src]
            if target(op):
                return call(target(op),a)
            if op.startswith('const atom#'):
                s,c = op.split('#')[1].split('.')
                return ('sum#'+s,int(c))
            if op in ('const true','const false'):return int(op=='const true')
            if op.startswith('const '):return int(op.split('#')[1])
            if op == 'alu.eq':return int(a[0]==a[1])
            if op == 'alu.ne':return int(a[0]!=a[1])
            if op == 'alu.slt':return int(a[0]<a[1])
            if op == 'alu.sle':return int(a[0]<=a[1])
            if op == 'alu.not':return int(not a[0])
            if op == 'alu.max':return max(a)
            if op == 'alu.add':
                assert ty=='i64'
                return integer(sum(a))
            if op == 'where':return a[1] if a[0] else a[2]
            if op == 'cast.num_widen':
                assert ty=='big' and integer(a[0])==a[0]
                return a[0]
            if op == 'cast.num_narrow':
                assert ty=='i64'
                return integer(a[0])
            if op == 'ext_call @builtin:idris_rt_big_cmp':
                return int(a[0]>a[1])-int(a[0]<a[1])
            if op.startswith('ext_call @rust:'):
                activity.append((op,*a))
                if op.endswith('big_add'):return sum(a)
                if op.endswith('big_pred'):
                    assert a[0]>0
                    return a[0]-1
                raise AssertionError(op)
            if op == 'tag':return a[0][1]
            if op.startswith('con '):
                s,c=op.split()[1].split('.c')
                return (s,int(c),*a)
            if op.startswith('field '):
                s,c,i=op.split()[1].replace('.c','.').split('.')
                assert a[0][:2]==(s,int(c))
                return a[0][2+int(i)]
            if op == 'load' and len(a)==1:
                assert a==['allocation']
                return len(mem)
            if op.startswith('guard in_bounds!'):
                if not (0 <= a[0] < a[1]):
                    raise Trap(op,a[0],a[1])
                return a[0]
            if op in ('load','store'):
                assert a[0]=='allocation' and 0 <= a[1] < len(mem)
                action=(op,*a[1:])
                visits.append(action)
                if op=='load':return mem[a[1]]
                activity.append(action)
                mem[a[1]]=a[2]
                return ()
            if op.startswith('switch '):
                arms=dict((int(k),v) for k,v in re.findall(r'(\d+)=>(r\d+)',op))
                return block(arms.get(a[0],op.split('default=>')[1]),[])
            if op.startswith('jump '):return block(op.split()[1],a)
            if op.startswith('crash '):raise Trap(op)
            if op=='return':return a[0]
            raise AssertionError(op)
        def block(r,args):
            params,seq=f.regions[r]
            assert len(args)==len(params)
            env.update(zip(params,args))
            for x in seq[:-1]:
                env[x]=value(x)
            return value(seq[-1])
        return block(f.root,args)

    shape=('sum#6',0)
    child=('sum#5',0,shape) if missing else ('sum#5',1,shape,'allocation')
    owner=('sum#4',0,len(mem),77,child)
    try:
        result=call(entry,[n,count,h,owner,int(h==0)])
    except Trap as error:
        result=('trap',*error.args)
    return (result,tuple(mem),tuple(activity)),visits

def cases():
    for n in range(1,5):
        for words in permutations(range(n)):
            yield words[0],words[0],n,words,False
    for size,n,h,missing in product((0,2,5),(-1,0,1,5),(-1,0,1,3,4),(False,True)):
        yield h,h,n,tuple(range(10,10+size)),missing
    for high in (-(2**63),-2**62-1,2**62,2**63-1):
        yield high,high,2**64,(0,1,2),False
    yield 2**63-1,1,5,(1,2,3),False
    yield 3,3,4,(3,1,0,2),False

def bad_sign(fs,entry,callback):
    import copy
    wrong=copy.deepcopy(fs)
    f=wrong[entry]
    test,=[i for i,(op,src,_) in f.nodes.items() if op=='alu.max' and src[0] in f.params and
           any(a.startswith('switch ') and bs==[i] for a,bs,_ in f.nodes.values())]
    _,[x,z],_=f.nodes[test]
    branch,=[i for i,(a,bs,_) in f.nodes.items() if a.startswith('switch ') and bs==[test]]
    f.nodes[branch][1][0]=x
    sample=(-1,-1,1,(17,8),False)
    a=evaluate(fs,entry,callback,sample)
    b=evaluate(wrong,entry,callback,sample)
    assert a[0][0][0]=='callback' and a[0][0][3]==17 and b[0][0][0]=='trap'
    print('signed false nonzero: -1, N=1, [17,8]',a[0][0][:4],b[0][0])

def check(directory,name):
    before,after,ref,bad=[parse((directory/f'{name}.{kind}.txt').read_text())
                          for kind in ('before','after','reference','stale')]
    fs,sums,roots=before
    assert roots==['f1']
    entry='f0'  # private caller inside the lifted test subject, not an external entry
    resume,=[target(o) for o,_,_ in fs[entry].nodes.values() if o.startswith('tail_call ')]
    callback,=[target(o) for o,_,_ in fs[resume].nodes.values() if o.startswith('tail_call ')]
    helper,=[target(o) for o,_,_ in fs[entry].nodes.values() if o.startswith('call ')]
    second,=[target(o) for o,_,_ in fs[helper].nodes.values() if o.startswith('tail_call ')]
    survivors=fs.keys()-{helper,second}
    assert len(fs[helper].nodes)+len(fs[second].nodes)==22
    for variant,types,starts in (after,ref,bad):
        assert starts==roots and types==sums and variant.keys()==survivors
        assert [k for k in survivors if variant[k]!=fs[k]]==[entry]
    assert all(len(fs[k].nodes)==len(variant[k].nodes) for k in survivors if k!=entry)
    root=after[0][entry]
    assert len(root.regions)==5 and len(fs[entry].regions)==3
    assert len(root.nodes)==(20 if name=='signed' else 18) and len(fs[entry].nodes)==11
    assert all('idris_rt_big_cmp' not in op and 'idris_rt_big_add' not in op for op,_,_ in root.nodes.values())
    if name=='signed':bad_sign(after[0],entry,callback)
    result=collections.Counter()
    for sample in cases():
        a,b,c,d=[evaluate(code,entry,callback,sample) for code,_,_ in (before,after,ref,bad)]
        fold=('ext_call @rust:idris_rt_big_add',0,1)
        events=a[0][2]
        assert events.count(fold)<=1
        norm=(*a[0][:2],tuple(e for e in events if e!=fold))
        if fold in events:result['folded']+=1
        assert (norm,a[1])==c, (name,sample,'explicit reread',a,c)
        assert norm==b[0], (name,sample,'carry',a,b)
        if a[1]!=b[1]:
            assert a[1]==b[1]+[('load',0)] and a[0][0][0]=='callback'
            result['one_read_saved']+=1
        if a[0][0][0]=='trap':result['trap']+=1
        if d[0]!=norm:result['stale_exposed']+=1
        result['matched']+=1
    assert result['folded']==71 and result['one_read_saved'] and result['trap'] and result['stale_exposed']
    assert sample==(3,3,4,(3,1,0,2),False)
    assert a[0][0][3]==b[0][0][3]==2 and d[0][0][3]==3
    print(name,*[f'{k}={v}' for k,v in sorted(result.items())],'witness=2/2/3')

if __name__=='__main__':
    assert __debug__
    for name in ('original','permuted','signed','client'):
        check(Path(__file__).resolve().parent,name)
