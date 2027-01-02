"""Independent evaluator for the scalar/array portion of this fixed UIRM test set.
No frame operations, allocation policy, reference-count emulation or native CPU claims.
"""
from pathlib import Path
import hashlib, csv, runpy, sys
home=Path(__file__).resolve().parent
lib=runpy.run_path(str(home/'corpus.py'))
Reader,corpus,M,ARR,I64,BIG,U32 = [lib[k] for k in ('Reader','corpus','M','ARR','I64','BIG','U32')]
assert __debug__

class Crash(Exception): pass

def cast(t,x):
    if t[:1]==b'\2':
        w=8<<t[1]
        x=x % (1<<w)
        if t[2]==0 and x>=1<<(w-1): x-=1<<w
    return x
def compute(k,src,e,t):
    if k==0:
        c=Reader(e).const()
        return cast(e[:3],c[1]) if e[0]==2 else c
    if k==2:
        if e[0]==2:return int(not src[0])
        a,b=src
        value={24:a+b,25:a-b,26:a*b,36:a&b,37:a|b,38:a^b,
               43:a==b,44:a!=b,45:a<b,46:a<=b,47:a<b,48:a<=b,54:max(a,b)}[e[0]]
        return cast(t,int(value))
    if k==3:
        assert e[0] in (0,1,2,7,8,9)
        return cast(t,src[0])
    if k==4:
        return src[1] if src[0] else src[2]
    if k==44:
        if e==b"\1\11":return (src[0]>src[1])-(src[0]<src[1])
        name=Reader(e[1:]).string()
        if name=='idris_rt_big_pred':return max(0,src[0]-1)
        if name=='idris_rt_nat_from_big':return max(0,src[0])
        if name=='idris_rt_big_sub':return src[0]-src[1]
        if name=='idris_rt_big_add':return src[0]+src[1]
        if name=='idris_rt_small_word':return (src[0]+(1<<62))%(1<<63)-(1<<62)
        if name in ('idris_rt_big_from_int_s','idris_rt_big_from_int_u','idris_rt_big_to_int'):return cast(t,src[0])
        raise AssertionError(name)
    if k==30:
        if len(src)==1:return len(src[0])
        assert 0<=src[1]<len(src[0]),("unchecked access",src)
        return src[0][src[1]]
    if k==12:
        assert e[0]==1
        if not 0<=src[0]<src[1]:raise Crash(e[1],Reader(e[2:]).loc())
        return src[0]
    if k==13:raise Crash(e[0],Reader(e[1:]).loc())
    if k in (37,38):return ()
    raise AssertionError((k,src,e,t))

def parse(data):
    rd=Reader(data).header()
    fns={fn:(rt,{n[0]:n for n in ns},{r[0]:r for r in rs}) for fn,_,_,rt,ns,rs in rd.bodies()}
    return [fns[i] for i in rd.roots], fns
def call(fn,args,fns):
    root,by,blocks=fn
    env={}
    def val(u):
        _,op,_,src,meta,ty=by[u]
        args=[read(v) for v in src]
        if op==10:return call(fns[meta[0]],args,fns)
        return compute(op,args,meta,ty)
    def read(u):
        if u in env:return env[u]
        assert by[u][1] in (0,2,3,4),('unbound',u)
        return val(u)
    at=root
    while True:
        _,_,_,formals,_,stmts,term=blocks[at]
        assert len(args)==len(formals)
        for (u,t,_),v in zip(formals,args):env[u]=cast(t,v)
        for u in stmts:env[u]=val(u)
        _,op,_,us,meta,ty=by[term]
        args=[read(u) for u in us]
        if op==7:at=meta
        elif op==8:
            choices,default=meta
            at=next((r for k,r in choices if args[0]==k),default);args=[]
        elif op==9:return args[0] if args else ()
        elif op==11:
            at,by,blocks=fns[meta[0]]
            env={}
        elif op==13:compute(op,args,meta,ty)
        else:raise AssertionError(op)

def points(tys):
    if tys[-1]==ARR:
        for p,q,n,size in [(0,0,0,0),(3,0,0,0),(0,3,3,3),(0,3,3,2),(1,3,3,4),
                           (2,3,9,7),(1,3,9,8),(1,3,9,9),(0,1,0,0),(0,1,1,0),
                           ((1<<32)-1,1,1,4), (2,2,3,3),(0,2,1,1)]:
            yield (p,q,n,tuple(range(11,11+size)))
    else:
        assert tys[-1]==I64
        values=[-1,0,1,2,3,4,(1<<31)-1,1<<31,(1<<32)-1,M,M+1,(1<<63)-1,1<<63,(1<<64)-1,2**95+19,-(2**98)+9]
        for j,v in enumerate(values):
            a=cast(tys[0],v) if tys[0]!=b'\1' else j%2
            b=cast(tys[1],values[-1-j]) if len(tys)==3 else None
            for budget in (0,1,3):
                yield (a,b,budget) if len(tys)==3 else (a,budget)

def observed(fn,args,fns):
    try:return "return "+str(call(fn,args,fns))
    except Crash as err:return "crash "+str(err.args)

def expected(name,root,args):
    # Direct answer for each public argument tuple, independent of wire ops.
    if name.endswith("-window"):
        start,count,limit,array=args
        step=3 if name=="stride-window" else 1
        total=0
        for pos in range(start,start+count*step,step):
            if name=="logical-window" and pos>=limit:
                raise Crash(11,("Entry.idr",90,2))
            if pos>=len(array):
                raise Crash(1,("Entry.idr",91,2))
            total+=array[pos]
        return total
    a,budget=args[0],args[-1]
    b=args[1] if len(args)>2 else None
    if name in ("sum32","sum32-reversed") or (name=="two-calls" and root==1):q=a+b
    elif name=="sum-exact":q=M-((1<<32)-1)+a
    elif name=="sum-over":q=M+a
    elif name=="signed-nat":q=max(0,a)
    elif name=="negative":q=-1
    elif name=="zero":q=0
    elif name=="max":q=M
    elif name=="past-max":q=M+1
    elif name=="huge":q=(1<<96)+7
    elif name=="alternate":q=6 if a else b
    elif name=="unknown-where":q=3 if a else b
    else:q=a
    if name=="self-alternate":return q-int(q>0 and budget>=2)
    if name=="mixed-self":
        for when in range(budget,0,-1):
            if q<=0:break
            q-=1 if when==2 else 3
        return q
    turns=max(0,min(q,budget))
    answer=q-turns
    if name in ("all-lanes","unknown-lane"):return answer+(max(0,b-turns) if turns else b)
    return answer+int(name=="non-tail-incoming")
def oracle(name,i,args):
    try:return "return "+str(expected(name,i,args))
    except Crash as err:return "crash "+str(err.args)

def verify(label=None):
    target=home/label if label else None
    total=crashes=0
    for name,action,raw in corpus():
        if name in ('delayed','self-nontail'):continue
        versions=[parse(raw)]
        if target:
            versions.extend(parse((target/t/name/'output.uir').read_bytes()) for t in ('ref','trial'))
        digest=hashlib.sha256();rows=errors=0
        for i,(root,by,rs) in enumerate(versions[0][0]):
            tys=[a[1] for a in rs[root][3]]
            for args in points(tys):
                got=[oracle(name,i,args)]+[observed(roots[i],args,fs) for roots,fs in versions]
                assert len(set(got))==1,(name,i,args,got)
                digest.update(repr((i,args,got[0])).encode())
                rows+=1;errors+=int(got[0].startswith('crash'))
        total+=rows;crashes+=errors
        yield [name,rows,errors,digest.hexdigest()]
    print("Total observations",total,"including exact crashes",crashes,file=sys.stderr)
if __name__=='__main__':
    emit=csv.writer(sys.stdout,delimiter="\t",lineterminator="\n").writerow
    emit(['case','points','crashes','answers_sha256'])
    for line in verify(*sys.argv[1:]): emit(line)
