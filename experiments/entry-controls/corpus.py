"""Small direct UIRM v20 induction and entry-site corpus."""
from pathlib import Path
import runpy, hashlib
Reader = runpy.run_path(str(Path(__file__).with_name("wire.py")))["Reader"]
U32, I32, U64, I64 = b"\2\2\1", b"\2\2\0", b"\2\3\1", b"\2\3\0"
BIG, BOOL = b"\5", b"\1"
ARR = b"\17"+I64
M = (1<<62)-1

def n(v):
    assert v>=0
    return bytes([v]) if v<128 else bytes([(v&127)|128])+n(v>>7)
def integer(v):
    raw=abs(v).to_bytes((abs(v).bit_length()+7)//8,"little")
    return n(int(v<0))+n(len(raw))+raw
def seq(items): return n(len(items))+b"".join(items)
def ids(items): return seq([n(x) for x in items])
def text(s): return ids(list(map(ord,s)))
def loc(line): return text("Entry.idr")+n(line)+n(2)
def module(roots,fns):
    return b"UIRM\x14"+n(roots[0])+ids(roots[1:])+b"\0\0"+seq(fns)
class Fn:
    def __init__(self,i,name,args,ret=BIG):
        self.i,self.name,self.ret=i,name,ret
        self.nodes,self.regions,self.used=[],{},0
        self.region(0,None,args)
    def region(self,r,parent,args=(),kind=3):
        formals=[]
        for t in args:
            formals.append(n(self.used)+t+n(int(t!=ARR)))
            self.used+=1
        self.regions[r]=[n(r)+(b"\0\0" if parent is None else b"\1"+n(parent)+n(kind))+seq(formals)+b"\0",[],None]
    def op(self,r,op,args,extra=b""):
        u=self.used
        self.used+=1
        self.nodes.append(n(u)+n(op)+n(r)+ids(args)+extra)
        if op in (8,9,11,13):
            assert self.regions[r][2] is None
            self.regions[r][2]=u
        elif op not in (0,2):self.regions[r][1].append(u)
        return u
    def c(self,r,x,t=BIG):return self.op(r,0,[],t+integer(x))
    def rust(self,r,s,args):return self.op(r,44,args,b"\0"+text("idris_rt_"+s)+BIG)
    def cmp(self,r,a,b):return self.op(r,44,[a,b],b"\1\11"+I32)
    def alu(self,r,code,a,b,t):return self.op(r,2,[a,b],n(code)+t)
    def jump(self,r,v,key,a,b):return self.op(r,8,[v],n(1)+integer(key)+n(a)+n(b))
    def call(self,r,fn,args,tail=True,line=None):
        return self.op(r,11 if tail else 10,args,n(fn)+(b"\0" if not line else b"\1"+loc(line))+(b"" if tail else self.ret))
    def done(self,r,u): self.op(r,9,[u])
    def emit(self):
        return n(self.i)+text(self.name)+self.ret+n(0)+seq(self.nodes)+seq([p+ids(ss)+n(t) for p,ss,t in self.regions.values()])

# Counter q recurs via big_pred and returns the remaining value after
# at most b decrements. A signed budget lets even the M+1 boundary run.
def counter(k,shape):
    paired=shape=="two"
    args=[BIG,BIG,I64] if paired else [BIG,I64]
    f=Fn(k,"counter",args)
    f.region(1,0);f.region(2,0);f.region(3,2);f.region(4,2)
    q,b=0,len(args)-1
    c=f.cmp(0,q,f.c(0,0))
    f.jump(0,c,1,2,1)
    def finish(r):
        f.done(r,f.rust(r,"big_add",[0,1]) if paired else q)
    finish(1)
    f.jump(2,f.alu(2,45,f.c(2,0,I64),b,BOOL),1,3,4)
    finish(4)
    b1=f.alu(3,25,b,f.c(3,1,I64),I64)
    q1=f.rust(3,"big_pred",[q])
    if shape=="nontail":
        x=f.call(3,k,[q1,b1],False,14)
        # Keep the ordinary call observable while the tail actual is pred(q).
        bias=f.op(3,3,[x],n(9)+I64)
        b1=f.alu(3,25,b1,bias,I64)
    tail=[q1,b1]
    if paired: tail.insert(1,f.rust(3,"big_pred",[1]))
    if shape in ("secondary","mixed-self"):
        f.region(5,3);f.region(6,3)
        f.jump(3,f.alu(3,43,b,f.c(3,2,I64),BOOL),1,5,6)
        f.call(5,k,tail,True,23)
        other=q if shape=="secondary" else f.rust(6,"big_sub",[q,f.c(6,3)])
        f.call(6,k,[other,b1])
    else:f.call(3,k,tail,True,19)
    return f.emit()

# Same two-lane progression and distinct logical/physical failures as order 03.
# An index advances one or three places while q decreases. The backing size
# must be checked even with numeric arguments proved small at every entry.
def window(k,stride,logical):
    f=Fn(k,"crossing",[BIG,BIG,BIG,ARR,I64],I64)
    for r,p in [(1,0),(2,0)]:f.region(r,p)
    f.jump(0,f.cmp(0,1,f.c(0,0)),1,2,1)
    f.done(1,4)
    r=2
    if logical:
        f.region(3,2);f.region(4,2)
        f.jump(2,f.cmp(2,0,2),-1,3,4)
        f.op(4,13,[],n(11)+loc(90))
        r=3
    ix=f.op(r,3,[0],n(9)+I64)
    size=f.op(r,30,[3],I64)
    at=f.op(r,12,[ix,size],n(1)+n(1)+loc(91)+I64)
    val=f.op(r,30,[3,at],I64)
    acc=f.alu(r,24,4,val,I64)
    p=f.rust(r,"big_add",[0,f.c(r,stride)])
    q=f.rust(r,"big_pred",[1])
    f.call(r,k,[p,q,2,3,acc])
    return f.emit()

def caller(i,k,kind,shape):
    if shape.startswith("window"):
        f=Fn(i,"start"+str(i),[U32,U32,U32,ARR],I64)
        p,q,l=[f.op(0,3,[z],n(8)+BIG) for z in range(3)]
        f.call(0,k,[p,f.rust(0,"nat_from_big",[q]),l,3,f.c(0,0,I64)])
        return f.emit()
    arg={"unknown":BIG,"signed":I32,"huge":U64,"wide":I64,"mixedwhere":BOOL,
         "natSigned":I32,"alternate":BOOL,"delayed":BIG}.get(kind,U32)
    f=Fn(i,"start"+str(i),[arg,BIG if kind in ("mixedwhere","badsecond","alternate") else U32,I64])
    def widen(v):return f.op(0,3,[v],n(8)+BIG)
    def nat(v):return f.rust(0,"nat_from_big",[v])
    if isinstance(kind,int):q=f.c(0,kind)
    elif kind in ("unknown","delayed"):q=0
    elif kind=="mixedwhere":q=f.op(0,4,[0,f.c(0,3),1],BIG)
    elif kind=="alternate":
        f.region(1,0);f.region(2,0)
        f.jump(0,0,1,1,2)
        f.call(1,k,[f.c(1,6),2],True,5)
        f.call(2,k,[1,2],True,6)
        return f.emit()
    elif kind in ("raw","signed","huge","wide"):q=widen(0)
    elif kind in ("pair","pairReverse"):
        qs=[nat(widen(0)),nat(widen(1))]
        q=f.rust(0,"big_add",qs if kind=="pair" else qs[::-1])
    elif kind=="sumOverflow":q=f.rust(0,"big_add",[nat(widen(0)),f.c(0,M)])
    elif kind=="sumInside":q=f.rust(0,"big_add",[nat(widen(0)),f.c(0,M-(2**32-1))])
    else:q=nat(widen(0))
    vs=[q,2]
    if shape=="two":vs.insert(1,1 if kind=="badsecond" else nat(widen(1)))
    if kind=="delayed":
        f.region(1,0,[BIG,I64],5)
        memo=f.op(0,21,vs,n(0)+n(1)+n(17)+BIG)
        f.done(0,f.op(0,22,[memo],loc(67)+BIG))
        f.call(1,k,[3,4],True,68)
    elif kind=="nonTailExternal":
        value=f.call(0,k,vs,False,34)
        f.done(0,f.rust(0,"big_add",[value,f.c(0,1)]))
    else:f.call(0,k,vs,True,32)
    return f.emit()
def corpus():
    cases=[
        ("nat32","take",["nat"]),("direct32","take",["raw"]),
        ("sum32","take",["pair"]),("sum32-reversed","take",["pairReverse"]),
        ("sum-exact","take",["sumInside"]),("sum-over","keep",["sumOverflow"]),
        ("signed-nat","take",["natSigned"]),("signed-direct","keep",["signed"]),
        ("u64","keep",["huge"]),("i64","keep",["wide"]),
        ("non-tail-incoming","take",["nonTailExternal"]),
        ("negative","keep",[-1]),("zero","take",[0]),("max","take",[M]),
        ("past-max","keep",[M+1]),("huge","keep",[2**96+7]),
        ("two-calls","take",["nat","pair"]),("mixed-last","keep",["nat","unknown"]),
        ("mixed-first","keep",["unknown","nat"]),
        ("exposed","keep",["nat"],"root"),("unknown","keep",["unknown"]),
        ("alternate","keep",["alternate"]),("unknown-where","keep",["mixedwhere"]),
        ("delayed","keep",["nat","delayed"]),
        ("self-nontail","keep",["nat"],"nontail"),("self-alternate","take",["nat"],"secondary"),
        ("mixed-self","keep",["nat"],"mixed-self"),
        ("all-lanes","take",["nat"],"two"),("unknown-lane","keep",["badsecond"],"two"),
        ("physical-window","keep",["nat"],"window"),
        ("logical-window","keep",["nat"],"window-limit"),
        ("stride-window","keep",["nat"],"window-stride"),
    ]
    for label,action,forms,*policy in cases:
        shape=policy[0] if policy else ""
        target=len(forms)
        callers=[caller(i,target,c,shape) for i,c in enumerate(forms)]
        worker=window(target,3 if shape.endswith("stride") else 1,shape.endswith("limit")) if shape.startswith("window") else counter(target,shape)
        yield label,action,module(list(range(target+int(shape=="root"))),callers+[worker])

if __name__=="__main__":
    here=Path(__file__).parent
    dest=here/"cases"
    dest.mkdir(exist_ok=True)
    for label,action,body in corpus():
        path=dest/(label+".uir")
        if path.exists(): assert path.read_bytes()==body
        else:path.write_bytes(body)
        x=Reader(body).header()
        parsed=list(x.bodies())
        assert all(sorted([i for r in rs for i,t,m in r[3]]+[u for u,*_ in ns])==list(range(len(ns)+sum(len(r[3]) for r in rs))) for fn,name,res,r,ns,rs in parsed)
        print(label,action,len(body),hashlib.sha256(body).hexdigest(),sep="\t")
