import collections,sys
from pathlib import Path
class Reader:
 def __init__(self,data):self.data=data;self.p=0
 def b(self):
  self.p+=1;return self.data[self.p-1]
 def raw(self,n):
  self.p+=n;return self.data[self.p-n:self.p]
 def n(self):
  x=self.b()
  if x<128:return x
  return (x&127)|(self.n()<<7)
 def opt(self,f):return f() if self.b() else None
 def ns(self):return tuple(self.n() for _ in range(self.n()))
 def string(self):return ''.join(map(chr,self.ns()))
 def integer(self):
  neg=self.b()
  return (1-2*neg)*int.from_bytes(self.raw(self.n()),'little')
 def block(self):return self.raw(self.n())
 def ty(self):
  off=self.p;k=self.b()
  if k==2:self.raw(2)
  elif k in (9,16):self.n()
  elif k==10:self.tylist()
  elif k in (11,12,27):self.n();self.ty()
  elif k in (14,15,17,18):self.ty()
  elif k==26:self.b()
  elif k==28:self.raw(8)
  elif k not in (0,1,3,4,5,6,7,13,19,21,22,23,24,25):raise ValueError('ty',k,self.p)
  return self.data[off:self.p]
 def tylist(self):return tuple(self.ty() for _ in range(self.n()))
 def loc(self):return self.string(),self.n(),self.n()
 def const(self):
  k=self.b()
  if k==0:return ()
  if k==1:return self.b()
  if k==2:return self.raw(2),self.integer()
  if k==3:return self.raw(8)
  if k==4:return self.n()
  if k==5:return self.integer()
  if k==6:return self.string()
  if k==7:return self.n(),self.n()
  if k==8:return self.raw(16)
  raise ValueError('const',k,self.p)
 def node(self):
  u,k,r,src=self.n(),self.b(),self.n(),self.ns()
  off=self.p;extra=None
  if k in (4,9,18,20,24,30,31,37,39):pass
  elif k==0:self.const()
  elif k==2:
   if self.b()==62:self.b()
  elif k in (3,29,35,38,45):self.b()
  elif k in (7,25,34):extra=self.n()
  elif k==8:extra=tuple((self.integer(),self.n()) for _ in range(self.n())),self.n()
  elif k in (10,11):extra=self.n(),self.opt(self.loc)
  elif k==12:self.raw(2);self.loc()
  elif k==13:self.b();self.loc()
  elif k==16:
   extra=self.n(),self.n()
   if self.b()==2:self.raw(8)
  elif k==17:extra=self.n(),self.n(),self.n()
  elif k in (19,21,23,26,43):extra=self.n(),self.n()
  elif k==22:self.loc()
  elif k==27:self.raw(2);self.ty();self.n()
  elif k==32:self.raw(2)
  elif k==40:
   if self.b():extra=self.n(),self.n()
  elif k==41:
   extra=self.n(),self.n()
   self.raw((8,0,8,16,16)[self.b()])
  elif k==42:
   extra=self.b()
   if extra==1:self.n()
  elif k==44:
   if self.b():self.b()
   else:self.string()
  else:raise ValueError('op',k,self.p)
  if extra is None:extra=self.data[off:self.p]
  ty=self.ty() if k in (2,3,4,10,12,17,20,21,22,23,24,25,29,30,32,35,44) or (k==42 and extra!=2) or (k==43 and extra[0]==3) else None
  return u,k,r,src,extra,ty
 def rgn(self):
  r,p,k=self.n(),self.opt(self.n),self.b()
  args=tuple((self.n(),self.ty(),self.b()) for _ in range(self.n()))
  decl=tuple((self.n(),self.n()) for _ in range(self.n()))
  return r,p,k,args,decl,self.ns(),self.n()
 def header(self):
  if self.data.startswith(b'UIRQ'):
   self.raw(6);sections={}
   for _ in range(7):
    t=self.b();sec=self.block();sections[t]=sec
   assert len(sections)==7
  assert self.raw(5)==b'UIRM\x14'
  self.roots=(self.n(),)+self.ns()
  self.sums={self.n():tuple(self.tylist() for _ in range(self.n())) for _ in range(self.n())}
  self.clos=tuple((tuple((self.ty(),self.b()) for _ in range(self.n())),self.ty()) for _ in range(self.n()))
  self.fns=self.n();return self
 def bodies(self):
  for i in range(self.fns):
   fn,name,res,root=self.n(),self.string(),self.ty(),self.n()
   nodes=[self.node() for _ in range(self.n())]
   rs=[self.rgn() for _ in range(self.n())]
   yield fn,name,res,root,nodes,rs
  assert self.p==len(self.data),(self.p,len(self.data))
def parse(path):return Reader(Path(path).read_bytes()).header()
if __name__=='__main__':
 for arg in sys.argv[1:]:
  x=parse(arg);print(arg,x.fns,len(x.sums),len(x.clos))
  c=collections.Counter();size=0
  for fn,name,res,root,nodes,rs in x.bodies():
   size+=len(nodes)
   by={nd[0]:nd for nd in nodes}
   reg={r[0]:r for r in rs}
   for u,k,r,src,e,t in nodes:
    if k!=19:continue
    cid,body=e
    _,_,_,args,_,stmts,term=reg[body]
    shot=tuple(by[v][1] for v in stmts)+(by[term][1],)
    c[shot]+=1
    if x.fns<200 and c[shot]<=2:print(name,cid,body,shot,reg[body],[by[v] for v in stmts+(term,)])
  print('nodes',size,'lambdas',sum(c.values()),c.most_common(8))
