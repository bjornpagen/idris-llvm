"""Stand-alone signed immediate boundary question. This is outside the 32-case gate."""
from pathlib import Path
import sys, runpy
home=Path(__file__).resolve().parent
lib=runpy.run_path(str(home/'corpus.py'))
sem=runpy.run_path(str(home/'semantic.py'))
Fn,BIG,I64,BOOL,M=[lib[k] for k in ('Fn','BIG','I64','BOOL','M')]

def module():
    f=Fn(0,'fromWord',[I64,I64])
    signed=f.rust(0,'small_word',[0])
    q=f.rust(0,'nat_from_big',[signed])
    f.call(0,1,[q,1],True,50)
    g=Fn(1,'remaining',[BIG,I64])
    for r,parent in [(1,0),(2,0),(3,2),(4,2)]:g.region(r,parent)
    g.jump(0,g.cmp(0,0,g.c(0,0)),1,2,1)
    g.jump(2,g.alu(2,45,g.c(2,0,I64),1,BOOL),1,3,4)
    for r in (1,4):
        g.done(r,g.rust(r,'big_add',[0,g.c(r,M)]))
    q1=g.rust(3,'big_pred',[0])
    b1=g.alu(3,25,1,g.c(3,1,I64),I64)
    g.call(3,1,[q1,b1],True,52)
    return lib['module']([0],[f.emit(),g.emit()])

def check(paths):
    versions=[sem['parse'](b) for b in [module(),*[Path(p).read_bytes() for p in paths]]]
    print('x','budget','formula','input',*['result'+str(i+1) for i in range(len(paths))],sep='\t')
    match=True
    for x in (0,1,M,M+1,2*M+1,-(M+1),-(M+2),-(2*M+2)):
        signed=int.from_bytes(((x<<1)%(1<<64)).to_bytes(8,'little'),'little',signed=True)>>1
        for n in (0,1):
            expected=max(0,signed-n)+M
            results=[sem['call'](roots[0],[x,n],fs) for roots,fs in versions]
            assert expected==results[0]
            print(x,n,expected,*results,sep='\t')
            match &= all(v==expected for v in results)
    return 0 if match else 1

if __name__=='__main__':
    if sys.argv[1:2]==['--emit']:
        with open(sys.argv[2],'xb') as f:f.write(module())
    else:sys.exit(check(sys.argv[1:]))
