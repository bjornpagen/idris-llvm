"""Probe constant folding, dynamic demotion and full-width conversion separately."""
from pathlib import Path
import csv, runpy, sys
home=Path(__file__).resolve().parent
word=runpy.run_path(str(home/'word.py'))
Fn,I64,M,lib,sem=(word[k] for k in ('Fn','I64','M','lib','sem'))
# Same arguments passed to both checked and release C controls.
xs=(0,1,M,M+1,2*M+1,-(M+1),-(M+2),-(2*M+2))
def forms():
    for callee in ('small_word','big_from_int_s'):
        for use_nat in (False,True):
            for x in (None,*xs):
                yield callee,use_nat,x

def arguments():
    for i,(callee,nat,x) in enumerate(forms()):
        f=Fn(i,'probe'+str(i),[I64] if x is None else [])
        value=f.rust(0,callee,[0 if x is None else f.c(0,x % (1<<64),I64)])
        if nat:value=f.rust(0,'nat_from_big',[value])
        f.done(0,value)
        yield f.emit()
def module():
    fns=list(arguments())
    return lib['module'](list(range(len(fns))),fns)
def answers(data):
    versions=[sem['parse'](b) for b in [module(),*data]]
    assert all(len(roots)==len(list(forms())) for roots,_ in versions)
    for i,(callee,nat,lit) in enumerate(forms()):
        for x in xs if lit is None else [lit]:
            encoded=int.from_bytes(((x<<1)%(1<<64)).to_bytes(8,'little'),'little',signed=True)>>1
            y=x if callee=='big_from_int_s' else encoded
            expected=max(y,0) if nat else y
            args=[x] if lit is None else []
            results=[sem['call'](roots[i],args,fns) for roots,fns in versions]
            assert results[0]==expected
            yield [callee,'clamp' if nat else 'raw','dynamic' if args else 'literal',x,expected,*results]
def emit(rows,fp,labels):
    write=csv.writer(fp,delimiter='\t',lineterminator='\n').writerow
    write(['op','consumer','mode','x','formula','input',*labels])
    for row in rows:write(row)
if __name__=='__main__':
    if sys.argv[1:2]==['--emit']:
        with open(sys.argv[2],'xb') as out:out.write(module())
    else:
        paths=list(map(Path,sys.argv[1:]))
        rows=list(answers([p.read_bytes() for p in paths]))
        emit(rows,sys.stdout,[p.parent.name for p in paths])
        if paths and any(r[-1]!=r[4] for r in rows):sys.exit(1)
