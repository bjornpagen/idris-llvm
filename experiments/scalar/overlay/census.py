"""Overlay fixture census only. Does not invoke the compiler."""
import re, sys, runpy
from collections import Counter
from pathlib import Path
assert __debug__
ref=runpy.run_path('reference.py')
sys.argv=['fixture.py','make']
cases=runpy.run_path('fixture.py')
labels={name:ref['parse'](text)[0] for name,text in cases['fixtures']()}
prior=labels.pop('prior')
assert len(prior)==16 and len(labels)==41
def targets(f):return [x for op,_,_ in f.nodes.values() if (x:=ref['target'](op))]
def bad_signature(fs,caller):
    for op,src,ty in fs[caller].nodes.values():
        k=ref['target'](op)
        if k:
            if len(src)!=len(fs[k].params):return True
            if ty!='unit' and ty!=fs[k].ret:return True
    return False
for key,fs in labels.items():
    implicit=set(prior)
    changed={k for k in implicit if prior[k]!=fs[k]}
    added=fs.keys()-implicit
    assert not any(k in added for f in prior.values() for k in targets(f))
    touched=changed|added
    counts=Counter(k for f in touched for k in targets(fs[f]) if k in added)
    bad=[k for k in fs if bad_signature(fs,k)]
    assert bad==(['f1'] if key=='signature' else []),(key,bad)
    if key=='signature':
        assert prior['f1']==fs['f1'] and prior['f2'].shape()!=fs['f2'].shape()
    if key=='redirect':
        assert fs['f3'].shape()==fs['f18'].shape() and targets(prior['f13'])!=targets(fs['f13'])
    assert counts['f16']==(2 if key=='sharedFirst' else 1)
    assert counts['f17']==(2 if key=='sharedSecond' else 1)
    print(key,'edited',len(changed),'added',len(added),'incoming',counts['f16'],counts['f17'],'bad arity',bad)
