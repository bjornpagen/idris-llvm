"""Independent arithmetic and tagged-word call contracts. No machine execution."""
from collections import Counter
from itertools import product
from operator import add,sub,mul,neg
from pathlib import Path
import sys
if not __debug__: raise SystemExit("enable assertions")
operations = (add,sub,mul,neg)
def check(width, words):
    half=1<<(width-1)
    low=-(half//2)
    high=-low
    def signed(raw):return (raw+half)%(2*half)-half
    cases=Counter()
    mutants=set()
    for f in operations:
        for args in product(words,repeat=1 if f is neg else 2):
            # Specification uses decoded ordinary integers. No meaning assigned
            # to an opaque boxed pointer besides the required exact call.
            value=f(*(v//2 for v in args))
            tagged=any(v%2 for v in args)
            expected=(f,args) if tagged or not low<=value<high else 2*value
            # Proposed arithmetic operates on encoded i64s, regardless of tag.
            a,b=(0,args[0]) if f is neg else args
            n=(a>>1)*b if f is mul else a+b if f is add else a-b
            wrapped=signed(n)
            overflow=wrapped!=n
            tag=(a|b)&1
            result=(f,args) if tag|overflow else wrapped
            assert result==expected,(width,f,args,expected,result)
            cases[f.__name__, 'tagged' if tagged else 'negative-overflow' if n< -half else 'positive-overflow' if n>=half else 'small']+=1
            if tagged and not overflow: mutants.add("tag omitted")
            if not tagged and overflow: mutants.add("overflow omitted")
            if not tagged and not overflow and f is mul and signed(a*b)!=expected:mutants.add("unscaled product")
            if f is mul and a&1:mutants.add("poison if shifted exact")
            if f is sub and tagged and a!=b:mutants.add("reversed slow arguments")
            if a&b&1 and not overflow:mutants.add("tag xor for two boxed")
            if b&1 and not a&1 and not overflow:mutants.add("only first tag tested")
    assert len(mutants)==7
    for f in operations:
        for k in ['small','tagged','positive-overflow']+([] if f is neg else ['negative-overflow']):
            assert cases[f.__name__,k]>0
    print(width,'bits',sum(cases.values()),'tested,',len(mutants),'distinguishing error classes')
    for f in operations:
        print(f.__name__,{k:cases[n,k] for n,k in sorted(cases) if n==f.__name__})
if __name__=='__main__':
    check(8,range(-128,128))
    # Words exercise sign, tag, carry and product boundaries in both directions.
    B=1<<63
    words=sorted({s*(1<<k)+j for k in (0,1,30,31,32,33,61,62,63) for s in (-1,1) for j in range(-5,6) if -B<=s*(1<<k)+j<B})
    check(64,words)
    xs=sorted({s*(1<<k)+j for k in (0,1,30,31,32,61,62,63,64,127,256) for s in (-1,1) for j in [-1,0,1]})
    raw=[];out=[]
    for x,y in product(xs,repeat=2):
        raw.append(f'{x}\n{y}\n')
        out.append(f'{x+y} {x-y} {x*y} {-x}\n')
    print('native-control pairs prepared',len(raw),'not executed')
    if sys.argv[1:]==['--data']:
        here=Path(__file__).resolve().parent
        (here/'input').write_text(''.join(raw)+'\n')
        (here/'expected').write_text(''.join(out))
