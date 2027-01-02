"""Exact divided-power derivative graph for two-label Haiman fibre algebras.

No external dependencies. Vertices are monomials in (u1,v1,u2,v2).
Edges span differences; anchored components span their individual vertices.
This computes linear algebra, not a numerical rank approximation.
"""
from itertools import combinations, product
from collections import Counter
import json
from pathlib import Path

def partitions(n, cap=None):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, cap or n), 0, -1):
            for tail in partitions(n-a, a):
                yield (a,)+tail

def boxes(lam):
    return [(a,b) for b,row in enumerate(lam) for a in range(row)]

def fibre(lam):
    parent, anchored = {}, set()
    def find(v):
        parent.setdefault(v,v)
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    def join(v,w):
        rv,rw=find(v),find(w)
        if rv != rw:
            parent[rv]=rw
            if rv in anchored: anchored.add(rw)
    for p,q in combinations(boxes(lam),2):
        v,w=p+q,q+p
        ds=set(product(*(range(a+1) for a in v)))
        ds.update(product(*(range(a+1) for a in w)))
        for d in ds:
            vv=tuple(a-b for a,b in zip(v,d))
            ww=tuple(a-b for a,b in zip(w,d))
            hasv=min(vv)>=0; hasw=min(ww)>=0
            if hasv and hasw:
                if vv != ww: join(vv,ww)
            else:
                anchored.add(find(vv if hasv else ww))
    roots={find(v) for v in parent}
    anchored={find(v) for v in anchored}
    # Every edge preserves total u- and v-degrees.
    full=Counter((v[0]+v[2],v[1]+v[3]) for v in parent)
    for v in roots-anchored:
        full[v[0]+v[2],v[1]+v[3]]-=1
    full={k:v for k,v in full.items() if v}
    # Different pure (u1,v2) monomials have different bidegrees, so
    # intersection with their span consists precisely of anchored vertices.
    mixed={(v[0],v[3]) for v in parent if v[1]==v[2]==0 and find(v) in anchored}
    return full,mixed

def run():
    count=0; examples=[]
    for m in range(2,13):
        for lam in partitions(m):
            full,mixed=fibre(lam)
            c,r=lam[0],len(lam)
            expected=set(product(range(c),range(r)))-{(c-1,r-1)}
            assert sum(full.values())==m*(m-1), (lam,full)
            assert mixed==expected, (lam,mixed,expected)
            count+=1
            if lam in [(3,2),(3,2,1),(4,2),(4,1,1),(4,3,1),(4,2,2)]:
                examples.append({'partition':lam,'partial_length':sum(full.values()),
                    'mixed_length':len(mixed),'bigraded_hilbert':[
                    [a,b,h] for (a,b),h in sorted(full.items())]})
    # Same source length and rectangle: a genuine shape-sensitive comparison.
    f1,m1=fibre((4,3,1)); f2,m2=fibre((4,2,2))
    assert m1==m2 and f1!=f2
    out={'partition_cases':count,'maximum_length':12,'examples':examples,
         'shape_difference':[[a,b,f1.get((a,b),0)-f2.get((a,b),0)]
             for a,b in sorted(set(f1)|set(f2)) if f1.get((a,b),0)!=f2.get((a,b),0)]}
    Path(__file__).with_name('two_point_results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
    print('PASS: all exact two-point dimensions, mixed fibre bases and shape comparison')

if __name__=='__main__': run()
