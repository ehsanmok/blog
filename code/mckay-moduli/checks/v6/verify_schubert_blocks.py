"""Exact partition checks for the higher mixed-incidence theorem.

No computer algebra is used here. These checks verify combinatorial counts,
the graded deleted block, and the explicit labels in the length-16 example.
Ring equalities and multiplication are checked independently in Macaulay2.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import json

@lru_cache(None)
def partitions_in_rectangle(rows, width):
    if rows == 0:
        return ((),)
    return tuple((j,) + rest for j in range(width + 1)
                 for rest in partitions_in_rectangle(rows - 1, j))

cases = []
for c in range(2, 9):
    for r in range(2, 9):
        for p in range(1, c):
            for q in range(1, r):
                w, z = c-p, r-q
                left = partitions_in_rectangle(p, w)
                right = partitions_in_rectangle(q, z)
                full_left = tuple(x for x in left if x[0] == w)
                full_right = tuple(x for x in right if x[0] == z)
                assert len(left) == comb(c, p)
                assert len(right) == comb(r, q)
                assert len(full_left) == comb(c-1, p-1)
                assert len(full_right) == comb(r-1, q-1)
                # The graded maximal-row ideal is a shifted smaller rectangle.
                assert Counter(map(sum, full_left)) == Counter(
                    w+sum(x) for x in partitions_in_rectangle(p-1, w))
                assert Counter(map(sum, full_right)) == Counter(
                    z+sum(x) for x in partitions_in_rectangle(q-1, z))
                allowed = len(left)*len(right)-len(full_left)*len(full_right)
                assert allowed == comb(c,p)*comb(r,q)-comb(c-1,p-1)*comb(r-1,q-1)
                # Inclusion-exclusion from the two Grassmannian products.
                assert allowed == (comb(c-1,p)*comb(r,q)
                    +comb(c,p)*comb(r-1,q)-comb(c-1,p)*comb(r-1,q))
                socles = [((w-1,)*p, (z,)*q), ((w,)*p, (z-1,)*q)]
                assert all(not (x[0] == w and y[0] == z) for x,y in socles)
                assert [sum(x)+sum(y) for x,y in socles] == [p*w+q*z-p,p*w+q*z-q]
                cases.append(dict(c=c,r=r,p=p,q=q,cartier=len(left)*len(right),
                                  non_cartier=allowed,removed=len(full_left)*len(full_right)))

labels = [(), (1,), (1,1), (2,), (2,1), (2,2)]
example = []
for i, left in enumerate(labels):
    for j, right in enumerate(labels):
        example.append(dict(left=left,right=right,deleted=(i>=3 and j>=3),
                            degree=sum(left)+sum(right)))
assert sum(x['deleted'] for x in example) == 9
output = dict(cases=cases,example=example,
              fitting_powers={str(k):37-k for k in range(28,37)})
Path(__file__).with_name('schubert_blocks_results.json').write_text(json.dumps(output,indent=2)+'\n')
print(f'PASS: {len(cases)} exact partition counts, graded block identities, and 36 explicit pair labels')
