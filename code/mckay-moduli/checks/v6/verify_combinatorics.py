"""Independent integer checks; Python standard library only."""
from math import comb
import json
from pathlib import Path
from itertools import combinations

def coefficient(numerator, d):
    return sum(a * comb(d-k+3, 3) for k, a in enumerate(numerator) if d >= k)

for d in range(31):
    assert coefficient([1, 2], d) == comb(d+2, 2)*(d+1)
    assert coefficient([1, 4, 1], d) == (d+1)**3

fibers = []
for r in range(2, 7):
    for c in range(2, 7):
        basis = {(i,j) for i in range(r) for j in range(c)} - {(r-1,c-1)}
        socle = {(i,j) for i,j in basis if (i+1,j) not in basis and (i,j+1) not in basis}
        assert len(basis) == r*c-1
        assert socle == {(r-2,c-1),(r-1,c-2)}
        fibers.append({'r':r,'c':c,'length':len(basis),'socle':sorted(socle)})

vertices = set('bcfgyx')
edges = [set('bg'),set('bx'),set('fx')]
covers = []
for size in range(7):
    for values in combinations(sorted(vertices), size):
        cover=set(values)
        if all(cover & edge for edge in edges) and not any(old <= cover for old in covers):
            covers.append(cover)
assert sorted(''.join(sorted(c)) for c in covers) == ['bf','bx','gx']
result = {'hilbert_series_coefficients_checked':62,'rectangular_fibers_checked':25,
          'prism_initial_ideal_components':[sorted(vertices-c) for c in covers],
          'fibers':fibers}
Path(__file__).with_name('combinatorics_results.json').write_text(json.dumps(result,indent=2)+'\n')
print('62 Hilbert-series coefficients and 25 rectangular bases/socles verified.')
print('Three components of the prism squarefree initial ideal verified.')
print('ALL COMBINATORICS CHECKS PASSED')
