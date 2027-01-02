"""Run every check (4 at a time), save each log, and report.

Usage: python run_all.py [--python-only]
Macaulay2 is $M2_BINARY if set, else the copy in ../.tools, else `M2` on the PATH.
"""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent
LOCAL = ROOT.parent / ".tools" / "m2" / "sage_wheels" / "bin" / "M2"
M2 = os.environ.get("M2_BINARY") or (str(LOCAL) if LOCAL.exists() else "M2")
# script, line(s) that must appear, number of times
CASES = [
 ("independent_check.m2", "fibre=formula,true", 23), ("branches.m2", " OK", 7),
 ("socle_and_facets.m2", " OK", 19), ("three_axes.m2", "4,5,5,8 OK", 1),
 ("v6/verify_all_dimensions.m2", "PASS: dimensions 2--6 residual models", 1),
 ("v6/verify_higher_marks.m2", "PASS: 10 higher-mark fibre rings", 1),
 ("v6/verify_cartier_wall.m2", "PASS: Cartier wall, 36-to-27 fibre jump", 1),
 ("v6/verify_three_incidence.m2", "PASS: direct non-complete-intersection", 1),
 ("v6/verify_schubert_blocks.py", "PASS: 784 exact partition counts", 1),
 ("v6/verify_moduli.m2", "ALL MODULI CHECKS PASSED", 1),
 ("v6/verify_normalization.m2", "ALL NORMALIZATION CHECKS PASSED", 1),
 ("v6/verify_general_fibers.m2", "ALL GENERAL FIBER CHECKS PASSED", 1),
 ("v6/verify_nonci.m2", "ALL NON-COMPLETE-INTERSECTION CHECKS PASSED", 1),
 ("v6/verify_two_point.m2", "PASS: 14 independent", 1),
 ("v6/verify_combinatorics.py", "ALL COMBINATORICS CHECKS PASSED", 1),
 ("v6/verify_two_point.py", "PASS: all exact two-point", 1),
]
if "--python-only" in sys.argv:
    CASES = [c for c in CASES if c[0].endswith(".py")]
def run(case):
    name, marker, times = case
    path = ROOT / name
    cmd = [M2, "--script", path.name] if name.endswith(".m2") else [sys.executable, path.name]
    r = subprocess.run(cmd, cwd=path.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    path.with_name(path.name + ".log").write_text(r.stdout)
    ok = r.returncode == 0 and r.stdout.count(marker) >= times
    print(("PASS " if ok else "FAIL ") + name, flush=True)
    return ok
with ThreadPoolExecutor(4) as ex:
    res = list(ex.map(run, CASES))
print(f"{sum(res)} of {len(res)} scripts passed")
sys.exit(not all(res))
