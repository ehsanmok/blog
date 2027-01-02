"""Run Lean from .tools/. Usage: python scripts/lean.py cache|build|audit"""
import os, re, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
BIN = ROOT / ".tools" / "lean" / "bin"
ENV = dict(os.environ, PATH=f"{BIN}{os.pathsep}{os.environ['PATH']}")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def lake(*args, **kw):
    return subprocess.run([str(BIN / ("lake.exe" if os.name == "nt" else "lake")), *args], cwd=LEAN, env=ENV, **kw)

def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i): depth += 1; i += 2
        elif depth and s.startswith("-/", i): depth -= 1; i += 2
        elif not depth and s.startswith("--", i): i = s.find("\n", i) if "\n" in s[i:] else len(s)
        else:
            if not depth: out.append(s[i])
            i += 1
    return "".join(out)

def audit():
    bad = []
    for f in sorted((LEAN / "McKayModuli").glob("*.lean")):
        for w in re.findall(r"\b(?:sorry|axiom|native_decide|admit|unsafe)\b", strip_comments(f.read_text(encoding="utf-8"))):
            bad.append(f"{f.name}: {w}")
    r = lake("env", "lean", "Audit.lean", capture_output=True, text=True, encoding="utf-8")
    (LEAN / "audit_output.txt").write_text(r.stdout, encoding="utf-8")
    want = (LEAN / "Audit.lean").read_text(encoding="utf-8").count("\n#print axioms ")
    text = re.sub(r"\n +", " ", r.stdout)
    lines = [l for l in text.splitlines() if "axioms" in l and l.startswith("'")]
    if r.returncode or len(lines) != want:
        sys.exit(f"audit failed: {len(lines)} of {want} names reported\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    for l in lines:
        m = re.search(r"depends on axioms: \[(.*)\]", l)
        extra = set(m.group(1).replace(" ", "").split(",")) - ALLOWED if m else set()
        if extra:
            bad.append(l)
    if bad:
        sys.exit("audit failed:\n" + "\n".join(bad))
    print(f"audit passed: {want} definitions and theorems, no sorry, only the axioms {', '.join(sorted(ALLOWED))}")

def main(what):
    if what == "audit":
        return audit()
    if what == "cache":
        sys.exit(lake("exe", "cache", "get").returncode)
    print("building, about a minute; full output goes to lean/build.log", flush=True)
    r = lake("build", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    (LEAN / "build.log").write_text(r.stdout, encoding="utf-8")
    if r.returncode:
        errors = [l for l in r.stdout.splitlines() if "error" in l]
        sys.exit("\n".join(errors[:40] or r.stdout.splitlines()[-40:]))
    print(r.stdout.strip().splitlines()[-1])

if __name__ == "__main__":
    main(sys.argv[1])
