"""Export every figure of the paper as PDF, SVG (text as outlines) and PNG.

Usage: python scripts/figures.py            uses tectonic
       TEX=pdflatex python scripts/figures.py
"""
import os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "figures"
TEX = os.environ.get("TEX", "tectonic")
NAMES = {"fig:first": "fig1-source-and-fibre", "fig:mechanism": "fig2-partition-rule",
         "fig:pieri": "fig3-full-row-multiplication", "fig:cube": "fig4-three-axes",
         "fig:schubert-block": "fig5-schubert-block"}

def main():
    src = (ROOT / "paper" / "mckay_moduli.tex").read_text(encoding="utf-8")
    pre = src[:src.index(r"\begin{document}")]
    pre = pre[:pre.index(r"\title{")] if r"\title{" in pre else pre
    pre = re.sub(r"\\documentclass.*", lambda m: r"\documentclass[border=5pt]{standalone}", pre, count=1)
    pre = re.sub(r"\\usepackage(\[[^\]]*\])?\{(geometry|hyperref)\}\n", "", pre)
    pre = re.sub(r"\\hypersetup\{.*\}\n", "", pre)
    figs = re.findall(r"\\begin\{figure\}.*?\\end\{figure\}", src, re.S)
    done = set()
    OUT.mkdir(exist_ok=True)
    for f in figs:
        label = re.search(r"\\label\{(fig:[^}]*)\}", f).group(1)
        body = re.search(r"\\begin\{tikzpicture\}.*\\end\{tikzpicture\}", f, re.S).group(0)
        name = NAMES[label]
        with tempfile.TemporaryDirectory() as tmp:
            tex = Path(tmp) / f"{name}.tex"
            tex.write_text(pre + "\\begin{document}\n" + body + "\n\\end{document}\n", encoding="utf-8")
            cmd = [TEX, str(tex)] if "tectonic" in TEX else [TEX, "-interaction=nonstopmode", "-halt-on-error", tex.name]
            r = subprocess.run(cmd, cwd=tmp, capture_output=True, text=True)
            if r.returncode:
                sys.exit(f"{name}: {TEX} failed\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
            shutil.copy(tex.with_suffix(".pdf"), OUT / f"{name}.pdf")
        pdf = str(OUT / f"{name}.pdf")
        subprocess.run(["pdftocairo", "-svg", pdf, str(OUT / f"{name}.svg")], check=True)
        subprocess.run(["pdftocairo", "-png", "-singlefile", "-r", "300", pdf, str(OUT / name)], check=True)
        done.add(label)
        print("wrote", name)
    missing = set(NAMES) - done
    if missing:
        sys.exit(f"figures not found in the paper: {missing}")

main()
