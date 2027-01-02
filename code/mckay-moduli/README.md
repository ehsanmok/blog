# Cartier defects and Schubert blocks in incidence moduli and McKay geometry

Ehsan M. Kermani

This package contains a paper, the Lean 4 proofs of its algebra, and computer algebra checks. It is an AI-assisted
research draft, made with GPT-6 Astra and then Claude Opus 5.6, and it has not been peer reviewed. The declaration at
the end of the paper says what each was used for.

**The question.** Take a finite subscheme of affine space whose points may collide at the origin. Mark some of its
points on each of several coordinate axes, then forget the marks. What does the set of possible markings look like when
everything has collided?

**The answer.** There is one geometric point, but it carries a finite-dimensional algebra. The paper computes that
algebra and the normalization around it, for any number of axes and in any dimension. The algebra is a product of
Grassmannian cohomology rings, with one relation for each pair of axes. The coefficients of the relations are 2 by 2
minors of the leading coefficients of the subscheme.

![The source and its fibre](figures/fig1-source-and-fibre.svg)

The project grew out of the author's 2013 MSc thesis,
[The behavior of the Hilbert scheme of points under the derived McKay correspondence](https://open.library.ubc.ca/soa/cIRcle/collections/ubctheses/24/items/1.0074268).

## Quick start

Install [pixi](https://pixi.sh), then run this in the folder that contains `pixi.toml`:

    pixi run checks       # 16 Macaulay2 and Python checks
    pixi run lean         # build the Lean proofs and audit their axioms
    pixi run paper        # compile paper/mckay_moduli.pdf
    pixi run figures      # export the figures
    pixi run all          # everything above

| Command | Time | First-time download | Success looks like |
|---|---|---|---|
| `pixi run checks` | about 25 s | 80 MB | `16 of 16 scripts passed` |
| `pixi run lean` | about 5 min the first time, then 1 min | several GB (Lean and compiled mathlib) | `audit passed: 406 definitions and theorems, no sorry, ...` |
| `pixi run paper` | about 1 min the first time | TeX packages | `paper/mckay_moduli.pdf`, 20 pages |
| `pixi run figures` | under 1 min | none after `paper` | five figures, each as PDF, SVG and PNG |

Times are from a 4-core Linux machine with a fast connection. Everything together needs about 13 GB of disk space, almost all
of it for Lean and mathlib. `pixi task list` shows the single steps.

## What is here

| Folder | Content |
|---|---|
| `paper/` | LaTeX source and PDF |
| `lean/` | Lean project; `lean/README.md` says what each module proves |
| `checks/` | Macaulay2 and Python checks with saved logs; see `checks/README.md` |
| `figures/` | the five figures of the paper as PDF, SVG and PNG |
| `scripts/` | the small Python scripts behind the pixi commands |

`pixi.lock` fixes the exact version of every conda package. Everything that is downloaded stays in `.pixi/`, `.tools/`
and `lean/.lake/`, apart from two caches in your home directory: mathlib's (`~/.cache/mathlib`) and the TeX packages.
To start again from nothing, delete those folders.

## Where the tools come from

conda-forge does not have everything, so two tools are fetched by `scripts/get_tools.py`. Both are pinned to one
version and checked against a SHA-256 hash.

| Tool | Version | Source |
|---|---|---|
| Python, Tectonic (TeX), Poppler, git, curl | see `pixi.lock` | conda-forge, through pixi |
| Lean | 4.37.0 | official release on GitHub; conda-forge only has older versions |
| mathlib | 4.37.0 | GitHub, pinned in `lean/lake-manifest.json`, with its official build cache |
| Macaulay2 | 1.26.11 | not on conda-forge; taken from the `passagemath-macaulay2` package on PyPI |

| Platform | paper, figures | lean | checks |
|---|---|---|---|
| Linux (x86-64, ARM) | yes | yes | yes |
| macOS 13 or later (Intel, Apple silicon) | yes | yes | yes |
| Windows | yes | yes | Python checks only: `pixi run checks-python`. Use WSL for the rest |

**Tested on:** Linux x86-64 only. The other platforms have locked packages and published downloads, but the commands
have not been run there.

To use your own Macaulay2, set `M2_BINARY` to its path. The checks also pass with version 1.22.

## What the Lean proofs cover

Lean proves the algebra behind all three main theorems, with no `sorry` and only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). It does **not** prove the link to the Hilbert scheme itself, which needs
deformation theory and completions that mathlib does not have, nor the density of configurations of distinct points.
Those steps have written proofs or references in the paper. Section 10 of the paper matches every statement to its Lean
name and lists everything that is not formalized.

The Macaulay2 and Python checks test particular cases. They support the proofs but are not part of them.

## Without pixi

    python3 checks/run_all.py                              # needs M2 on the path
    cd lean && lake exe cache get && lake build            # needs Lean 4.37.0
    lake env lean Audit.lean
    cd ../paper && pdflatex mckay_moduli && pdflatex mckay_moduli && pdflatex mckay_moduli

## License

Copyright 2026-2027 Ehsan M. Kermani.

| Files | License |
|---|---|
| `paper/`, `figures/`, and the README files | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full text in `LICENSE-PAPER` |
| everything else: `lean/`, `checks/`, `scripts/`, `pixi.toml`, `pixi.lock` | [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0), full text in `LICENSE-CODE` |

Lean, mathlib, Macaulay2 and the other tools are downloaded, not included, and keep their own licenses.

## Citing

    @unpublished{Kermani2027,
      author = {Ehsan M. Kermani},
      title  = {Cartier defects and Schubert blocks in incidence moduli and {McKay} geometry},
      note   = {Revision 7},
      year   = {2027}
    }
