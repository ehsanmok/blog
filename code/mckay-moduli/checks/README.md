# Macaulay2 and Python checks for revision 7

From the top folder, `pixi run checks` downloads Macaulay2 1.26.11 and runs all 16 scripts in about half a minute.
Without pixi: `python3 run_all.py`, with `M2` on the path or `M2_BINARY` set. The scripts also pass with Macaulay2 1.22.

Each script writes a `.log` file next to it. The logs in this folder are from a full run in which everything passed.

| File | Checks |
|---|---|
| `independent_check.m2` | two axes, closure computed from its definition: 23 cases |
| `branches.m2` | n = 2, 3, 4 axes: closure by saturation, relative fibre, lengths: 7 cases |
| `socle_and_facets.m2` | socle dimensions (8), facets of the toric cone (7), McKay ranks (4) |
| `three_axes.m2` | the three-axes example in Section 8.2 |
| `v6/` | the twelve scripts of revision 6, unchanged |

These are finite checks of instances. The proofs are in the paper and in the Lean project.
