# Lean 4 verification for "Cartier defects and Schubert blocks" (revision 7)

Lean 4.37.0, mathlib v4.37.0.

From the top folder, `pixi run lean` does all of this. By hand, with `lake` from Lean 4.37.0:

    lake exe cache get     # download compiled mathlib
    lake build             # checks everything
    lake env lean Audit.lean   # axioms used by every definition and theorem

There is no `sorry`, no added axiom and no `native_decide`. `audit_output.txt` is the saved audit: only
`propext`, `Classical.choice` and `Quot.sound` occur.

| Module | Content |
|---|---|
| `Schur`, `Factor` | the factorization algebra and its Schubert basis, over any commutative ring |
| `FullRow` | the ideal of the full-row class, and the counts |
| `Universal` | the algebra represents monic factors of `X^(p+w)` |
| `Relative` | the coupled algebra for n axes as a direct sum of `B / J_F` |
| `Fitting` | all ideals of minors of its presentation; powers of `J` for two axes |
| `FieldCase` | lengths over a field |
| `Socle`, `Examples` | socle = number of blocks; Gorenstein criterion; one point; examples showing the hypotheses can be met |
| `Toric`, `Normal` | the closure: saturation = minors = kernel of a monomial map; integrally closed |
| `Chart`, `Incidence` | the incidence equations are represented by the raw ring, over any ring |
| `Fibre` | base change of the closure to a family of sources is the coupled algebra |
| `Normalization`, `Birational` | the forgetful map is finite and birational; the closure is the normalization of its image |
| `Arms` | powers on the axes are always independent |
| `Nodal` | colength on the union of axes, and the Cartier criterion |
| `McKay` | hook basis and resolution ranks |

Section 10 of the paper matches statements to names and lists what is **not** formalized: the Hilbert scheme and its
deformation theory, completions, density of reduced configurations (Bertini), and some textbook facts and corollaries.
