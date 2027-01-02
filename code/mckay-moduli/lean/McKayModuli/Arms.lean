import Mathlib

/-!
# Independence of the arm monomials

The classes `1, xᵢ, …, xᵢ^{pᵢ}` (all branches together) are linearly independent in `K[x]/I` as soon
as `I` restricts into `(X^{cᵢ})` on the `i`-th axis and `pᵢ < cᵢ`.  So the independence of the arms is
a consequence of `pᵢ < cᵢ`, not an extra hypothesis.
-/

open Finset Polynomial

namespace McKay
variable {K : Type*} [CommRing K] {δ ι : Type*} [Fintype ι] [DecidableEq δ]

/-- Restriction to the coordinate axis of `x_s`. -/
noncomputable def axis (K : Type*) [CommRing K] (s : δ) : MvPolynomial δ K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun t => if t = s then X else 0

/-- **The arms are automatically independent.** -/
theorem arms_independent [Nonempty ι] (I : Ideal (MvPolynomial δ K)) (br : ι → δ) (hbr : Function.Injective br)
    (p c : ι → ℕ) (hp : ∀ i, p i < c i)
    (hI : ∀ i, I ≤ Ideal.comap (axis K (br i)) (Ideal.span {(X : K[X]) ^ c i})) :
    LinearIndependent K (fun x : Option (Σ i, Fin (p i)) =>
      Ideal.Quotient.mk I (x.elim 1 fun y => MvPolynomial.X (br y.1) ^ ((y.2 : ℕ) + 1))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  simp only [Option.elim] at hg
  have h1 : MvPolynomial.C (g none) + ∑ y : Σ i, Fin (p i), MvPolynomial.C (g (some y)) *
      MvPolynomial.X (br y.1) ^ ((y.2 : ℕ) + 1) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, ← hg]
    congr 1
    · rw [← mul_one (MvPolynomial.C (g none)), map_mul, map_one]
      exact (Algebra.smul_def (g none) (1 : MvPolynomial δ K ⧸ I)).symm
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul]
      exact (Algebra.smul_def (A := MvPolynomial δ K ⧸ I) (g (some y)) _).symm
  have h2 : ∀ i, ∀ k < c i, (Polynomial.C (g none) + ∑ l : Fin (p i),
      Polynomial.C (g (some ⟨i, l⟩)) * X ^ ((l : ℕ) + 1)).coeff k = 0 := by
    intro i k hk
    have h := hI i h1
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
    have h3 := h k hk
    have e : axis K (br i) (MvPolynomial.C (g none) + ∑ y : Σ i, Fin (p i), MvPolynomial.C (g (some y)) *
      MvPolynomial.X (br y.1) ^ ((y.2 : ℕ) + 1)) = Polynomial.C (g none) + ∑ l : Fin (p i),
      Polynomial.C (g (some ⟨i, l⟩)) * X ^ ((l : ℕ) + 1) := by
      rw [map_add, map_sum, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp [axis]
      · intro l _ hl
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [axis, hbr.ne hl]
      · simp
    exact (congrArg (fun f => f.coeff k) e).symm.trans h3
  rintro (_ | ⟨i, l⟩)
  · have h := h2 (Classical.arbitrary ι) 0 (by have := hp (Classical.arbitrary ι); lia)
    simpa [finsetSum_coeff, coeff_X_pow] using h
  · have h := h2 i (l + 1) (by have := l.2; have := hp i; lia)
    simpa [finsetSum_coeff, coeff_X_pow, coeff_C, Fin.val_inj] using h

end McKay
