import McKayModuli.Normal
import McKayModuli.Universal

/-!
# The incidence chart

`C` is any commutative ring (the source parameters that are not written out).  On branch `i` the `j`-th
generator restricts to
`F_{ji} = t_{j0} + ∑_{k=1}^{pᵢ} t_{jik} X^k + G_{ji}(X)`, with one constant `t_{j0}` shared by all branches
and an arbitrary `G_{ji} ∈ C[X]`, `G_{ji}(0) = 0`.  The marks are monic polynomials `Pᵢ` of degree
`pᵢ = rᵢ + 1`.  We prove that solutions of `Pᵢ ∣ F_{ji}` correspond, functorially in the test ring,
to solutions of `Pᵢ(0) αⱼᵢ = Pₗ(0) αⱼₗ`, with the other coefficients of the `Pᵢ` free.
-/

open Finset Polynomial

namespace McKay
noncomputable section

section single
variable {S S' : Type*} [CommRing S] [CommRing S'] {n : ℕ}

/-- The monic polynomial `X^(n+1) + e₀ Xⁿ + ⋯ + e_{n-1} X + x`. -/
def markPoly (e : Fin n → S) (x : S) : S[X] := polyOf (seqOf (Fin.snoc e x : Fin (n + 1) → S)) (n + 1)

lemma markPoly_monic (e : Fin n → S) (x : S) : (markPoly e x).Monic := polyOf_monic rfl _

lemma markPoly_natDegree [Nontrivial S] (e : Fin n → S) (x : S) :
    (markPoly e x).natDegree = n + 1 := polyOf_natDegree rfl _

lemma markPoly_coeff_zero (e : Fin n → S) (x : S) : (markPoly e x).coeff 0 = x := by
  rw [markPoly, polyOf_coeff_zero]
  have := seqOf_succ (Fin.snoc e x : Fin (n + 1) → S) (Fin.last n)
  simpa using this

lemma map_markPoly (f : S →+* S') (e : Fin n → S) (x : S) :
    (markPoly e x).map f = markPoly (fun k => f (e k)) (f x) := by
  rw [markPoly, map_polyOf, markPoly]
  congr 1
  funext k
  rcases k with _ | k
  · simp
  · by_cases h : k < n + 1
    · simp only [seqOf, h, dite_true]
      by_cases h2 : k < n
      · simp [Fin.snoc, h2]
      · simp [Fin.snoc, h2]
    · simp [seqOf, h]

/-- The restricted generator with constant `t₀`, low coefficients `t`, and remaining part `g`. -/
def srcPoly (t₀ : S) (t : Fin (n + 1) → S) (g : S[X]) : S[X] :=
  Polynomial.C t₀ + ∑ k, Polynomial.C (t k) * X ^ ((k : ℕ) + 1) + g

lemma map_srcPoly (f : S →+* S') (t₀ : S) (t : Fin (n + 1) → S) (g : S[X]) :
    (srcPoly t₀ t g).map f = srcPoly (f t₀) (fun k => f (t k)) (g.map f) := by
  simp [srcPoly, Polynomial.map_sum]

lemma srcPoly_coeff_zero (t₀ : S) (t : Fin (n + 1) → S) {g : S[X]} (hg : g.coeff 0 = 0) :
    (srcPoly t₀ t g).coeff 0 = t₀ := by
  simp [srcPoly, hg, finsetSum_coeff, coeff_X_pow]

lemma srcPoly_coeff_succ (t₀ : S) (t : Fin (n + 1) → S) (g : S[X]) (k : Fin (n + 1)) :
    (srcPoly t₀ t g).coeff (k + 1) = t k + g.coeff (k + 1) := by
  simp only [srcPoly, coeff_add, coeff_C_succ, zero_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
    add_left_inj]
  simp [Fin.val_inj]

lemma srcPoly_coeff_gt (t₀ : S) (t : Fin (n + 1) → S) (g : S[X]) {m : ℕ} (hm : n + 1 < m) :
    (srcPoly t₀ t g).coeff m = g.coeff m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by lia)
  simp only [srcPoly, coeff_add, Nat.succ_eq_add_one, coeff_C_succ, zero_add, finsetSum_coeff,
    coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_zero, zero_add]
  intro k _
  have := k.2
  rw [ite_eq_right (by lia), mul_zero]

/-- The quotient of the restricted generator, in terms of its constant coefficient `α`. -/
def quotPoly (P g : S[X]) (α : S) : S[X] :=
  g /ₘ P - Polynomial.C ((g /ₘ P).coeff 0) + Polynomial.C α

lemma quotPoly_coeff_zero (P g : S[X]) (α : S) : (quotPoly P g α).coeff 0 = α := by
  simp [quotPoly]

lemma map_quotPoly (f : S →+* S') {P : S[X]} (hP : P.Monic) (g : S[X]) (α : S) :
    (quotPoly P g α).map f = quotPoly (P.map f) (g.map f) (f α) := by
  rw [quotPoly, quotPoly, ← map_divByMonic f hP, coeff_map]; simp

/-- The product `P · Q` is again a restricted generator with remaining part `g`. -/
lemma mark_mul_quot (e : Fin n → S) (x α : S) {g : S[X]} (hg : g.coeff 0 = 0) :
    markPoly e x * quotPoly (markPoly e x) g α =
      srcPoly (x * α) (fun k : Fin (n + 1) =>
        (markPoly e x * quotPoly (markPoly e x) g α - g).coeff (k + 1)) g := by
  nontriviality S
  ext m
  rcases m with _ | m
  · rw [srcPoly_coeff_zero _ _ hg, mul_coeff_zero, markPoly_coeff_zero, quotPoly_coeff_zero]
  · by_cases h : m < n + 1
    · have := srcPoly_coeff_succ (x * α)
        (fun k : Fin (n + 1) => (markPoly e x * quotPoly (markPoly e x) g α - g).coeff (k + 1)) g ⟨m, h⟩
      simp only at this
      rw [this, coeff_sub, sub_add_cancel]
    · rw [srcPoly_coeff_gt _ _ _ (by lia)]
      have h1 := modByMonic_add_div g (markPoly e x)
      have h2 : markPoly e x * quotPoly (markPoly e x) g α = g - g %ₘ markPoly e x +
          markPoly e x * Polynomial.C (α - (g /ₘ markPoly e x).coeff 0) := by
        rw [quotPoly, C_sub]; linear_combination h1
      rw [h2, coeff_add, coeff_sub, coeff_mul_C,
        coeff_eq_zero_of_degree_lt (p := g %ₘ markPoly e x),
        coeff_eq_zero_of_natDegree_lt (p := markPoly e x)]
      · ring
      · rw [markPoly_natDegree]; lia
      · refine (degree_modByMonic_lt _ (markPoly_monic e x)).trans_le ?_
        rw [degree_eq_natDegree (markPoly_monic e x).ne_zero, markPoly_natDegree]
        exact_mod_cast (by lia : n + 1 ≤ m + 1)

/-- The quotient is determined by its constant coefficient. -/
lemma quot_unique (e : Fin n → S) (x t₀ : S) (t : Fin (n + 1) → S) {g Q : S[X]}
    (hg : g.coeff 0 = 0) (h : srcPoly t₀ t g = markPoly e x * Q) :
    Q = quotPoly (markPoly e x) g (Q.coeff 0) := by
  nontriviality S
  set P := markPoly e x
  have h1 := mark_mul_quot e x (Q.coeff 0) hg
  set D := Q - quotPoly P g (Q.coeff 0) with hD
  have hdeg : (P * D).natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hD, mul_sub, coeff_sub, ← h, h1, srcPoly_coeff_gt _ _ _ hm, srcPoly_coeff_gt _ _ _ hm, sub_self]
  by_contra hne
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  rw [(markPoly_monic e x).natDegree_mul' hD0, markPoly_natDegree] at hdeg
  have h2 : D = Polynomial.C (D.coeff 0) := eq_C_of_natDegree_eq_zero (by lia)
  have h3 : D.coeff 0 = 0 := by rw [hD, coeff_sub, quotPoly_coeff_zero, sub_self]
  rw [h3, C_0] at h2
  exact hD0 h2
end single

section points
variable {J ι : Type*} {C : Type*} [CommRing C] (r : ι → ℕ) (G : J → ι → C[X])
variable (S : Type*) [CommRing S] [Algebra C S]

/-- An `S`-point of the incidence chart: a source (`t₀, t`), marks (`e, x`), and divisibility of each
restricted generator by the corresponding mark polynomial. -/
@[ext] structure IncPt where
  t₀ : J → S
  t : ∀ i, J → Fin (r i + 1) → S
  e : ∀ i, Fin (r i) → S
  x : ι → S
  dvd : ∀ j i, markPoly (e i) (x i) ∣ srcPoly (t₀ j) (t i j) ((G j i).map (algebraMap C S))

/-- An `S`-point of the reduced equations `xᵢ αⱼᵢ = xₗ αⱼₗ`. -/
@[ext] structure RawPt (J : Type*) where
  e : ∀ i, Fin (r i) → S
  x : ι → S
  α : J → ι → S
  eq : ∀ j i l, x i * α j i = x l * α j l

variable {r G S}

/-- Quotient constants of an incidence point. -/
def IncPt.α (z : IncPt r G S) (j : J) (i : ι) : S :=
  (srcPoly (z.t₀ j) (z.t i j) ((G j i).map (algebraMap C S)) /ₘ markPoly (z.e i) (z.x i)).coeff 0

lemma IncPt.mul_div (z : IncPt r G S) (j : J) (i : ι) :
    srcPoly (z.t₀ j) (z.t i j) ((G j i).map (algebraMap C S)) = markPoly (z.e i) (z.x i) *
      (srcPoly (z.t₀ j) (z.t i j) ((G j i).map (algebraMap C S)) /ₘ markPoly (z.e i) (z.x i)) := by
  have h := modByMonic_add_div (srcPoly (z.t₀ j) (z.t i j) ((G j i).map (algebraMap C S)))
    (markPoly (z.e i) (z.x i))
  rw [(modByMonic_eq_zero_iff_dvd (markPoly_monic _ _)).mpr (z.dvd j i), zero_add] at h
  exact h.symm

lemma map_coeff_zero (hG : ∀ j i, (G j i).coeff 0 = 0) (j : J) (i : ι) :
    ((G j i).map (algebraMap C S)).coeff 0 = 0 := by rw [coeff_map, hG, map_zero]

lemma IncPt.x_mul_α (hG : ∀ j i, (G j i).coeff 0 = 0) (z : IncPt r G S) (j : J) (i : ι) :
    z.x i * z.α j i = z.t₀ j := by
  have h := congrArg (fun f => f.coeff 0) (z.mul_div j i)
  simp only [mul_coeff_zero, markPoly_coeff_zero] at h
  rw [srcPoly_coeff_zero _ _ (map_coeff_zero hG j i)] at h
  exact h.symm

/-- The source constant attached to a raw point. -/
def RawPt.t₀ [Nonempty ι] (y : RawPt r S J) (j : J) : S :=
  y.x (Classical.arbitrary ι) * y.α j (Classical.arbitrary ι)

variable (G) in
/-- The low source coefficients attached to a raw point. -/
def RawPt.t (y : RawPt r S J) (i : ι) (j : J) (k : Fin (r i + 1)) : S :=
  (markPoly (y.e i) (y.x i) * quotPoly (markPoly (y.e i) (y.x i))
    ((G j i).map (algebraMap C S)) (y.α j i) - (G j i).map (algebraMap C S)).coeff (k + 1)

lemma RawPt.mul_eq [Nonempty ι] (hG : ∀ j i, (G j i).coeff 0 = 0) (y : RawPt r S J) (j : J) (i : ι) :
    srcPoly (y.t₀ j) (y.t G i j) ((G j i).map (algebraMap C S)) = markPoly (y.e i) (y.x i) *
      quotPoly (markPoly (y.e i) (y.x i)) ((G j i).map (algebraMap C S)) (y.α j i) := by
  rw [mark_mul_quot _ _ _ (map_coeff_zero hG j i), y.eq j i (Classical.arbitrary ι)]
  rfl

/-- **Elimination.** Incidence points are the same as solutions of the residual equations. -/
def incEquivRaw [Nonempty ι] (hG : ∀ j i, (G j i).coeff 0 = 0) : IncPt r G S ≃ RawPt r S J where
  toFun z := ⟨z.e, z.x, z.α, fun j i l => by rw [z.x_mul_α hG, z.x_mul_α hG]⟩
  invFun y := ⟨y.t₀, y.t G, y.e, y.x, fun j i => ⟨_, y.mul_eq hG j i⟩⟩
  left_inv z := by
    have key := fun j i => quot_unique _ _ _ _ (map_coeff_zero hG j i) (z.mul_div j i)
    ext a
    · exact z.x_mul_α hG a _
    · rename_i j k
      let i := a
      change (_ : S[X]).coeff _ = _
      simp only
      have h := z.mul_div j i
      rw [key j i] at h
      rw [show quotPoly (markPoly (z.e i) (z.x i)) ((G j i).map (algebraMap C S)) (z.α j i) =
        quotPoly (markPoly (z.e i) (z.x i)) ((G j i).map (algebraMap C S))
          ((srcPoly (z.t₀ j) (z.t i j) ((G j i).map (algebraMap C S)) /ₘ
            markPoly (z.e i) (z.x i)).coeff 0) from rfl, ← h, coeff_sub, srcPoly_coeff_succ,
        add_sub_cancel_right]
    · rfl
    · rfl
  right_inv y := by
    ext j
    · rfl
    · rfl
    · rename_i i
      change (_ /ₘ _ : S[X]).coeff 0 = _
      rw [y.mul_eq hG j i, mul_divByMonic_cancel_left _ (markPoly_monic _ _), quotPoly_coeff_zero]
end points
end
end McKay
