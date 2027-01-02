import Mathlib

/-!
# The residual ideal and its closure

For `n` branches (index `ι`) and generators `F_j` (index `J`) the incidence equations reduce to
`Pᵢ αⱼᵢ = Pₗ αⱼₗ`, where `Pᵢ` is the constant coefficient of the `i`-th marking polynomial and `αⱼᵢ` the
constant coefficient of the quotient of `F_j` on branch `i`.  We prove that the closure of the locus
`∏ Pᵢ ≠ 0` is cut out by these equations together with all `2 × 2` minors of `(αⱼᵢ)`, and that it is
the toric ideal of the map `Pᵢ ↦ yᵢ`, `αⱼᵢ ↦ cⱼ yᵢ⁻¹`.
-/

open Finset MvPolynomial

namespace McKay
noncomputable section
variable (J ι : Type*) [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]

/-- Variables: `Pᵢ` and `αⱼᵢ`. -/
abbrev RVar := ι ⊕ (J × ι)
/-- Exponents of `cⱼ` and `yᵢ`. -/
abbrev Lat := J ⊕ ι → ℤ

/-- The exponent map. -/
def deg : (RVar J ι →₀ ℕ) →+ Lat J ι where
  toFun m := Sum.elim (fun j => ∑ i, (m (Sum.inr (j, i)) : ℤ))
    (fun i => (m (Sum.inl i) : ℤ) - ∑ j, (m (Sum.inr (j, i)) : ℤ))
  map_zero' := by ext (j | i) <;> simp
  map_add' m m' := by
    ext (j | i)
    · simp [sum_add_distrib]
    · simp [sum_add_distrib]; ring

variable {J ι}
omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
variable [Fintype J] in
@[simp] lemma deg_inl (m : RVar J ι →₀ ℕ) (j : J) :
    deg J ι m (Sum.inl j) = ∑ i, (m (Sum.inr (j, i)) : ℤ) := rfl
omit [DecidableEq J] [DecidableEq ι] in
@[simp] lemma deg_inr (m : RVar J ι →₀ ℕ) (i : ι) :
    deg J ι m (Sum.inr i) = (m (Sum.inl i) : ℤ) - ∑ j, (m (Sum.inr (j, i)) : ℤ) := rfl

variable (J ι) (C : Type*) [CommRing C]

def vP (i : ι) : MvPolynomial (RVar J ι) C := X (Sum.inl i)
variable {J ι} in
def vA (j : J) (i : ι) : MvPolynomial (RVar J ι) C := X (Sum.inr (j, i))

/-- The raw incidence equations `Pᵢ αⱼᵢ = Pₗ αⱼₗ`. -/
def rawIdeal : Ideal (MvPolynomial (RVar J ι) C) :=
  Ideal.span {x | ∃ j i l, x = vP J ι C i * vA C j i - vP J ι C l * vA C j l}

/-- The raw equations together with the `2 × 2` minors of `(αⱼᵢ)`. -/
def resIdeal : Ideal (MvPolynomial (RVar J ι) C) :=
  rawIdeal J ι C ⊔ Ideal.span {x | ∃ j k i l, x = vA C j i * vA C k l - vA C j l * vA C k i}

/-- The parametrization `Pᵢ ↦ yᵢ`, `αⱼᵢ ↦ cⱼ yᵢ⁻¹`. -/
def param : MvPolynomial (RVar J ι) C →ₐ[C] AddMonoidAlgebra C (Lat J ι) :=
  AddMonoidAlgebra.mapDomainAlgHom C C (deg J ι)

lemma param_monomial (m : RVar J ι →₀ ℕ) (c : C) :
    param J ι C (monomial m c) = AddMonoidAlgebra.single (deg J ι m) c :=
  AddMonoidAlgebra.mapDomain_single

variable {J ι C}

lemma deg_vP (i : ι) : deg J ι (Finsupp.single (Sum.inl i) 1) = Pi.single (Sum.inr i) 1 := by
  ext (a | a)
  · simp
  · by_cases h : i = a
    · subst h; simp
    · simp [h, Ne.symm h]

lemma deg_vA (j : J) (i : ι) : deg J ι (Finsupp.single (Sum.inr (j, i)) 1) =
    Pi.single (Sum.inl j) 1 - Pi.single (Sum.inr i) 1 := by
  ext (a | a)
  · rw [deg_inl]
    by_cases h : j = a
    · subst h
      simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, h, Ne.symm h]
  · rw [deg_inr]
    by_cases h : i = a
    · subst h
      simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, h, Ne.symm h]

lemma X_mul_mon (x : RVar J ι) (m : RVar J ι →₀ ℕ) :
    (X x * monomial m 1 : MvPolynomial (RVar J ι) C) = monomial (m + Finsupp.single x 1) 1 := by
  rw [X, monomial_mul, one_mul, add_comm]

lemma sub_mem_of_deg : ∀ n : ℕ, ∀ m m' : RVar J ι →₀ ℕ, ∑ j, deg J ι m (Sum.inl j) = n →
    deg J ι m = deg J ι m' →
    (monomial m 1 - monomial m' 1 : MvPolynomial (RVar J ι) C) ∈ resIdeal J ι C := by
  intro n
  induction n with
  | zero =>
    intro m m' h0 hd
    have z : ∀ m : RVar J ι →₀ ℕ, ∑ j, deg J ι m (Sum.inl j) = 0 → ∀ j i, m (Sum.inr (j, i)) = 0 := by
      intro m h j i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by rw [deg_inl]; positivity)).mp h j
        (mem_univ j)
      rw [deg_inl] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h1 i (mem_univ i)
      exact_mod_cast h2
    have z1 := z m (by exact_mod_cast h0)
    have z2 := z m' (by rw [← hd]; exact_mod_cast h0)
    have : m = m' := by
      ext (i | ⟨j, i⟩)
      · have := congrFun hd (Sum.inr i)
        simpa [z1, z2] using this
      · rw [z1, z2]
    rw [this, sub_self]; exact zero_mem _
  | succ n ih =>
    -- stripping a common variable
    have strip : ∀ (m m' : RVar J ι →₀ ℕ) (j : J) (i : ι),
        ∑ j, deg J ι m (Sum.inl j) = ((n + 1 : ℕ) : ℤ) → deg J ι m = deg J ι m' →
        0 < m (Sum.inr (j, i)) → 0 < m' (Sum.inr (j, i)) →
        (monomial m 1 - monomial m' 1 : MvPolynomial (RVar J ι) C) ∈ resIdeal J ι C := by
      intro m m' j i hn hd h1 h2
      obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Finsupp.single (Sum.inr (j, i)) 1 :=
        ⟨m - Finsupp.single _ 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)).symm⟩
      obtain ⟨m', rfl⟩ : ∃ m₀, m' = m₀ + Finsupp.single (Sum.inr (j, i)) 1 :=
        ⟨m' - Finsupp.single _ 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)).symm⟩
      rw [map_add, map_add, add_left_inj] at hd
      have hs : ∑ k, deg J ι (Finsupp.single (Sum.inr (j, i)) 1) (Sum.inl k) = 1 := by
        rw [Finset.sum_eq_single j, deg_inl, Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Finsupp.single_apply, hl.symm]
        · simp
        · intro k _ hk
          rw [deg_inl]
          exact Finset.sum_eq_zero fun l _ => by simp [Finsupp.single_apply, hk.symm]
        · simp
      have hn' : ∑ j, deg J ι m (Sum.inl j) = n := by
        rw [map_add] at hn
        simp only [Pi.add_apply, sum_add_distrib] at hn
        rw [hs] at hn; push_cast at hn; linarith
      rw [← X_mul_mon, ← X_mul_mon, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (ih m m' hn' hd)
    -- exchanging two columns
    have swapA : ∀ (m : RVar J ι →₀ ℕ) (j k : J) (i l : ι), i ≠ l → 0 < m (Sum.inr (j, i)) →
        0 < m (Sum.inr (k, l)) → ∃ m₁, deg J ι m₁ = deg J ι m ∧ 0 < m₁ (Sum.inr (j, l)) ∧
        (monomial m 1 - monomial m₁ 1 : MvPolynomial (RVar J ι) C) ∈ resIdeal J ι C := by
      intro m j k i l hil h1 h2
      obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Finsupp.single (Sum.inr (j, i)) 1 :=
        ⟨m - Finsupp.single _ 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)).symm⟩
      have h2 : 0 < m (Sum.inr (k, l)) := by
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by simp [Ne.symm hil])] at h2
        exact h2
      obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Finsupp.single (Sum.inr (k, l)) 1 :=
        ⟨m - Finsupp.single _ 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)).symm⟩
      have e : ∀ m₁, (monomial m₁ 1 : MvPolynomial (RVar J ι) C) = monomial m₁ 1 := fun _ => rfl
      refine ⟨m + Finsupp.single (Sum.inr (k, i)) 1 + Finsupp.single (Sum.inr (j, l)) 1, ?_, ?_, ?_⟩
      · have : deg J ι (Finsupp.single (Sum.inr (k, i)) 1) + deg J ι (Finsupp.single (Sum.inr (j, l)) 1)
            = deg J ι (Finsupp.single (Sum.inr (k, l)) 1) + deg J ι (Finsupp.single (Sum.inr (j, i)) 1) := by
          simp only [deg_vA]; abel
        rw [map_add, map_add, map_add, map_add, add_assoc, this, add_assoc]
      · simp
      · rw [← X_mul_mon, ← X_mul_mon, ← X_mul_mon, ← X_mul_mon, ← mul_assoc, ← mul_assoc, ← sub_mul]
        refine Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, k, i, l, rfl⟩))
    have swapP : ∀ (m : RVar J ι →₀ ℕ) (j : J) (i l : ι), 0 < m (Sum.inr (j, i)) →
        0 < m (Sum.inl i) → ∃ m₁, deg J ι m₁ = deg J ι m ∧ 0 < m₁ (Sum.inr (j, l)) ∧
        (monomial m 1 - monomial m₁ 1 : MvPolynomial (RVar J ι) C) ∈ resIdeal J ι C := by
      intro m j i l h1 h2
      obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Finsupp.single (Sum.inr (j, i)) 1 :=
        ⟨m - Finsupp.single _ 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)).symm⟩
      have h2 : 0 < m (Sum.inl i) := by
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by simp)] at h2
        exact h2
      obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Finsupp.single (Sum.inl i) 1 :=
        ⟨m - Finsupp.single _ 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)).symm⟩
      refine ⟨m + Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr (j, l)) 1, ?_, ?_, ?_⟩
      · have : ∀ i : ι, deg J ι (Finsupp.single (Sum.inl i) 1) +
            deg J ι (Finsupp.single (Sum.inr (j, i)) 1) = Pi.single (Sum.inl j) 1 := by
          intro i; rw [deg_vP, deg_vA]; abel
        rw [map_add, map_add, map_add, map_add, add_assoc, this, add_assoc, this]
      · simp
      · rw [← X_mul_mon, ← X_mul_mon, ← X_mul_mon, ← X_mul_mon, ← mul_assoc, ← mul_assoc, ← sub_mul]
        refine Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.subset_span ⟨j, i, l, ?_⟩))
        simp only [vP, vA]; ring
    intro m m' hn hd
    obtain ⟨j, hj⟩ : ∃ j, 0 < deg J ι m (Sum.inl j) := by
      by_contra h; push Not at h
      have := Finset.sum_nonpos fun j (_ : j ∈ univ) => h j
      rw [hn] at this; push_cast at this; linarith
    have ex : ∀ m : RVar J ι →₀ ℕ, 0 < deg J ι m (Sum.inl j) → ∃ i, 0 < m (Sum.inr (j, i)) := by
      intro m h
      by_contra hc; push Not at hc
      rw [deg_inl, Finset.sum_eq_zero fun i _ => by simpa using hc i] at h
      exact lt_irrefl _ h
    obtain ⟨i, hi⟩ := ex m hj
    obtain ⟨l, hl⟩ := ex m' (hd ▸ hj)
    have fin1 : ∀ m₁, deg J ι m₁ = deg J ι m → 0 < m₁ (Sum.inr (j, l)) →
        (monomial m 1 - monomial m₁ 1 : MvPolynomial (RVar J ι) C) ∈ resIdeal J ι C →
        (monomial m 1 - monomial m' 1 : MvPolynomial (RVar J ι) C) ∈ resIdeal J ι C := by
      intro m₁ h1 h2 h3
      have := add_mem h3 (strip m₁ m' j l (by rw [h1, hn]) (h1.trans hd) h2 hl)
      rwa [sub_add_sub_cancel] at this
    by_cases hil : i = l
    · subst hil; exact strip m m' j i hn hd hi hl
    by_cases hP : 0 < m (Sum.inl i)
    · obtain ⟨m₁, h1, h2, h3⟩ := swapP m j i l hi hP
      exact fin1 m₁ h1 h2 h3
    by_cases hA : ∃ k, 0 < m (Sum.inr (k, l))
    · obtain ⟨k, hk⟩ := hA
      obtain ⟨m₁, h1, h2, h3⟩ := swapA m j k i l hil hi hk
      exact fin1 m₁ h1 h2 h3
    -- otherwise the column `i` is used in `m'`
    have hneg : deg J ι m (Sum.inr i) < 0 := by
      rw [deg_inr, show m (Sum.inl i) = 0 by lia]
      have := Finset.single_le_sum (f := fun j => (m (Sum.inr (j, i)) : ℤ))
        (fun _ _ => by positivity) (mem_univ j)
      have h' : (0 : ℤ) < m (Sum.inr (j, i)) := by exact_mod_cast hi
      push_cast; linarith
    obtain ⟨k, hk⟩ : ∃ k, 0 < m' (Sum.inr (k, i)) := by
      by_contra hc; push Not at hc
      rw [hd, deg_inr, Finset.sum_eq_zero fun k _ => by simpa using hc k] at hneg
      have : (0 : ℤ) ≤ m' (Sum.inl i) := by positivity
      linarith
    obtain ⟨m₁, h1, h2, h3⟩ := swapA m' j k l i (Ne.symm hil) hl hk
    have := sub_mem (strip m m₁ j i hn (hd.trans h1.symm) hi h2) h3
    have e : (monomial m 1 - monomial m₁ 1 - (monomial m' 1 - monomial m₁ 1) :
      MvPolynomial (RVar J ι) C) = monomial m 1 - monomial m' 1 := by ring
    rwa [e] at this

lemma resIdeal_le_ker : resIdeal J ι C ≤ RingHom.ker (param J ι C).toRingHom := by
  have hP : ∀ i, param J ι C (vP J ι C i) = AddMonoidAlgebra.single (deg J ι (Finsupp.single (Sum.inl i) 1)) 1 :=
    fun i => param_monomial _ _ _ _ _
  have hA : ∀ j i, param J ι C (vA C j i) = AddMonoidAlgebra.single (deg J ι (Finsupp.single (Sum.inr (j, i)) 1)) 1 :=
    fun j i => param_monomial _ _ _ _ _
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨j, i, l, rfl⟩
    have : ∀ i : ι, deg J ι (Finsupp.single (Sum.inl i) 1) +
        deg J ι (Finsupp.single (Sum.inr (j, i)) 1) = Pi.single (Sum.inl j) 1 := by
      intro i; rw [deg_vP, deg_vA]; abel
    change param J ι C _ = 0
    simp only [map_sub, map_mul, hP, hA, AddMonoidAlgebra.single_mul_single, this,
      sub_self]
  · rintro _ ⟨j, k, i, l, rfl⟩
    have : deg J ι (Finsupp.single (Sum.inr (j, i)) 1) + deg J ι (Finsupp.single (Sum.inr (k, l)) 1)
            = deg J ι (Finsupp.single (Sum.inr (j, l)) 1) + deg J ι (Finsupp.single (Sum.inr (k, i)) 1) := by
      simp only [deg_vA]; abel
    change param J ι C _ = 0
    simp only [map_sub, map_mul, hA, AddMonoidAlgebra.single_mul_single, this,
      sub_self]

/-- **The residual ideal is the toric ideal.** -/
theorem ker_param : RingHom.ker (param J ι C).toRingHom = resIdeal J ι C := by
  classical
  refine le_antisymm (fun f hf => ?_) resIdeal_le_ker
  let s : Lat J ι → (RVar J ι →₀ ℕ) := fun e => if h : ∃ m, deg J ι m = e then h.choose else 0
  have hs : ∀ m, deg J ι (s (deg J ι m)) = deg J ι m := by
    intro m
    have h : ∃ m', deg J ι m' = deg J ι m := ⟨m, rfl⟩
    have : s (deg J ι m) = h.choose := dite_eq_left h
    rw [this]; exact h.choose_spec
  let Φ : MvPolynomial (RVar J ι) C →ₗ[C] MvPolynomial (RVar J ι) C :=
    AddMonoidAlgebra.mapDomainLinearMap C C (fun m => s (deg J ι m))
  have h1 : Φ f = 0 := by
    have : Φ f = AddMonoidAlgebra.mapDomainLinearMap C C s (param J ι C f) := by
      apply AddMonoidAlgebra.coeff_injective
      exact Finsupp.mapDomain_comp (f := deg J ι) (g := s) (v := f.coeff)
    rw [this]
    have h2 : param J ι C f = 0 := hf
    rw [h2, map_zero]
  have h2 : ∀ f, f - Φ f ∈ resIdeal J ι C := by
    intro f
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      have e : Φ (monomial m c) = monomial (s (deg J ι m)) c := AddMonoidAlgebra.mapDomain_single
      have e2 : ∀ m, (monomial m c : MvPolynomial (RVar J ι) C) = MvPolynomial.C c * monomial m 1 := by
        intro m; rw [C_mul_monomial, mul_one]
      rw [e, e2, e2 (s _), ← mul_sub]
      refine Ideal.mul_mem_left _ _ (sub_mem_of_deg (∑ j, deg J ι m (Sum.inl j)).toNat _ _ ?_ (hs m).symm)
      rw [Int.toNat_of_nonneg]
      exact Finset.sum_nonneg fun j _ => by rw [deg_inl]; positivity
    | add p q hp hq =>
      rw [map_add]
      have := add_mem hp hq
      convert this using 1; ring
  have := h2 f
  rwa [h1, sub_zero] at this

variable (J ι C) in
/-- `∏ᵢ Pᵢ`. -/
def prodP : MvPolynomial (RVar J ι) C := ∏ i, vP J ι C i

lemma isUnit_param_prodP : IsUnit (param J ι C (prodP J ι C)) := by
  rw [prodP, map_prod]
  refine (IsUnit.prod_univ_iff (f := fun i => param J ι C (vP J ι C i))).mpr fun i => ?_
  rw [show param J ι C (vP J ι C i) = AddMonoidAlgebra.single (deg J ι (Finsupp.single (Sum.inl i) 1)) 1
    from param_monomial _ _ _ _ _]
  exact IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-deg J ι (Finsupp.single (Sum.inl i) 1)) 1) (by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl)

/-- **Residual closure.** Saturating the raw incidence equations by `∏ Pᵢ` (that is, taking the
closure of the locus where no mark is at the node) adds exactly the `2 × 2` minors of `(αⱼᵢ)`. -/
theorem mem_resIdeal_iff_saturation (x : MvPolynomial (RVar J ι) C) :
    x ∈ resIdeal J ι C ↔ ∃ n : ℕ, prodP J ι C ^ n * x ∈ rawIdeal J ι C := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨1, ?_⟩
    rw [pow_one, mul_add]
    refine add_mem (Ideal.mul_mem_left _ _ hy) ?_
    clear hx
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, k, i, l, rfl⟩ := ha
      by_cases h : i = l
      · subst h; rw [sub_self, mul_zero]; exact zero_mem _
      · rw [prodP, ← Finset.mul_prod_erase _ _ (mem_univ i),
          ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm h, mem_univ l⟩)]
        have h1 : vP J ι C i * vA C j i - vP J ι C l * vA C j l ∈ rawIdeal J ι C :=
          Ideal.subset_span ⟨j, i, l, rfl⟩
        have h2 : vP J ι C l * vA C k l - vP J ι C i * vA C k i ∈ rawIdeal J ι C :=
          Ideal.subset_span ⟨k, l, i, rfl⟩
        have := Ideal.mul_mem_left _ (∏ x ∈ (univ.erase i).erase l, vP J ι C x)
          (add_mem (Ideal.mul_mem_left _ (vP J ι C l * vA C k l) h1)
          (Ideal.mul_mem_left _ (vP J ι C l * vA C j l) h2))
        convert this using 1; ring
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ ha
  · rintro ⟨n, hn⟩
    have h1 := resIdeal_le_ker (Ideal.mem_sup_left hn)
    change param J ι C _ = 0 at h1
    rw [map_mul, map_pow] at h1
    rw [← ker_param]
    change param J ι C x = 0
    exact ((isUnit_param_prodP.pow n).mul_right_eq_zero).mp h1

end
end McKay
