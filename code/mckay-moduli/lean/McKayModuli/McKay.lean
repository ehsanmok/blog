import Mathlib

/-!
# The McKay resolution ranks

The universal algebra on an interior chart is
`A[X, Y] / (X^(n+1-t) - u Y^t, Y^(t+1) - v X^(n-t), XY - uv)`.
In the hook basis `Y^t, …, Y, 1, X, …, X^(n-t)` it is a representation of the cyclic quiver:
`X` moves each basis vector one step up and `Y` one step down, with weights.
-/
open Finset
namespace McKay
noncomputable section

/-! ### Koszul homology of two commuting operators -/
section koszul
variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] (a b : Module.End k M)

/-- First Koszul map. -/
def kosz₁ : M × M →ₗ[k] M := a.coprod b
/-- Second Koszul map. -/
def kosz₂ : M →ₗ[k] M × M := (-b).prod a

/-- `β₀`: dimension of `M / (aM + bM)`. -/
def betti₀ : ℕ := Module.finrank k (M ⧸ LinearMap.range (kosz₁ a b))
/-- `β₁`: dimension of the middle Koszul homology. -/
def betti₁ : ℕ := Module.finrank k
  (LinearMap.ker (kosz₁ a b) ⧸ (LinearMap.range (kosz₂ a b)).submoduleOf (LinearMap.ker (kosz₁ a b)))
/-- `β₂`: dimension of the common kernel. -/
def betti₂ : ℕ := Module.finrank k (LinearMap.ker (kosz₂ a b))

theorem betti_euler [FiniteDimensional k M] (h : a * b = b * a) :
    betti₁ a b = betti₀ a b + betti₂ a b := by
  have hle : LinearMap.range (kosz₂ a b) ≤ LinearMap.ker (kosz₁ a b) := by
    rintro _ ⟨m, rfl⟩
    have := LinearMap.congr_fun h m
    simp only [mul_apply_eq_comp] at this
    simp [kosz₁, kosz₂, this]
  have h1 := LinearMap.finrank_range_add_finrank_ker (kosz₁ a b)
  have h2 := LinearMap.finrank_range_add_finrank_ker (kosz₂ a b)
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range (kosz₁ a b))
  have h4 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (kosz₂ a b)).submoduleOf (LinearMap.ker (kosz₁ a b)))
  have h5 : Module.finrank k ((LinearMap.range (kosz₂ a b)).submoduleOf (LinearMap.ker (kosz₁ a b))) =
      Module.finrank k (LinearMap.range (kosz₂ a b)) :=
    LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle)
  rw [Module.finrank_prod] at h1
  simp only [betti₀, betti₁, betti₂]
  lia
end koszul

section hook
variable {A : Type*} [CommRing A] {n : ℕ} (t : ℕ) (u v : A)

/-- Weight of `X` from position `j` to `j + 1`. -/
def up (j : Fin (n + 1)) : A := if j = Fin.last n then u else if (j : ℕ) < t then u * v else 1
/-- Weight of `Y` from position `j + 1` to `j`. -/
def down (j : Fin (n + 1)) : A := if j = Fin.last n then v else if (j : ℕ) < t then 1 else u * v

lemma up_mul_down (j : Fin (n + 1)) : up t u v j * down t u v j = u * v := by
  unfold up down; split_ifs <;> ring

/-- Multiplication by `X` in the hook basis. -/
def opX : Module.End A (Fin (n + 1) → A) where
  toFun m j := up t u v (j - 1) * m (j - 1)
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

/-- Multiplication by `Y` in the hook basis. -/
def opY : Module.End A (Fin (n + 1) → A) where
  toFun m j := down t u v j * m (j + 1)
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

lemma opX_apply (m : Fin (n + 1) → A) (j) : opX t u v m j = up t u v (j - 1) * m (j - 1) := rfl
lemma opY_apply (m : Fin (n + 1) → A) (j) : opY t u v m j = down t u v j * m (j + 1) := rfl

lemma opX_mul_opY : opX t u v * opY t u v = (u * v) • (1 : Module.End A (Fin (n + 1) → A)) := by
  refine LinearMap.ext fun m => funext fun j => ?_
  change up t u v (j - 1) * (down t u v (j - 1) * m (j - 1 + 1)) = (u * v) * m j
  rw [← mul_assoc, up_mul_down, sub_add_cancel]

lemma opY_mul_opX : opY t u v * opX t u v = (u * v) • (1 : Module.End A (Fin (n + 1) → A)) := by
  refine LinearMap.ext fun m => funext fun j => ?_
  change down t u v j * (up t u v (j + 1 - 1) * m (j + 1 - 1)) = (u * v) * m j
  rw [add_sub_cancel_right, ← mul_assoc, mul_comm (down _ _ _ _), up_mul_down]

lemma opX_single (j : Fin (n + 1)) :
    opX t u v (Pi.single j 1) = up t u v j • Pi.single (j + 1) 1 := by
  funext i
  rw [opX_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j + 1
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (by rw [← e]; simp))]; simp

lemma opY_single (j : Fin (n + 1)) :
    opY t u v (Pi.single (j + 1) 1) = down t u v j • Pi.single j 1 := by
  funext i
  rw [opY_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (by simpa using e))]; simp

lemma castSucc_add_one (j : Fin n) : j.castSucc + 1 = j.succ := by simp

/-- The common kernel lives on the two tips of the hook. -/
lemma mem_ker_iff (ht : 0 < t) (htn : t < n) (m : Fin (n + 1) → A) :
    (opX t u v m = 0 ∧ opY t u v m = 0) ↔
      (v * m 0 = 0 ∧ u * m (Fin.last n) = 0 ∧ ∀ j, j ≠ 0 → j ≠ Fin.last n → m j = 0) := by
  have hX : opX t u v m = 0 ↔ ∀ j, up t u v j * m j = 0 := by
    constructor
    · intro h j
      have := congrFun h (j + 1)
      rwa [opX_apply, add_sub_cancel_right] at this
    · intro h; funext j; exact h _
  have hY : opY t u v m = 0 ↔ ∀ j, down t u v j * m (j + 1) = 0 :=
    ⟨fun h j => congrFun h j, fun h => funext h⟩
  rw [hX, hY]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [down] using h2 (Fin.last n), by simpa [up] using h1 (Fin.last n), ?_⟩
    intro j h0 hl
    by_cases hj : (j : ℕ) ≤ t
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h0
      have h3 := h2 i.castSucc
      rw [castSucc_add_one, down, ite_eq_right (Fin.castSucc_lt_last i).ne, ite_eq_left, one_mul] at h3
      · exact h3
      · simp at hj ⊢; lia
    · have h3 := h1 j
      rwa [up, ite_eq_right hl, ite_eq_right (by lia), one_mul] at h3
  · rintro ⟨h1, h2, h3⟩
    have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; lia
    constructor
    · intro j
      by_cases hl : j = Fin.last n
      · subst hl; simpa [up] using h2
      · by_cases h0 : j = 0
        · subst h0
          rw [up, ite_eq_right hl, ite_eq_left (by simpa using ht), mul_assoc, h1, mul_zero]
        · rw [h3 j h0 hl, mul_zero]
    · intro j
      induction j using Fin.lastCases with
      | last => simpa [down] using h1
      | cast j =>
        rw [castSucc_add_one]
        by_cases hl : j.succ = Fin.last n
        · have : ¬ ((j.castSucc : Fin (n + 1)) : ℕ) < t := by
            have := congrArg Fin.val hl; simp at this ⊢; lia
          rw [hl, down, ite_eq_right (Fin.castSucc_lt_last j).ne, ite_eq_right this, mul_comm u v,
            mul_assoc, h2, mul_zero]
        · rw [h3 _ (Fin.succ_ne_zero j) hl, mul_zero]

/-- The image `XM + YM` is the set of vectors whose middle coordinate lies in `(uv)`. -/
lemma mem_range_iff (ht : 0 < t) (htn : t < n) (m : Fin (n + 1) → A) :
    (∃ x y, opX t u v x + opY t u v y = m) ↔ m ⟨t, by lia⟩ ∈ Ideal.span {u * v} := by
  constructor
  · rintro ⟨x, y, rfl⟩
    have h1 : (⟨t, by lia⟩ : Fin (n + 1)) - 1 = (⟨t - 1, by lia⟩ : Fin n).castSucc := by
      rw [sub_eq_iff_eq_add, castSucc_add_one]; ext; simp; lia
    rw [Pi.add_apply, opX_apply, opY_apply, h1, up, down, ite_eq_right (Fin.castSucc_lt_last _).ne,
      ite_eq_left (by simp; lia), ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; lia),
      ite_eq_right (by simp), ← mul_add]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
    have hs : ∀ j, ∃ x y, opX t u v x + opY t u v y = Pi.single j (m j) := by
      intro j
      rcases lt_trichotomy (j : ℕ) t with hj | hj | hj
      · refine ⟨0, Pi.single (j + 1) (m j), ?_⟩
        have hl : j ≠ Fin.last n := by rintro rfl; simp at hj; lia
        have : (Pi.single (j + 1) (m j) : Fin (n + 1) → A) = m j • Pi.single (j + 1) 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [map_zero, zero_add, this, map_smul, opY_single, down, ite_eq_right hl, ite_eq_left hj,
          one_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      · have hj' : j = ⟨t, by lia⟩ := Fin.ext hj
        have hl : j ≠ Fin.last n := by rintro rfl; simp at hj; lia
        refine ⟨0, Pi.single (j + 1) c, ?_⟩
        have : (Pi.single (j + 1) c : Fin (n + 1) → A) = c • Pi.single (j + 1) 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [map_zero, zero_add, this, map_smul, opY_single, down, ite_eq_right hl,
          ite_eq_right (by lia), ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, smul_eq_mul, mul_one,
          hj', hc, mul_comm]
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 by rintro rfl; simp at hj)
        refine ⟨Pi.single i.castSucc (m i.succ), 0, ?_⟩
        have : (Pi.single i.castSucc (m i.succ) : Fin (n + 1) → A) =
            m i.succ • Pi.single i.castSucc 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [map_zero, add_zero, this, map_smul, opX_single, up,
          ite_eq_right (Fin.castSucc_lt_last i).ne, ite_eq_right (by simp at hj ⊢; lia), one_smul,
          castSucc_add_one, ← Pi.single_smul, smul_eq_mul, mul_one]
    choose x y hxy using hs
    refine ⟨∑ j, x j, ∑ j, y j, ?_⟩
    rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hxy j]
    exact Finset.univ_sum_single m
end hook

section ranks
variable (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
  {n : ℕ} (t : ℕ) (u v : A)

/-- `X` as a `k`-linear operator. -/
def kX (n t : ℕ) (u v : A) : Module.End k (Fin (n + 1) → A) := (opX t u v).restrictScalars k
/-- `Y` as a `k`-linear operator. -/
def kY (n t : ℕ) (u v : A) : Module.End k (Fin (n + 1) → A) := (opY t u v).restrictScalars k

lemma finrank_ann (x : A) :
    Module.finrank k (LinearMap.ker (LinearMap.mulLeft k x)) = Module.finrank k (A ⧸ Ideal.span {x}) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.mulLeft k x)
  have h2 := Submodule.finrank_quotient_add_finrank ((Ideal.span {x}).restrictScalars k)
  have h3 : LinearMap.range (LinearMap.mulLeft k x) = (Ideal.span {x}).restrictScalars k := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨z, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, h.symm⟩⟩
  rw [h3] at h1
  have h4 : Module.finrank k (A ⧸ (Ideal.span {x}).restrictScalars k) =
    Module.finrank k (A ⧸ Ideal.span {x}) := rfl
  lia

/-- **`β₀`** of the transform. -/
theorem betti₀_hook (ht : 0 < t) (htn : t < n) :
    betti₀ (kX k n t u v) (kY k n t u v) = Module.finrank k (A ⧸ Ideal.span {u * v}) := by
  let f : (Fin (n + 1) → A) →ₗ[k] A ⧸ Ideal.span {u * v} :=
    (Ideal.Quotient.mkₐ k (Ideal.span {u * v})).toLinearMap.comp (LinearMap.proj ⟨t, by lia⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨fun _ => y, rfl⟩
  have hk : LinearMap.range (kosz₁ (kX k n t u v) (kY k n t u v)) = LinearMap.ker f := by
    ext m
    have h1 : m ∈ LinearMap.ker f ↔ m ⟨t, by lia⟩ ∈ Ideal.span {u * v} := by
      rw [LinearMap.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem
    rw [h1, ← mem_range_iff t u v ht htn, LinearMap.mem_range, Prod.exists]
    rfl
  rw [betti₀, hk]
  exact (f.quotKerEquivOfSurjective hf).finrank_eq

/-- **`β₂`** of the transform. -/
theorem betti₂_hook (ht : 0 < t) (htn : t < n) :
    betti₂ (kX k n t u v) (kY k n t u v) =
      Module.finrank k (A ⧸ Ideal.span {v}) + Module.finrank k (A ⧸ Ideal.span {u}) := by
  have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; lia
  have hmem : ∀ m, m ∈ LinearMap.ker (kosz₂ (kX k n t u v) (kY k n t u v)) ↔
      (v * m 0 = 0 ∧ u * m (Fin.last n) = 0 ∧ ∀ j, j ≠ 0 → j ≠ Fin.last n → m j = 0) := by
    intro m
    rw [← mem_ker_iff t u v ht htn, LinearMap.mem_ker, and_comm]
    change (-(opY t u v m), opX t u v m) = 0 ↔ _
    rw [Prod.mk_eq_zero, neg_eq_zero]
  let e : LinearMap.ker (kosz₂ (kX k n t u v) (kY k n t u v)) ≃ₗ[k]
      LinearMap.ker (LinearMap.mulLeft k v) × LinearMap.ker (LinearMap.mulLeft k u) :=
    { toFun := fun m => (⟨m.1 0, ((hmem _).mp m.2).1⟩, ⟨m.1 (Fin.last n), ((hmem _).mp m.2).2.1⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨Pi.single 0 x.1.1 + Pi.single (Fin.last n) x.2.1, (hmem _).mpr (by
        have h1 : v * x.1.1 = 0 := x.1.2
        have h2 : u * x.2.1 = 0 := x.2.2
        refine ⟨by simp [Pi.single_eq_of_ne h0l, h1], by simp [Pi.single_eq_of_ne h0l.symm, h2], ?_⟩
        intro j hj hl
        simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hl])⟩
      left_inv := by
        rintro ⟨m, hm⟩
        have h3 := ((hmem m).mp hm).2.2
        refine Subtype.ext (funext fun j => ?_)
        by_cases h : j = 0
        · subst h; simp [Pi.single_eq_of_ne h0l]
        · by_cases hl : j = Fin.last n
          · subst hl; simp [Pi.single_eq_of_ne h]
          · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hl, h3 j h hl]
      right_inv := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [Pi.single_eq_of_ne h0l]
        · simp [Pi.single_eq_of_ne h0l.symm] }
  rw [betti₂, e.finrank_eq, Module.finrank_prod, finrank_ann, finrank_ann]

/-- **`β₁`** of the transform. -/
theorem betti₁_hook (ht : 0 < t) (htn : t < n) :
    betti₁ (kX k n t u v) (kY k n t u v) = Module.finrank k (A ⧸ Ideal.span {u * v}) +
      (Module.finrank k (A ⧸ Ideal.span {v}) + Module.finrank k (A ⧸ Ideal.span {u})) := by
  rw [betti_euler, betti₀_hook k t u v ht htn, betti₂_hook k t u v ht htn]
  apply LinearMap.ext; intro m
  have h1 := LinearMap.congr_fun (opX_mul_opY (n := n) t u v) m
  have h2 := LinearMap.congr_fun (opY_mul_opX (n := n) t u v) m
  exact h1.trans h2.symm
end ranks

/-! ### The hook module is the universal algebra -/
section presentation
variable {A : Type*} [CommRing A] (n t : ℕ) (u v : A)
open MvPolynomial

/-- Relations of the universal algebra on an interior chart. -/
def chartIdeal : Ideal (MvPolynomial (Fin 2) A) := Ideal.span
  {X 0 ^ (n + 1 - t) - C u * X 1 ^ t, X 1 ^ (t + 1) - C v * X 0 ^ (n - t), X 0 * X 1 - C (u * v)}

/-- The universal algebra. -/
abbrev ChartAlg := MvPolynomial (Fin 2) A ⧸ chartIdeal n t u v

/-- The hook monomial in position `j`. -/
def hookMon (j : Fin (n + 1)) : ChartAlg n t u v :=
  Ideal.Quotient.mk _ (if (j : ℕ) ≤ t then X 1 ^ (t - j) else X 0 ^ (j - t))

lemma smul_eq_mk (c : A) (x : ChartAlg n t u v) : c • x = Ideal.Quotient.mk _ (C c) * x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, C_mul']; rfl

lemma rel₁ : (Ideal.Quotient.mk (chartIdeal n t u v) (X 0)) ^ (n + 1 - t) =
    Ideal.Quotient.mk _ (C u) * (Ideal.Quotient.mk (chartIdeal n t u v) (X 1)) ^ t := by
  have h : X 0 ^ (n + 1 - t) - C u * X 1 ^ t ∈ chartIdeal n t u v := Ideal.subset_span (by simp)
  have := Ideal.Quotient.eq.mpr h
  simpa only [map_mul, map_pow] using this
lemma rel₂ : (Ideal.Quotient.mk (chartIdeal n t u v) (X 1)) ^ (t + 1) =
    Ideal.Quotient.mk _ (C v) * (Ideal.Quotient.mk (chartIdeal n t u v) (X 0)) ^ (n - t) := by
  have h : X 1 ^ (t + 1) - C v * X 0 ^ (n - t) ∈ chartIdeal n t u v := Ideal.subset_span (by simp)
  have := Ideal.Quotient.eq.mpr h
  simpa only [map_mul, map_pow] using this
lemma rel₃ : (Ideal.Quotient.mk (chartIdeal n t u v) (X 0)) *
    (Ideal.Quotient.mk (chartIdeal n t u v) (X 1)) = Ideal.Quotient.mk _ (C (u * v)) := by
  have h : X 0 * X 1 - C (u * v) ∈ chartIdeal n t u v := Ideal.subset_span (by simp)
  have := Ideal.Quotient.eq.mpr h
  simpa only [map_mul, map_pow] using this

lemma X0_mul_hook (ht : 0 < t) (htn : t < n) (j : Fin (n + 1)) :
    Ideal.Quotient.mk _ (X 0) * hookMon n t u v j = up t u v j • hookMon n t u v (j + 1) := by
  rw [smul_eq_mk]
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.last_add_one, up, ite_eq_left rfl, hookMon, hookMon, ite_eq_right (by simp; lia),
      ite_eq_left (by simp), map_pow, ← pow_succ', map_pow]
    simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]
    rw [← rel₁]; congr 1; lia
  | cast j =>
    rw [castSucc_add_one, up, ite_eq_right (Fin.castSucc_lt_last j).ne, hookMon, hookMon]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases lt_trichotomy (j : ℕ) t with h | h | h
    · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_left (by lia), ← rel₃, map_pow, map_pow, mul_assoc,
        ← pow_succ']
      congr 2; lia
    · rw [ite_eq_left h.le, ite_eq_right (by lia), ite_eq_right (by lia), C_1, map_one, one_mul, ← map_mul]
      congr 1; simp [h]
    · rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia), C_1, map_one, one_mul,
        ← map_mul, ← pow_succ']
      congr 2; lia

lemma X1_mul_hook (ht : 0 < t) (htn : t < n) (j : Fin (n + 1)) :
    Ideal.Quotient.mk _ (X 1) * hookMon n t u v (j + 1) = down t u v j • hookMon n t u v j := by
  rw [smul_eq_mk]
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.last_add_one, down, ite_eq_left rfl, hookMon, hookMon, ite_eq_left (by simp),
      ite_eq_right (by simp; lia), map_pow, ← pow_succ', map_pow]
    simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]
    exact rel₂ n t u v
  | cast j =>
    rw [castSucc_add_one, down, ite_eq_right (Fin.castSucc_lt_last j).ne, hookMon, hookMon]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases lt_trichotomy (j : ℕ) t with h | h | h
    · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_left (by lia), C_1, map_one, one_mul, ← map_mul,
        ← pow_succ']
      congr 2; lia
    · rw [ite_eq_right (by lia), ite_eq_left h.le, ite_eq_right (by lia), ← rel₃]
      simp [h, mul_comm]
    · rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia), ← rel₃,
        mul_comm (Ideal.Quotient.mk _ (X 0)), mul_assoc, ← map_mul _ (X 0), ← pow_succ']
      congr 3; lia

/-- From coordinates to the algebra. -/
def hookMap : (Fin (n + 1) → A) →ₗ[A] ChartAlg n t u v := Fintype.linearCombination A (hookMon n t u v)

lemma hookMap_single (j) : hookMap n t u v (Pi.single j 1) = hookMon n t u v j := by
  rw [hookMap, Fintype.linearCombination_apply_single, one_smul]

lemma hookMap_opX (ht : 0 < t) (htn : t < n) (m) :
    hookMap n t u v (opX t u v m) = Ideal.Quotient.mk _ (X 0) * hookMap n t u v m := by
  have : (hookMap n t u v).comp (opX t u v) =
      (LinearMap.mulLeft A (Ideal.Quotient.mk _ (X 0))).comp (hookMap n t u v) := by
    refine (Pi.basisFun A (Fin (n + 1))).ext fun j => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, opX_single, map_smul,
      hookMap_single, hookMap_single, LinearMap.mulLeft_apply, X0_mul_hook n t u v ht htn]
  exact LinearMap.congr_fun this m

lemma hookMap_opY (ht : 0 < t) (htn : t < n) (m) :
    hookMap n t u v (opY t u v m) = Ideal.Quotient.mk _ (X 1) * hookMap n t u v m := by
  have : (hookMap n t u v).comp (opY t u v) =
      (LinearMap.mulLeft A (Ideal.Quotient.mk _ (X 1))).comp (hookMap n t u v) := by
    refine (Pi.basisFun A (Fin (n + 1))).ext fun j => ?_
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp⟩
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, opY_single, map_smul,
      hookMap_single, hookMap_single, LinearMap.mulLeft_apply, X1_mul_hook n t u v ht htn]
  exact LinearMap.congr_fun this m

lemma hookMap_surjective (ht : 0 < t) (htn : t < n) : Function.Surjective (hookMap n t u v) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a • Pi.single ⟨t, by lia⟩ 1, ?_⟩
    rw [map_smul, hookMap_single, hookMon, ite_eq_left le_rfl, Nat.sub_self, pow_zero, map_one,
      smul_eq_mk, mul_one]
  | add f g hf hg =>
    obtain ⟨x, hx⟩ := hf; obtain ⟨y, hy⟩ := hg
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
  | mul_X f i hf =>
    obtain ⟨x, hx⟩ := hf
    fin_cases i
    · exact ⟨opX t u v x, by rw [hookMap_opX n t u v ht htn, hx, mul_comm, ← map_mul]; rfl⟩
    · exact ⟨opY t u v x, by rw [hookMap_opY n t u v ht htn, hx, mul_comm, ← map_mul]; rfl⟩

lemma opX_pow_single (htn : t < n) (i : ℕ) (hi : t + i ≤ n) :
    (opX t u v ^ i) (Pi.single (⟨t, by lia⟩ : Fin (n + 1)) 1) = Pi.single ⟨t + i, by lia⟩ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (⟨t + i, by lia⟩ : Fin (n + 1)) = (⟨t + i, by lia⟩ : Fin n).castSucc := rfl
    rw [pow_succ', mul_apply_eq_comp, ih (by lia), e, opX_single, castSucc_add_one, up,
      ite_eq_right (Fin.castSucc_lt_last _).ne, ite_eq_right (by simp), one_smul]
    rfl

lemma opY_pow_single (htn : t < n) (i : ℕ) (hi : i ≤ t) :
    (opY t u v ^ i) (Pi.single (⟨t, by lia⟩ : Fin (n + 1)) 1) = Pi.single ⟨t - i, by lia⟩ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (⟨t - i, by lia⟩ : Fin (n + 1)) = (⟨t - (i + 1), by lia⟩ : Fin n).castSucc + 1 := by
      rw [castSucc_add_one]; ext; simp; lia
    rw [pow_succ', mul_apply_eq_comp, ih (by lia), e, opY_single, down,
      ite_eq_right (Fin.castSucc_lt_last _).ne, ite_eq_left (by simp; lia), one_smul]
    rfl

/-- The chart algebra is free on the hook monomials. -/
theorem hookMap_bijective (ht : 0 < t) (htn : t < n) : Function.Bijective (hookMap n t u v) := by
  refine ⟨?_, hookMap_surjective n t u v ht htn⟩
  have hcomm : ∀ x ∈ ({opX t u v, opY t u v} : Set (Module.End A (Fin (n + 1) → A))),
      ∀ y ∈ ({opX t u v, opY t u v} : Set (Module.End A (Fin (n + 1) → A))), x * y = y * x := by
    rintro _ (rfl | rfl) _ (rfl | rfl)
    · rfl
    · rw [opX_mul_opY, opY_mul_opX]
    · rw [opX_mul_opY, opY_mul_opX]
    · rfl
  have := Algebra.isMulCommutative_adjoin A (fun x hx y hy _ => hcomm x hx y hy)
  letI : CommRing (Algebra.adjoin A ({opX t u v, opY t u v} : Set (Module.End A (Fin (n + 1) → A)))) :=
    { Subalgebra.toRing _ with mul_comm := this.is_comm.comm }
  let g : Fin 2 → Algebra.adjoin A ({opX t u v, opY t u v} : Set (Module.End A (Fin (n + 1) → A))) :=
    ![⟨opX t u v, Algebra.subset_adjoin (by simp)⟩, ⟨opY t u v, Algebra.subset_adjoin (by simp)⟩]
  let one : Fin (n + 1) → A := Pi.single ⟨t, by lia⟩ 1
  let φ : MvPolynomial (Fin 2) A →ₗ[A] (Fin (n + 1) → A) :=
    (LinearMap.applyₗ one).comp ((Subalgebra.val _).toLinearMap.comp (aeval g).toLinearMap)
  have hφ : ∀ f, φ f = (aeval g f).1 one := fun _ => rfl
  have hX : ∀ f, φ (X 0 * f) = opX t u v (φ f) := fun f => by
    rw [hφ, hφ, map_mul, aeval_X]; rfl
  have hY : ∀ f, φ (X 1 * f) = opY t u v (φ f) := fun f => by
    rw [hφ, hφ, map_mul, aeval_X]; rfl
  have h1 : φ 1 = one := by rw [hφ, map_one]; rfl
  have hXp : ∀ i, φ (X 0 ^ i) = (opX t u v ^ i) one := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, h1]; rfl
    | succ i ih => rw [pow_succ', hX, ih, pow_succ', mul_apply_eq_comp]
  have hYp : ∀ i, φ (X 1 ^ i) = (opY t u v ^ i) one := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, h1]; rfl
    | succ i ih => rw [pow_succ', hY, ih, pow_succ', mul_apply_eq_comp]
  have hC : ∀ (c : A) f, φ (C c * f) = c • φ f := fun c f => by rw [C_mul', map_smul]
  have hker : ∀ f ∈ chartIdeal n t u v, φ f = 0 := by
    intro f hf
    have hz : ∀ r, φ r = 0 → ∀ f, φ (f * r) = 0 := by
      intro r hr f
      rw [hφ, map_mul, MulMemClass.coe_mul, mul_apply_eq_comp, ← hφ r, hr, map_zero]
    refine Submodule.span_induction (p := fun f _ => φ f = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero]) (fun a x _ hx => hz x hx a) hf
    rintro _ (rfl | rfl | rfl)
    · rw [map_sub, hC, hXp, hYp, opY_pow_single n t u v htn t le_rfl,
        show n + 1 - t = (n - t) + 1 by lia, pow_succ', mul_apply_eq_comp,
        opX_pow_single n t u v htn (n - t) (by lia), sub_eq_zero]
      have e : (⟨t + (n - t), by lia⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; lia
      have e' : (⟨t - t, by lia⟩ : Fin (n + 1)) = 0 := by ext; simp
      rw [e, e', opX_single, up, ite_eq_left rfl, Fin.last_add_one]
    · rw [map_sub, hC, hXp, hYp, pow_succ', mul_apply_eq_comp, opY_pow_single n t u v htn t le_rfl,
        opX_pow_single n t u v htn (n - t) (by lia), sub_eq_zero]
      have e : (⟨t + (n - t), by lia⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; lia
      have e' : (⟨t - t, by lia⟩ : Fin (n + 1)) = Fin.last n + 1 := by rw [Fin.last_add_one]; ext; simp
      rw [e, e', opY_single, down, ite_eq_left rfl]
    · have h2 := LinearMap.congr_fun (opX_mul_opY (n := n) t u v) one
      rw [map_sub, hX, ← mul_one (X 1), hY, ← mul_one (C _), hC, h1, sub_eq_zero]
      exact h2
  let ψ : ChartAlg n t u v →ₗ[A] (Fin (n + 1) → A) :=
    Submodule.liftQ ((chartIdeal n t u v).restrictScalars A) φ hker
  have hψ : ∀ f, ψ (Ideal.Quotient.mk _ f) = φ f := fun _ => rfl
  have hcomp : ψ.comp (hookMap n t u v) = LinearMap.id := by
    refine (Pi.basisFun A (Fin (n + 1))).ext fun j => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, hookMap_single, hookMon, hψ, LinearMap.id_apply]
    split_ifs with h
    · rw [hYp, opY_pow_single n t u v htn _ (by lia)]
      congr 1; ext; simp; lia
    · rw [hXp, opX_pow_single n t u v htn _ (by lia)]
      congr 1; ext; simp; lia
  exact Function.LeftInverse.injective fun m => LinearMap.congr_fun hcomp m

/-- The chart algebra as a hook module. -/
def hookEquiv (ht : 0 < t) (htn : t < n) : (Fin (n + 1) → A) ≃ₗ[A] ChartAlg n t u v :=
  LinearEquiv.ofBijective _ (hookMap_bijective n t u v ht htn)

theorem hookEquiv_opX (ht : 0 < t) (htn : t < n) (m) :
    hookEquiv n t u v ht htn (opX t u v m) =
      Ideal.Quotient.mk _ (X 0) * hookEquiv n t u v ht htn m := hookMap_opX n t u v ht htn m
theorem hookEquiv_opY (ht : 0 < t) (htn : t < n) (m) :
    hookEquiv n t u v ht htn (opY t u v m) =
      Ideal.Quotient.mk _ (X 1) * hookEquiv n t u v ht htn m := hookMap_opY n t u v ht htn m
end presentation
end
end McKay
