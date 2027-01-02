import McKayModuli.Fitting

/-!
# Fibres over a field: lengths for `n` branches

Over a field the coupled algebra has dimension `∑_F ∏_{i∈F} C(cᵢ-1,pᵢ-1) ∏_{i∉F} C(cᵢ-1,pᵢ)`, the sum
over sets `F` of branches whose leading columns are pairwise proportional.
-/

open Finset

namespace McKay
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k] (p w : ι → ℕ)
  (a : J → ι → k)

/-- The columns in `F` are pairwise proportional. -/
def Prop' (F : Finset ι) : Prop := ∀ i ∈ F, ∀ l ∈ F, ∀ j m, a j i * a m l = a j l * a m i

omit [Fintype ι] [DecidableEq ι] in
lemma minorIdeal_eq_bot_iff (F : Finset ι) : minorIdeal a F = ⊥ ↔ Prop' a F := by
  rw [minorIdeal, Ideal.span_eq_bot]
  constructor
  · intro h i hi l hl j m
    exact sub_eq_zero.mp (h _ ⟨j, m, i, hi, l, hl, rfl⟩)
  · rintro h x ⟨j, m, i, hi, l, hl, rfl⟩
    exact sub_eq_zero.mpr (h i hi l hl j m)

open Classical in
lemma finrank_quot (I : Ideal k) : Module.finrank k (k ⧸ I) = if I = ⊥ then 1 else 0 := by
  rcases Ideal.eq_bot_or_top I with h | h
  · subst h
    rw [ite_eq_left rfl, (Submodule.quotEquivOfEqBot (⊥ : Ideal k) rfl).finrank_eq,
      Module.finrank_self]
  · subst h
    rw [ite_eq_right top_ne_bot]
    exact Module.finrank_zero_of_subsingleton

open Classical in
theorem finrank_coupled_eq_card (hp : ∀ i, 0 < p i) :
    Module.finrank k (CoupledAlg a p w) =
      (univ.filter fun l : Boxes p w => Prop' a (fullSet l)).card := by
  rw [(coupledEquiv a hp).finrank_eq, Module.finrank_pi_fintype, Finset.card_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [finrank_quot]
  exact if_congr (minorIdeal_eq_bot_iff a _) rfl rfl

lemma card_fullSet_eq (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) (F : Finset ι) :
    (univ.filter fun l : Boxes p w => fullSet l = F).card =
      ∏ i, if i ∈ F then (p i + w i - 1).choose (p i - 1) else (p i + w i - 1).choose (p i) := by
  have : (univ.filter fun l : Boxes p w => fullSet l = F) =
      Fintype.piFinset fun i => univ.filter fun l : Box (p i) (w i) => (l.Full ↔ i ∈ F) := by
    ext l
    simp [fullSet, Finset.ext_iff]
  rw [this, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ F
  · simp only [h, iff_true, if_true, ← card_full (hp i), Fintype.card_subtype]
  · simp only [h, iff_false, if_false, ← card_not_full (hp i) (hw i), Fintype.card_subtype]

open Classical in
/-- **Fibre length for `n` branches.** -/
theorem finrank_coupled (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    Module.finrank k (CoupledAlg a p w) =
      ∑ F ∈ (univ : Finset (Finset ι)).filter (Prop' a),
        ∏ i, if i ∈ F then (p i + w i - 1).choose (p i - 1) else (p i + w i - 1).choose (p i) := by
  rw [finrank_coupled_eq_card p w a hp,
    Finset.card_eq_sum_card_fiberwise (f := fun l => fullSet l)
      (t := (univ : Finset (Finset ι)).filter (Prop' a)) (by intro l hl; simpa using hl)]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [← card_fullSet_eq p w hp hw F]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and] at hF ⊢
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨hF, rfl⟩

open Classical in
/-- **Two branches**: length `N - εK`, where `ε = 0` if the two columns are proportional and `1`
otherwise. -/
theorem finrank_two (p w : Fin 2 → ℕ) (a : J → Fin 2 → k) (hp : ∀ i, 0 < p i) :
    Module.finrank k (CoupledAlg a p w) +
      (if (∀ j m, a j 0 * a m 1 = a j 1 * a m 0) then 0 else 1) *
        ((p 0 + w 0 - 1).choose (p 0 - 1) * (p 1 + w 1 - 1).choose (p 1 - 1)) =
      (p 0 + w 0).choose (p 0) * (p 1 + w 1).choose (p 1) := by
  have hN : (p 0 + w 0).choose (p 0) * (p 1 + w 1).choose (p 1) = Fintype.card (Boxes p w) := by
    rw [Fintype.card_pi, Fin.prod_univ_two, card_box, card_box]
  have hne : ∀ F : Finset (Fin 2), F ≠ univ → Prop' a F := fun F hF =>
    (minorIdeal_eq_bot_iff a F).mp (minorIdeal_two_of_ne a hF)
  have hu : Prop' a univ ↔ ∀ j m, a j 0 * a m 1 = a j 1 * a m 0 := by
    constructor
    · exact fun h j m => h 0 (mem_univ _) 1 (mem_univ _) j m
    · intro h i _ l _ j m
      fin_cases i <;> fin_cases l
      · rfl
      · exact h j m
      · exact (h j m).symm
      · rfl
  rw [hN, finrank_coupled_eq_card p w a hp, ← Finset.card_univ]
  split_ifs with h
  · rw [zero_mul, add_zero]
    congr 1
    refine Finset.filter_true_of_mem fun l _ => ?_
    by_cases hl : fullSet l = univ
    · rw [hl]; exact hu.mpr h
    · exact hne _ hl
  · rw [one_mul, ← Fin.prod_univ_two (fun i => (p i + w i - 1).choose (p i - 1)),
      ← card_fullSet_univ p w hp,
      ← Finset.card_filter_add_card_filter_not (s := univ) (fun l : Boxes p w => Prop' a (fullSet l))]
    congr 2
    ext l
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hl; rw [hl, hu]; exact h
    · intro hl; by_contra hc; exact hl (hne _ hc)

end McKay
