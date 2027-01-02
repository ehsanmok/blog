import McKayModuli.FieldCase
import McKayModuli.Fibre

/-!
# Socles

The socle of `R_{p,p+w}` is spanned by the class of the full rectangle.  Over a field, the socle of the
coupled algebra has one generator for each class of pairwise proportional leading columns, so the
algebra is Gorenstein iff all leading columns are proportional.
-/

open Finset

namespace McKay
noncomputable section

section single
variable {B : Type*} [CommRing B]

/-- `a_p · (Jacobi–Trudi class of μ) = ± (class of μ + 1^p)`, read off by the dual functional. -/
lemma dualFun_ap_mul {p : ℕ} (hp : 0 < p) {m l : Fin p → ℕ} (hm : Antitone m) (hl : Antitone l) :
    dualFun B (fun i => m i + 1) (univA B p * jt (univA B) l) = (-1) ^ p * if l = m then 1 else 0 := by
  have h1 : rootA B p p = (-1) ^ p * ∏ i : Fin p, MvPolynomial.X i := by
    rw [rootA, ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp [Finset.prod_neg]
  have h2 : toRoots B p (univA B p * jt (univA B) l) * vdm B p =
      (-1) ^ p * (toRoots B p (jt (univA B) fun i => l i + 1) * vdm B p) := by
    rw [map_mul, mul_assoc, toRoots_jt_mul_vdm, toRoots_jt_mul_vdm, toRoots_univA, h1, mul_assoc]
    congr 1
    have := Matrix.det_mul_row (fun j : Fin p => (MvPolynomial.X j : MvPolynomial (Fin p) B))
      (Matrix.of fun i j : Fin p => (MvPolynomial.X j : MvPolynomial (Fin p) B) ^ (l i + (p - 1 - (i : ℕ))))
    rw [← this]
    congr 1
    ext i j : 2
    simp only [Matrix.of_apply]
    ring
  rw [dualFun_apply, h2]
  have h3 := dualFun_jt (B := B) (l := fun i => l i + 1) (m := fun i => m i + 1)
    (fun i j h => Nat.succ_le_succ (hl h)) (fun i j h => Nat.succ_le_succ (hm h))
  rw [dualFun_apply] at h3
  have h4 : ((-1 : MvPolynomial (Fin p) B)) ^ p = MvPolynomial.C ((-1) ^ p) := by simp
  rw [h4, MvPolynomial.coeff_C_mul, h3]
  congr 1
  by_cases h : l = m
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (funext fun i => by simpa using congrFun h' i)]

/-- `a_p f = 0` forces `f ∈ (h_w)`. -/
lemma ann_ap {p w : ℕ} (hp : 0 < p) (f : MvPolynomial ℕ B) (hf : univA B p * f ∈ boxIdeal B p (w + 1)) :
    f ∈ boxIdeal B p w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (mem_jtSpan_sup p w f)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
  have hz' : univA B p * z ∈ boxIdeal B p (w + 1) := by
    obtain ⟨z₁, h1, z₂, h2, rfl⟩ := Submodule.mem_sup.mp (boxIdeal_le_w hz)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp h2
    rw [mul_add, ← mul_assoc]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_right _ _ (a_mul_h_mem p (w + 1) (by lia)))
  have h1 : univA B p * ∑ l, c l • jt (univA B) l.1 ∈ boxIdeal B p (w + 1) := by
    have := sub_mem hf hz'
    rwa [mul_add, add_sub_cancel_right] at this
  have hc : ∀ m, c m = 0 := by
    intro m
    have h2 := dualFun_boxIdeal (B := B) (⟨fun i => m.1 i + 1, fun i j h => Nat.succ_le_succ (m.2.1 h),
      fun i => Nat.succ_le_succ (m.2.2 i)⟩ : Box p (w + 1)) h1
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m] at h2
    · rw [mul_smul_comm, map_smul, dualFun_ap_mul hp m.2.1 m.2.1, ite_eq_left rfl, mul_one, smul_eq_mul] at h2
      have h3 := congrArg (fun x => x * (-1) ^ p) h2
      simp only [zero_mul, mul_assoc, ← pow_add, ← two_mul] at h3
      simpa using h3
    · intro l _ hl
      rw [mul_smul_comm, map_smul, dualFun_ap_mul hp m.2.1 l.2.1,
        ite_eq_right fun h => hl (Subtype.ext h), mul_zero, smul_zero]
    · simp
  rw [Finset.sum_eq_zero fun l _ => by rw [hc l, zero_smul], zero_add]
  exact hz

/-- `h_w f = 0` forces `f ∈ (a_{p+1})`. -/
lemma ann_h {p w : ℕ} (f : MvPolynomial ℕ B) (hf : hseq (univA B) w * f ∈ boxIdeal B (p + 1) w) :
    f ∈ boxIdeal B p w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (mem_jtSpan_sup p w f)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
  have hz' : hseq (univA B) w * z ∈ boxIdeal B (p + 1) w := by
    obtain ⟨z₁, h1, z₂, h2, rfl⟩ := Submodule.mem_sup.mp (boxIdeal_le_p hz)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp h2
    rw [mul_add, ← mul_assoc, mul_comm (hseq _ _) (univA B (p + 1))]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_right _ _ (a_mul_h_mem (p + 1) w (by lia)))
  have h1 : hseq (univA B) w * ∑ l, c l • jt (univA B) l.1 ∈ boxIdeal B (p + 1) w := by
    have := sub_mem hf hz'
    rwa [mul_add, add_sub_cancel_right] at this
  have hc : ∀ m, c m = 0 := by
    intro m
    have hfull : ∀ l : Box p w, jt (univA B) ((fullEquiv p w).symm l).1.1 - hseq (univA B) w * jt (univA B) l.1 ∈
        boxIdeal B (p + 1) w := fun l =>
      jt_cons_mod (univA B) w l.1 (boxIdeal B (p + 1) w) fun n hn => h_mem_boxIdeal hn
    have h2 := dualFun_boxIdeal (B := B) ((fullEquiv p w).symm m).1 h1
    have h3 : ∀ l : Box p w, dualFun B ((fullEquiv p w).symm m).1.1 (hseq (univA B) w * jt (univA B) l.1) =
        if l = m then 1 else 0 := by
      intro l
      have h4 := dualFun_boxIdeal ((fullEquiv p w).symm m).1 (hfull l)
      rw [map_sub, sub_eq_zero, dualFun_jt ((fullEquiv p w).symm l).1.2.1 ((fullEquiv p w).symm m).1.2.1] at h4
      rw [← h4]
      by_cases h : l = m
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right fun h' =>
          h ((fullEquiv p w).symm.injective (Subtype.ext (Subtype.ext h')))]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m] at h2
    · rw [mul_smul_comm, map_smul, h3, ite_eq_left rfl, smul_eq_mul, mul_one] at h2
      exact h2
    · intro l _ hl
      rw [mul_smul_comm, map_smul, h3, ite_eq_right hl, smul_zero]
    · simp
  rw [Finset.sum_eq_zero fun l _ => by rw [hc l, zero_smul], zero_add]
  exact hz

/-- The full rectangle. -/
def Box.rect (p w : ℕ) : Box p w := ⟨fun _ => w, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- **Socle of the factorization algebra**, in the polynomial ring. -/
lemma socle_aux : ∀ p w : ℕ, ∀ f : MvPolynomial ℕ B,
    (∀ k, 0 < k → univA B k * f ∈ boxIdeal B p w) →
    ∃ c : B, f - c • jt (univA B) (Box.rect p w).1 ∈ boxIdeal B p w := by
  intro p
  induction p with
  | zero =>
    intro w f hf
    have h := mem_jtSpan_sup 0 w f
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
    have hs : Subsingleton (Box 0 w) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨c (Box.rect 0 w), ?_⟩
    rw [Finset.sum_eq_single (Box.rect 0 w) (fun b _ hb => absurd (Subsingleton.elim _ _) hb) (by simp),
      add_sub_cancel_left]
    exact hz
  | succ p ih =>
    intro w f hf
    rcases w with _ | w
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (mem_jtSpan_sup (p + 1) 0 f)
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
      have hs : Subsingleton (Box (p + 1) 0) := ⟨fun a b => Subtype.ext (funext fun i => by
        rw [Nat.le_zero.mp (a.2.2 i), Nat.le_zero.mp (b.2.2 i)])⟩
      refine ⟨c (Box.rect (p + 1) 0), ?_⟩
      rw [Finset.sum_eq_single (Box.rect (p + 1) 0) (fun b _ hb => absurd (Subsingleton.elim _ _) hb)
        (by simp), add_sub_cancel_left]
      exact hz
    · obtain ⟨z₁, h1, z₂, h2, rfl⟩ := Submodule.mem_sup.mp (boxIdeal_le_w (ann_ap (Nat.succ_pos p) f
        (hf (p + 1) (Nat.succ_pos p))))
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp h2
      obtain ⟨c, hc⟩ := ih (w + 1) y fun k hk => ann_h _ (by
        have := sub_mem (hf k hk) (Ideal.mul_mem_left _ (univA B k) h1)
        rw [mul_add, add_sub_cancel_left] at this
        rwa [mul_left_comm])
      refine ⟨c, ?_⟩
      have h3 : hseq (univA B) (w + 1) * (y - c • jt (univA B) (Box.rect p (w + 1)).1) ∈
          boxIdeal B (p + 1) (w + 1) := by
        obtain ⟨t₁, g1, t₂, g2, e⟩ := Submodule.mem_sup.mp (boxIdeal_le_p hc)
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp g2
        rw [← e, mul_add, ← mul_assoc, mul_comm (hseq _ _) (univA B (p + 1))]
        exact add_mem (Ideal.mul_mem_left _ _ g1)
          (Ideal.mul_mem_right _ _ (a_mul_h_mem (p + 1) (w + 1) (by lia)))
      have h4 := jt_cons_mod (univA B) (w + 1) (Box.rect p (w + 1)).1 (boxIdeal B (p + 1) (w + 1))
        fun n hn => h_mem_boxIdeal hn
      have h5 : (Fin.cons (w + 1) (Box.rect p (w + 1)).1 : Fin (p + 1) → ℕ) = (Box.rect (p + 1) (w + 1)).1 := by
        funext i
        refine Fin.cases rfl (fun i => rfl) i
      rw [h5] at h4
      have h6 := add_mem h1 (sub_mem h3 (Submodule.smul_of_tower_mem _ c h4))
      convert h6 using 1
      rw [mul_sub, mul_smul_comm, smul_sub]; ring

variable {p w : ℕ}

/-- **Socle of `R_{p,p+w}`**: an element killed by all generators is a multiple of the class of the
full rectangle; in coordinates, its other Schubert coefficients vanish. -/
theorem socle_factorAlg (x : FactorAlg B p w) (hx : ∀ k, gen B p w k * x = 0) (m : Box p w)
    (hm : m ≠ Box.rect p w) : dualQ B p w m x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := socle_aux p w f fun k hk => by
    by_cases hkp : k ≤ p
    · have h := hx ⟨k - 1, by lia⟩
      have e : univA B k = MvPolynomial.X (k - 1 + 1) := by
        rw [Nat.sub_add_cancel hk]; simp [univA, hk.ne']
      rw [gen, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
      rw [e]; exact h
    · exact Ideal.mul_mem_right _ _ (a_mem_boxIdeal (by lia))
  have h := dualFun_boxIdeal m hc
  rw [map_sub, map_smul, dualFun_jt (Box.rect p w).2.1 m.2.1,
    ite_eq_right fun h => hm (Subtype.ext h.symm), smul_zero, sub_zero] at h
  exact h

lemma univA_mul_rect : ∀ p w k : ℕ, 0 < k →
    univA B k * jt (univA B) (Box.rect p w).1 ∈ boxIdeal B p w := by
  intro p
  induction p with
  | zero => exact fun w k hk => Ideal.mul_mem_right _ _ (a_mem_boxIdeal hk)
  | succ p ih =>
    intro w k hk
    have h4 := jt_cons_mod (univA B) w (Box.rect p w).1 (boxIdeal B (p + 1) w)
      fun n hn => h_mem_boxIdeal hn
    have h5 : (Fin.cons w (Box.rect p w).1 : Fin (p + 1) → ℕ) = (Box.rect (p + 1) w).1 := by
      funext i
      refine Fin.cases rfl (fun i => rfl) i
    rw [h5] at h4
    obtain ⟨t₁, g1, t₂, g2, e⟩ := Submodule.mem_sup.mp (boxIdeal_le_p (ih w k hk))
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp g2
    have h6 : hseq (univA B) w * (univA B k * jt (univA B) (Box.rect p w).1) ∈ boxIdeal B (p + 1) w := by
      rw [← e, mul_add, ← mul_assoc, mul_comm (hseq _ _) (univA B (p + 1))]
      exact add_mem (Ideal.mul_mem_left _ _ g1)
        (Ideal.mul_mem_right _ _ (a_mul_h_mem (p + 1) w (by lia)))
    have h7 := add_mem (Ideal.mul_mem_left _ (univA B k) h4) h6
    convert h7 using 1; ring

lemma gen_eq (k : Fin p) : gen B p w k = Ideal.Quotient.mk _ (univA B (k + 1)) := by
  rw [gen]; simp [univA]

/-- The top class is killed by the generators. -/
theorem gen_mul_rect (k : Fin p) : gen B p w k * schub B p w (Box.rect p w) = 0 := by
  rw [gen_eq, schub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact univA_mul_rect p w _ (Nat.succ_pos _)

/-- The rectangle with one column less. -/
def Box.rect' (p w : ℕ) : Box p w := ⟨fun _ => w - 1, fun _ _ _ => le_rfl, fun _ => Nat.sub_le _ _⟩

lemma rect_full (hp : 0 < p) : (Box.rect p w).Full := ⟨hp, rfl⟩
lemma rect'_not_full (hw : 0 < w) : ¬ (Box.rect' p w).Full := by
  rintro ⟨_, h⟩
  change w - 1 = w at h
  lia

lemma dualQ_mk_of_not_full (hp : 0 < p) {m : Box p (w + 1)} (hm : ¬ m.Full) {f : MvPolynomial ℕ B}
    (hf : f ∈ boxIdeal B p w) : dualQ B p (w + 1) m (Ideal.Quotient.mk _ f) = 0 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact dualFun_boxIdeal (notFullEquiv p w ⟨m, hm⟩) hf

/-- On classes without full first row, `aₖ` kills the almost full rectangle. -/
lemma dualQ_gen_rect' (hp : 0 < p) (hw : 0 < w) (k : Fin p) (m : Box p w) (hm : ¬ m.Full) :
    dualQ B p w m (gen B p w k * schub B p w (Box.rect' p w)) = 0 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [gen_eq, schub, ← map_mul]
  exact dualQ_mk_of_not_full hp hm (univA_mul_rect p w _ (Nat.succ_pos _))

/-- Socle modulo `h_w`. -/
lemma socle_mod (hp : 0 < p) (hw : 0 < w) (x : FactorAlg B p w)
    (hx : ∀ k, ∀ m : Box p w, ¬ m.Full → dualQ B p w m (gen B p w k * x) = 0) (m : Box p w)
    (hm : ¬ m.Full) (hm' : m ≠ Box.rect' p w) : dualQ B p w m x = 0 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : boxIdeal B p (w + 1) ≤ boxIdeal B p w := by
    refine Ideal.span_le.mpr ?_
    rintro x ((⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩) | rfl)
    · exact a_mem_boxIdeal hi
    · exact h_mem_boxIdeal (by lia)
    · exact X0_mem_boxIdeal
  obtain ⟨c, hc⟩ := socle_aux p w f fun k hk => by
    by_cases hkp : k ≤ p
    · have h := (mem_span_hTop_iff hp (gen B p (w + 1) ⟨k - 1, by lia⟩ * Ideal.Quotient.mk _ f)).mpr
        fun m hm => by rw [repr_eq_dualQ]; exact hx _ m hm
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [gen_eq, hTop, ← map_mul, ← map_mul, Ideal.Quotient.eq, show k - 1 + 1 = k by lia] at hy
      have h2 := add_mem (h1 hy) (Ideal.mul_mem_right y (boxIdeal B p w)
        (h_mem_boxIdeal (B := B) (p := p) (Nat.lt_succ_self w)))
      rwa [sub_add_cancel] at h2
    · exact Ideal.mul_mem_right _ _ (a_mem_boxIdeal (by lia))
  have h := dualQ_mk_of_not_full hp hm hc
  have e : Ideal.Quotient.mk (boxIdeal B p (w + 1)) (f - c • jt (univA B) (Box.rect p w).1) =
      Ideal.Quotient.mk _ f - c • schub B p (w + 1) (Box.rect' p (w + 1)) := rfl
  rw [e, map_sub, map_smul, dualQ_schub, ite_eq_right fun h => hm' h.symm, smul_zero, sub_zero] at h
  exact h
end single

/-! ### Several branches -/
section coupled
variable {J ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k] {p w : ι → ℕ}

/-- The `i`-th slice of an element of `T` through `l`. -/
def slice (i : ι) (l : Boxes p w) (x : BranchAlg k p w) : FactorAlg k (p i) (w i) :=
  ∑ m, (prodBasis k p w).repr x (Function.update l i m) • schub k (p i) (w i) m

lemma dualQ_slice (i : ι) (l : Boxes p w) (x : BranchAlg k p w) (m : Box (p i) (w i)) :
    dualQ k (p i) (w i) m (slice i l x) = (prodBasis k p w).repr x (Function.update l i m) := by
  rw [slice, map_sum, Finset.sum_eq_single m]
  · rw [map_smul, dualQ_schub, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro m' _ h; rw [map_smul, dualQ_schub, ite_eq_right h, smul_zero]
  · simp

lemma slice_update (i : ι) (l : Boxes p w) (m : Box (p i) (w i)) (x : BranchAlg k p w) :
    slice i (Function.update l i m) x = slice i l x := by
  simp [slice, Function.update_idem]

lemma repr_incl_mul (i : ι) (g : FactorAlg k (p i) (w i)) (x : BranchAlg k p w) (l : Boxes p w) :
    (prodBasis k p w).repr (incl k p w i g * x) l = dualQ k (p i) (w i) (l i) (g * slice i l x) := by
  have hlin : ∀ x, (prodBasis k p w).repr (incl k p w i g * x) l =
      (((prodBasis k p w).coord l).comp (LinearMap.mulLeft k (incl k p w i g))) x := fun _ => rfl
  let sl : BranchAlg k p w →ₗ[k] FactorAlg k (p i) (w i) :=
    ∑ m, ((prodBasis k p w).coord (Function.update l i m)).smulRight (schub k (p i) (w i) m)
  have hsl : ∀ x, sl x = slice i l x := fun x => by
    simp [sl, slice, LinearMap.sum_apply]
  have : ((prodBasis k p w).coord l).comp (LinearMap.mulLeft k (incl k p w i g)) =
      (dualQ k (p i) (w i) (l i)).comp ((LinearMap.mulLeft k g).comp sl) := by
    refine (prodBasis k p w).ext fun m => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, hsl, Module.Basis.coord_apply, prodBasis_apply, incl_eq, pureT_mul,
      prodBasis_repr_pureT, slice]
    have h1 : ∀ n, (prodBasis k p w).repr (pureT fun i => schub k (p i) (w i) (m i)) n =
        if n = m then 1 else 0 := by
      intro n
      rw [← prodBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp_rw [h1]
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), Pi.mul_apply, Pi.mulSingle_eq_same]
    by_cases h : ∀ n, n ≠ i → l n = m n
    · rw [Finset.prod_eq_one, mul_one, Finset.sum_eq_single (m i)]
      · rw [ite_eq_left, one_smul]
        funext n
        by_cases hn : n = i
        · subst hn; simp
        · simp [hn, h n hn]
      · intro n _ hn
        rw [ite_eq_right, zero_smul]
        intro e; exact hn (by rw [← e]; simp)
      · simp
      · intro n hn
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hn), one_mul, dualQ_schub,
          ite_eq_left (h n (ne_of_mem_erase hn)).symm]
    · push Not at h
      obtain ⟨n, hn, hne⟩ := h
      rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hn, mem_univ n⟩), mul_zero, Finset.sum_eq_zero, mul_zero,
        map_zero]
      · intro q _
        rw [ite_eq_right, zero_smul]
        intro e; exact hne (by rw [← e]; simp [hn])
      · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hn, one_mul, dualQ_schub, ite_eq_right (Ne.symm hne)]
  rw [hlin, this, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hsl]

variable (a : J → ι → k)

/-- Membership in the coupling ideal over a field: coefficients of admissible classes vanish. -/
lemma mem_coupling_field (hp : ∀ i, 0 < p i) (x : BranchAlg k p w) :
    x ∈ couplingIdeal p w a ↔ ∀ l, Prop' a (fullSet l) → (prodBasis k p w).repr x l = 0 := by
  rw [mem_couplingIdeal_iff a hp]
  refine forall_congr' fun l => ?_
  rcases Ideal.eq_bot_or_top (minorIdeal a (fullSet l)) with h | h
  · rw [h, Ideal.mem_bot]
    simp [(minorIdeal_eq_bot_iff a _).mp h]
  · have : ¬ Prop' a (fullSet l) := fun h' => by
      rw [(minorIdeal_eq_bot_iff a _).mpr h'] at h
      exact bot_ne_top h
    simp [h, this]

/-- Maximal sets of branches with pairwise proportional leading columns. -/
def MaxProp (F : Finset ι) : Prop := Prop' a F ∧ ∀ i ∉ F, ¬ Prop' a (insert i F)

/-- The socle class of a set of branches: full rectangles on `F`, one column less elsewhere. -/
def topOf (p w : ι → ℕ) (F : Finset ι) : Boxes p w := fun i =>
  if i ∈ F then Box.rect (p i) (w i) else Box.rect' (p i) (w i)

lemma fullSet_topOf (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) (F : Finset ι) :
    fullSet (topOf p w F) = F := by
  ext i
  have e : i ∈ fullSet (topOf p w F) ↔ (topOf p w F i).Full := by simp [fullSet]
  rw [e, topOf]
  split_ifs with h
  · simp [h, rect_full (hp i)]
  · simp [h, rect'_not_full (hw i)]

lemma Prop'.mono {F F' : Finset ι} (h : F ⊆ F') (hF : Prop' a F') : Prop' a F :=
  fun i hi l hl => hF i (h hi) l (h hl)

lemma fullSet_update_subset (l : Boxes p w) (i : ι) (m : Box (p i) (w i)) :
    fullSet (Function.update l i m) ⊆ insert i (fullSet l) := by
  intro n hn
  by_cases h : n = i
  · simp [h]
  · simp only [fullSet, mem_filter, mem_univ, true_and, Function.update_of_ne h] at hn
    simp [fullSet, hn]

/-- **Location of the socle.** -/
lemma socle_support (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) (x : BranchAlg k p w)
    (hx : ∀ i (n : Fin (p i)), incl k p w i (gen k (p i) (w i) n) * x ∈ couplingIdeal p w a)
    (l : Boxes p w) (hl : Prop' a (fullSet l)) (hne : (prodBasis k p w).repr x l ≠ 0) :
    MaxProp a (fullSet l) ∧ l = topOf p w (fullSet l) := by
  have hco : ∀ i n (m : Box (p i) (w i)), Prop' a (fullSet (Function.update l i m)) →
      dualQ k (p i) (w i) m (gen k (p i) (w i) n * slice i l x) = 0 := by
    intro i n m hm
    have h := (mem_coupling_field a hp _).mp (hx i n) _ hm
    rwa [repr_incl_mul, Function.update_self, slice_update] at h
  have hli : ∀ i, dualQ k (p i) (w i) (l i) (slice i l x) ≠ 0 := by
    intro i; rw [dualQ_slice, Function.update_eq_self]; exact hne
  have hrect : ∀ i, Prop' a (insert i (fullSet l)) → l i = Box.rect (p i) (w i) := by
    intro i hi
    by_contra h
    refine hli i (socle_factorAlg _ (fun n => ?_) _ h)
    refine (schubBasis k (p i) (w i)).ext_elem fun m => ?_
    rw [repr_eq_dualQ, hco i n m (Prop'.mono a (fullSet_update_subset l i m) hi)]
    simp
  have hmem : ∀ i, (l i).Full ↔ i ∈ fullSet l := fun i => by simp [fullSet]
  have hmax : ∀ i ∉ fullSet l, ¬ Prop' a (insert i (fullSet l)) := by
    intro i hi h
    exact hi ((hmem i).mp (by rw [hrect i h]; exact rect_full (hp i)))
  refine ⟨⟨hl, hmax⟩, funext fun i => ?_⟩
  by_cases hi : i ∈ fullSet l
  · rw [topOf, ite_eq_left hi]
    exact hrect i (by rwa [Finset.insert_eq_self.mpr hi])
  · rw [topOf, ite_eq_right hi]
    by_contra h
    refine hli i (socle_mod (hp i) (hw i) _ (fun n m hm => hco i n m ?_) _ (fun h' => hi ((hmem i).mp h')) h)
    refine Prop'.mono a (fun n hn => ?_) hl
    by_cases hni : n = i
    · subst hni; simp [fullSet, hm] at hn
    · simpa [fullSet, hni] using hn

/-- The classes `topOf F` are in the socle. -/
lemma topOf_socle (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) {F : Finset ι} (hF : MaxProp a F) (i : ι)
    (n : Fin (p i)) :
    incl k p w i (gen k (p i) (w i) n) * prodBasis k p w (topOf p w F) ∈ couplingIdeal p w a := by
  rw [mem_coupling_field a hp]
  intro l hl
  rw [prodBasis_apply, incl_eq, pureT_mul, prodBasis_repr_pureT]
  by_contra hne
  have h1 : ∀ m, m ≠ i → l m = topOf p w F m := by
    intro m hm
    by_contra h
    refine hne (Finset.prod_eq_zero (mem_univ m) ?_)
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hm, one_mul, dualQ_schub, ite_eq_right (Ne.symm h)]
  have h2 : dualQ k (p i) (w i) (l i) (gen k (p i) (w i) n * schub k (p i) (w i) (topOf p w F i)) ≠ 0 := by
    intro h
    refine hne (Finset.prod_eq_zero (mem_univ i) ?_)
    rw [Pi.mul_apply, Pi.mulSingle_eq_same, h]
  by_cases hi : i ∈ F
  · rw [topOf, ite_eq_left hi, gen_mul_rect, map_zero] at h2
    exact h2 rfl
  · rw [topOf, ite_eq_right hi] at h2
    have hfull : (l i).Full := by
      by_contra h; exact h2 (dualQ_gen_rect' (hp i) (hw i) n _ h)
    refine hF.2 i hi (Prop'.mono a (fun m hm => ?_) hl)
    by_cases hmi : m = i
    · subst hmi; simp [fullSet, hfull]
    · have hmF : m ∈ F := by simpa [hmi] using hm
      have := h1 m hmi
      simp only [fullSet, mem_filter, mem_univ, true_and]
      rw [this, topOf, ite_eq_left hmF]
      exact rect_full (hp m)

/-- The socle of the coupled algebra: elements killed by all mark coefficients. -/
def coupledSocle (p w : ι → ℕ) (a : J → ι → k) : Submodule k (CoupledAlg a p w) where
  carrier := {x | ∀ i n, cgen a i n * x = 0}
  add_mem' hx hy i n := by rw [mul_add, hx i n, hy i n, add_zero]
  zero_mem' i n := mul_zero _
  smul_mem' c x hx i n := by rw [mul_smul_comm, hx i n, smul_zero]

open Classical in
/-- **Dimension of the socle**: the number of maximal sets of branches with proportional leading
columns. -/
theorem finrank_socle (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    Module.finrank k (coupledSocle p w a) = Fintype.card {F : Finset ι // MaxProp a F} := by
  let π : BranchAlg k p w →ₗ[k] CoupledAlg a p w := (Ideal.Quotient.mkₐ k (couplingIdeal p w a)).toLinearMap
  let v : {F : Finset ι // MaxProp a F} → CoupledAlg a p w := fun F => π (prodBasis k p w (topOf p w F.1))
  have hπ : ∀ x, π x = 0 ↔ x ∈ couplingIdeal p w a := fun x => Ideal.Quotient.eq_zero_iff_mem
  have hrep : ∀ (c : {F : Finset ι // MaxProp a F} → k) (l : Boxes p w),
      (prodBasis k p w).repr (∑ F, c F • prodBasis k p w (topOf p w F.1)) l =
        ∑ F, if topOf p w F.1 = l then c F else 0 := by
    intro c l
    rw [← Module.Basis.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    simp [eq_comm]
  have htop : ∀ F F' : Finset ι, topOf p w F = topOf p w F' → F = F' := by
    intro F F' h
    rw [← fullSet_topOf hp hw F, h, fullSet_topOf hp hw F']
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc F
    have h1 : π (∑ F, c F • prodBasis k p w (topOf p w F.1)) = 0 := by
      rw [map_sum, ← hc]; exact Finset.sum_congr rfl fun F _ => map_smul π _ _
    have h2 := (mem_coupling_field a hp _).mp ((hπ _).mp h1) (topOf p w F.1)
      (by rw [fullSet_topOf hp hw]; exact F.2.1)
    rw [hrep, Finset.sum_eq_single F] at h2
    · simpa using h2
    · intro F' _ hF'
      exact ite_eq_right fun h => hF' (Subtype.ext (htop _ _ h))
    · simp
  have hspan : Submodule.span k (Set.range v) = coupledSocle p w a := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨F, rfl⟩ i n
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (topOf_socle a hp hw F.2 i n)
    · intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hy : ∀ i (n : Fin (p i)), incl k p w i (gen k (p i) (w i) n) * y ∈ couplingIdeal p w a :=
        fun i n => Ideal.Quotient.eq_zero_iff_mem.mp (hx i n)
      let c : {F : Finset ι // MaxProp a F} → k := fun F => (prodBasis k p w).repr y (topOf p w F.1)
      have h1 : y - ∑ F, c F • prodBasis k p w (topOf p w F.1) ∈ couplingIdeal p w a := by
        rw [mem_coupling_field a hp]
        intro l hl
        rw [map_sub, sub_apply, hrep]
        by_cases h0 : (prodBasis k p w).repr y l = 0
        · rw [h0, Finset.sum_eq_zero, sub_zero]
          intro F _
          split_ifs with h
          · rw [← h0, ← h]
          · rfl
        · obtain ⟨h1, h2⟩ := socle_support a hp hw y hy l hl h0
          rw [Finset.sum_eq_single ⟨fullSet l, h1⟩]
          · rw [ite_eq_left h2.symm]
            change _ - (prodBasis k p w).repr y (topOf p w (fullSet l)) = 0
            rw [← h2, sub_self]
          · intro F _ hF
            refine ite_eq_right fun h => hF (Subtype.ext ?_)
            exact (fullSet_topOf hp hw F.1).symm.trans (congrArg fullSet h)
          · simp
      have h2 : Ideal.Quotient.mk (couplingIdeal p w a) y = ∑ F, c F • v F := by
        have h3 := (hπ _).mpr h1
        rw [map_sub, map_sum, sub_eq_zero] at h3
        refine h3.trans (Finset.sum_congr rfl fun F _ => map_smul π _ _)
      rw [h2]
      exact Submodule.sum_mem _ fun F _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)
  rw [← hspan, finrank_span_eq_card hli]

/-- **Gorenstein criterion**: the socle is one-dimensional iff all leading columns are pairwise
proportional. -/
theorem finrank_socle_eq_one_iff (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    Module.finrank k (coupledSocle p w a) = 1 ↔ Prop' a univ := by
  classical
  rw [finrank_socle a hp hw, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨F, hF⟩
    have hext : ∀ G : Finset ι, Prop' a G → ∃ H, G ⊆ H ∧ MaxProp a H := by
      intro G hG
      obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image
        ((univ : Finset (Finset ι)).filter fun H => G ⊆ H ∧ Prop' a H) Finset.card
        ⟨G, by simp [hG]⟩
      simp only [mem_filter, mem_univ, true_and] at hH hmax
      refine ⟨H, hH.1, hH.2, fun i hi h => ?_⟩
      have := hmax (insert i H) ⟨hH.1.trans (Finset.subset_insert _ _), h⟩
      rw [Finset.card_insert_of_notMem hi] at this
      lia
    have : F.1 = univ := by
      refine Finset.eq_univ_of_forall fun i => ?_
      obtain ⟨H, hi, hH⟩ := hext {i} (by
        intro n hn m hm
        rw [Finset.mem_singleton.mp hn, Finset.mem_singleton.mp hm]; exact fun _ _ => rfl)
      have := congrArg Subtype.val (hF ⟨H, hH⟩)
      rw [← this]; exact hi (Finset.mem_singleton_self i)
    rw [← this]; exact F.2.1
  · intro h
    refine ⟨⟨univ, h, fun i hi => absurd (mem_univ i) hi⟩, fun F => Subtype.ext ?_⟩
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra hc; push Not at hc; exact hne (Finset.eq_univ_of_forall hc)
    exact F.2.2 i hi (Prop'.mono a (Finset.subset_univ _) h)
end coupled
end
end McKay
