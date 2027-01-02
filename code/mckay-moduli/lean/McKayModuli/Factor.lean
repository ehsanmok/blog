import McKayModuli.Schur

/-!
# The factorization algebra `R_{p,p+w}` and its Schubert basis

`FactorAlg B p w` is `B[a₁,…,a_p] / (h_n : n > w)`; it represents monic degree-`p` factors of
`X^(p+w)`.  We prove that Jacobi–Trudi classes of partitions in a `p × w` box form a `B`-basis,
over an arbitrary commutative ring `B`.
-/

open Finset

namespace McKay

/-- Partitions in a `p × w` box. -/
def Box (p w : ℕ) : Type := {l : Fin p → ℕ // Antitone l ∧ ∀ i, l i ≤ w}

instance (p w : ℕ) : CoeFun (Box p w) (fun _ => Fin p → ℕ) := ⟨Subtype.val⟩

section universal
variable (B : Type*) [CommRing B]

/-- The universal coefficient sequence `1, a₁, a₂, …` in `B[a₁,a₂,…]`. -/
noncomputable def univA (n : ℕ) : MvPolynomial ℕ B := if n = 0 then 1 else MvPolynomial.X n

@[simp] lemma univA_zero : univA B 0 = 1 := by simp [univA]

/-- The ideal `(a_i : i > p) + (h_n : n > w)`. -/
noncomputable def boxIdeal (p w : ℕ) : Ideal (MvPolynomial ℕ B) :=
  Ideal.span ({x | ∃ i, p < i ∧ x = univA B i} ∪ {x | ∃ n, w < n ∧ x = hseq (univA B) n}
    ∪ {MvPolynomial.X 0})

variable {B}

lemma a_mem_boxIdeal {p w i : ℕ} (h : p < i) : univA B i ∈ boxIdeal B p w :=
  Ideal.subset_span (Or.inl (Or.inl ⟨i, h, rfl⟩))

lemma h_mem_boxIdeal {p w n : ℕ} (h : w < n) : hseq (univA B) n ∈ boxIdeal B p w :=
  Ideal.subset_span (Or.inl (Or.inr ⟨n, h, rfl⟩))

lemma X0_mem_boxIdeal {p w : ℕ} : MvPolynomial.X 0 ∈ boxIdeal B p w :=
  Ideal.subset_span (Or.inr rfl)

lemma boxIdeal_le_w {p w : ℕ} :
    boxIdeal B p w ≤ boxIdeal B p (w + 1) ⊔ Ideal.span {hseq (univA B) (w + 1)} := by
  refine Ideal.span_le.mpr ?_
  rintro x ((⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩) | rfl)
  · exact Ideal.mem_sup_left (a_mem_boxIdeal hi)
  · rcases (show w + 1 ≤ n from hn).eq_or_lt with rfl | h
    · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_left (h_mem_boxIdeal h)
  · exact Ideal.mem_sup_left X0_mem_boxIdeal

lemma boxIdeal_le_p {p w : ℕ} :
    boxIdeal B p w ≤ boxIdeal B (p + 1) w ⊔ Ideal.span {univA B (p + 1)} := by
  refine Ideal.span_le.mpr ?_
  rintro x ((⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩) | rfl)
  · rcases (show p + 1 ≤ i from hi).eq_or_lt with rfl | h
    · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_left (a_mem_boxIdeal h)
  · exact Ideal.mem_sup_left (h_mem_boxIdeal hn)
  · exact Ideal.mem_sup_left X0_mem_boxIdeal

/-- `a_p h_w = 0`: the constant coefficient of `P·Q = X^(p+w)`. -/
lemma a_mul_h_mem (p w : ℕ) (hpw : 0 < p + w) :
    univA B p * hseq (univA B) w ∈ boxIdeal B p w := by
  have h := hseq_conv (univA_zero B) (p + w)
  rw [ite_eq_right (by lia), ← Finset.add_sum_erase _ _ (show (p, w) ∈ antidiagonal (p + w) by simp)] at h
  have h2 : ∑ x ∈ (antidiagonal (p + w)).erase (p, w), univA B x.1 * hseq (univA B) x.2
      ∈ boxIdeal B p w := by
    refine Ideal.sum_mem _ fun x hx => ?_
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 p with h | h | h
    · exact Ideal.mul_mem_left _ _ (h_mem_boxIdeal (by lia))
    · exact absurd (Prod.ext h (by simp; lia)) hne
    · exact Ideal.mul_mem_right _ _ (a_mem_boxIdeal h)
  have : univA B p * hseq (univA B) w = -∑ x ∈ (antidiagonal (p + w)).erase (p, w),
      univA B x.1 * hseq (univA B) x.2 := by linear_combination h
  rw [this]; exact neg_mem h2

/-- Span of the Jacobi–Trudi classes of partitions in the box. -/
noncomputable def jtSpan (B : Type*) [CommRing B] (p w : ℕ) : Submodule B (MvPolynomial ℕ B) :=
  Submodule.span B (Set.range fun l : Box p w => jt (univA B) l.1)

/-- Every multiple of `h_{w}` is a combination of full-first-row classes modulo the box ideal. -/
lemma h_mul_mem_of {p w : ℕ}
    (ih : ∀ f, f ∈ jtSpan B p w ⊔ (boxIdeal B p w).restrictScalars B) (f : MvPolynomial ℕ B) :
    hseq (univA B) w * f ∈
      Submodule.span B (Set.range fun l : {l : Box (p + 1) w // l.1 0 = w} => jt (univA B) l.1.1)
        ⊔ (boxIdeal B (p + 1) w).restrictScalars B := by
  obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp (ih f)
  rw [mul_add]
  refine add_mem ?_ ?_
  · clear hk
    induction hg using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have hbox : Antitone (Fin.cons w l.1 : Fin (p + 1) → ℕ) ∧
          ∀ i, (Fin.cons w l.1 : Fin (p + 1) → ℕ) i ≤ w := by
        have hle : ∀ i, (Fin.cons w l.1 : Fin (p + 1) → ℕ) i ≤ w := by
          intro i; refine Fin.cases ?_ (fun i => ?_) i
          · simp
          · simpa using l.2.2 i
        refine ⟨fun i j hij => ?_, hle⟩
        revert hij
        refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i
        · simpa using hle j
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr
            (show j ≠ 0 by rintro rfl; exact absurd hij (by simp))
          simpa using l.2.1 (Fin.succ_le_succ_iff.mp hij)
      have := jt_cons_mod (univA B) w l.1 (boxIdeal B (p + 1) w) (fun n hn => h_mem_boxIdeal hn)
      have e : hseq (univA B) w * jt (univA B) l.1 = jt (univA B) (Fin.cons w l.1 : Fin (p+1) → ℕ)
        - (jt (univA B) (Fin.cons w l.1 : Fin (p+1) → ℕ) - hseq (univA B) w * jt (univA B) l.1) := by
        ring
      change hseq (univA B) w * jt (univA B) l.1 ∈ _
      rw [e]
      refine sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨⟨_, hbox⟩, ?_⟩, rfl⟩))
        (Submodule.mem_sup_right this)
      simp
  · refine Submodule.mem_sup_right ?_
    change _ ∈ boxIdeal B (p + 1) w
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (boxIdeal_le_p hk)
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    rw [mul_add]
    refine add_mem (Ideal.mul_mem_left _ _ hu) ?_
    have := Ideal.mul_mem_left (boxIdeal B (p + 1) w) v (a_mul_h_mem (B := B) (p + 1) w (by lia))
    convert this using 1; ring

lemma mem_jtSpan_sup (p w : ℕ) (f : MvPolynomial ℕ B) :
    f ∈ jtSpan B p w ⊔ (boxIdeal B p w).restrictScalars B := by
  have base : ∀ p w : ℕ, p = 0 ∨ w = 0 → ∀ f : MvPolynomial ℕ B,
      f ∈ jtSpan B p w ⊔ (boxIdeal B p w).restrictScalars B := by
    intro p w hpw f
    have hX : ∀ n, (MvPolynomial.X n : MvPolynomial ℕ B) ∈ boxIdeal B p w := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact X0_mem_boxIdeal
      rcases hpw with rfl | rfl
      · simpa [univA, hn.ne'] using a_mem_boxIdeal (B := B) (p := 0) (w := w) hn
      · have : ∀ n, 0 < n → univA B n ∈ boxIdeal B p 0 := by
          intro n hn
          have h := hseq_conv (univA_zero B) n
          rw [ite_eq_right hn.ne', ← Finset.add_sum_erase _ _ (show (n, 0) ∈ antidiagonal n by simp)] at h
          have h2 : ∑ x ∈ (antidiagonal n).erase (n, 0), univA B x.1 * hseq (univA B) x.2
              ∈ boxIdeal B p 0 := by
            refine Ideal.sum_mem _ fun x hx => ?_
            obtain ⟨hne, hx⟩ := mem_erase.mp hx
            rw [HasAntidiagonal.mem_antidiagonal] at hx
            refine Ideal.mul_mem_left _ _ (h_mem_boxIdeal ?_)
            by_contra h0
            exact hne (Prod.ext (by simp; lia) (by simp; lia))
          rw [hseq_zero (univA_zero B)] at h
          have : univA B n = -∑ x ∈ (antidiagonal n).erase (n, 0),
            univA B x.1 * hseq (univA B) x.2 := by linear_combination h
          rw [this]; exact neg_mem h2
        simpa [univA, hn.ne'] using this n hn
    have h1 : (1 : MvPolynomial ℕ B) ∈ jtSpan B p w := by
      rw [← jt_zero (univA_zero B) p]
      exact Submodule.subset_span ⟨⟨fun _ => 0, antitone_const, fun _ => Nat.zero_le _⟩, rfl⟩
    induction f using MvPolynomial.induction_on with
    | C b =>
      refine Submodule.mem_sup_left ?_
      have := Submodule.smul_mem _ b h1
      rwa [MvPolynomial.smul_eq_C_mul, mul_one] at this
    | add f g hf hg => exact add_mem hf hg
    | mul_X f n _ => exact Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (hX n))
  induction p generalizing w f with
  | zero => exact base 0 w (Or.inl rfl) f
  | succ p ihp =>
    induction w generalizing f with
    | zero => exact base _ 0 (Or.inr rfl) f
    | succ w ihw =>
      obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp (ihw f)
      refine add_mem (Submodule.mem_sup_left ?_) ?_
      · refine Submodule.span_mono ?_ hg
        rintro _ ⟨l, rfl⟩
        exact ⟨⟨l.1, l.2.1, fun i => (l.2.2 i).trans (Nat.le_succ w)⟩, rfl⟩
      · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (boxIdeal_le_w hk)
        obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hv
        refine add_mem (Submodule.mem_sup_right hu) ?_
        rw [mul_comm]
        have hle : Submodule.span B (Set.range fun l : {l : Box (p + 1) (w + 1) // l.1 0 = w + 1} =>
            jt (univA B) l.1.1) ≤ jtSpan B (p + 1) (w + 1) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨l, rfl⟩
          exact ⟨l.1, rfl⟩
        exact sup_le_sup_right hle _ (h_mul_mem_of (ihp (w + 1)) v)

/-! ### Independence, by reading coefficients of `f · Δ` -/

/-- Signed elementary symmetric functions: coefficients of `∏ (T - x_i)`. -/
noncomputable def rootA (B : Type*) [CommRing B] (p n : ℕ) : MvPolynomial (Fin p) B :=
  if n ≤ p then (∏ i : Fin p, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
    MvPolynomial (Fin p) B))).coeff (p - n) else 0

lemma rootPoly_monic (p : ℕ) : (∏ i : Fin p, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
    MvPolynomial (Fin p) B))).Monic := Polynomial.monic_prod_of_monic _ _
      fun i _ => Polynomial.monic_X_sub_C _

lemma rootPoly_natDegree_le [Nontrivial B] (p : ℕ) : (∏ i : Fin p, (Polynomial.X -
    Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin p) B))).natDegree = p := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
  simp

lemma rootA_zero (p : ℕ) : rootA B p 0 = 1 := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact Subsingleton.elim _ _
  have h := (rootPoly_monic (B := B) p).coeff_natDegree
  rw [rootPoly_natDegree_le] at h
  simpa [rootA] using h

lemma rootA_of_lt {p n : ℕ} (h : p < n) : rootA B p n = 0 := by
  simp [rootA, not_le.mpr h]

lemma rootA_root (p : ℕ) (i : Fin p) :
    ∑ k ∈ range (p + 1), rootA B p k * (MvPolynomial.X i) ^ (p - k) = 0 := by
  have h : (∏ i : Fin p, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin p) B))).eval (MvPolynomial.X i) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp)
  rcases subsingleton_or_nontrivial B with _ | _
  · exact Subsingleton.elim _ _
  rw [Polynomial.eval_eq_sum_range, rootPoly_natDegree_le, ← Finset.sum_range_reflect] at h
  rw [← h]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have : p + 1 - 1 - k = p - k := by lia
  rw [this, rootA, ite_eq_left (by lia)]

/-- Specialize the universal coefficients to those with roots `x₁,…,x_p`. -/
noncomputable def toRoots (B : Type*) [CommRing B] (p : ℕ) :
    MvPolynomial ℕ B →ₐ[B] MvPolynomial (Fin p) B :=
  MvPolynomial.aeval fun n => if n = 0 then 0 else rootA B p n

lemma toRoots_univA (p n : ℕ) : toRoots B p (univA B n) = rootA B p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rootA_zero]
  · simp [univA, toRoots, hn.ne']

lemma toRoots_jt (p : ℕ) {q : ℕ} (l : Fin q → ℕ) :
    toRoots B p (jt (univA B) l) = jt (rootA B p) l := by
  have := map_jt (toRoots B p : MvPolynomial ℕ B →+* MvPolynomial (Fin p) B) (univA_zero B) l
  simpa [toRoots_univA] using this

/-- The Vandermonde determinant `det (x_j^(p-1-i))`. -/
noncomputable def vdm (B : Type*) [CommRing B] (p : ℕ) : MvPolynomial (Fin p) B :=
  Matrix.det (Matrix.of fun i j : Fin p => (MvPolynomial.X j) ^ (p - 1 - (i : ℕ)))

/-- **Schur = bialternant** for the universal roots. -/
lemma toRoots_jt_mul_vdm (p : ℕ) (l : Fin p → ℕ) :
    toRoots B p (jt (univA B) l) * vdm B p =
      Matrix.det (Matrix.of fun i j : Fin p =>
        (MvPolynomial.X j : MvPolynomial (Fin p) B) ^ (l i + (p - 1 - (i : ℕ)))) := by
  rw [toRoots_jt]
  exact jt_mul_vandermonde (rootA_zero p) (fun k hk => rootA_of_lt hk) _ (rootA_root p) l

/-- The shifted exponent `μ + δ`. -/
noncomputable def shiftExp {p : ℕ} (m : Fin p → ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m i + (p - 1 - (i : ℕ))

/-- Expansion of an alternant into monomials. -/
lemma alternant_eq {p : ℕ} (l : Fin p → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin p =>
      (MvPolynomial.X j : MvPolynomial (Fin p) B) ^ (l i + (p - 1 - (i : ℕ))))
    = ∑ s : Equiv.Perm (Fin p), ((Equiv.Perm.sign s : ℤ) : MvPolynomial (Fin p) B) *
        MvPolynomial.monomial ((shiftExp l).mapDomain s.symm) (1 : B) := by
  rw [Matrix.det_apply']
  apply sum_congr rfl
  intro s _
  congr 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  apply prod_congr rfl
  intro i _
  have h := Finsupp.mapDomain_apply_of_injective s.symm.injective (shiftExp l) (s i)
  rw [Equiv.symm_apply_apply] at h
  rw [h]
  simp [shiftExp]

/-- The coefficient functional dual to the Jacobi–Trudi class of `m`. -/
noncomputable def dualFun (B : Type*) [CommRing B] {p : ℕ} (m : Fin p → ℕ) :
    MvPolynomial ℕ B →ₗ[B] B :=
  (MvPolynomial.lcoeff B (shiftExp m)).comp
    ((LinearMap.mulRight B (vdm B p)).comp (toRoots B p).toLinearMap)

lemma dualFun_apply {p : ℕ} (m : Fin p → ℕ) (f : MvPolynomial ℕ B) :
    dualFun B m f = (toRoots B p f * vdm B p).coeff (shiftExp m) := rfl

lemma shiftExp_strictAnti {p : ℕ} {m : Fin p → ℕ} (hm : Antitone m) :
    StrictAnti (shiftExp m) := by
  intro i j hij
  have h1 := hm hij.le
  have h2 : (i : ℕ) < j := hij
  have h3 := j.2
  simp only [shiftExp, Finsupp.equivFunOnFinite_symm_apply_apply]
  lia

lemma dualFun_jt {p : ℕ} {l m : Fin p → ℕ} (hl : Antitone l) (hm : Antitone m) :
    dualFun B m (jt (univA B) l) = if l = m then 1 else 0 := by
  classical
  rw [dualFun_apply, toRoots_jt_mul_vdm, alternant_eq, MvPolynomial.coeff_sum]
  have key : ∀ s : Equiv.Perm (Fin p), (shiftExp l).mapDomain s.symm = shiftExp m →
      s = 1 ∧ l = m := by
    intro s hs
    have e : ∀ i, shiftExp l (s i) = shiftExp m i := by
      intro i
      have h := Finsupp.mapDomain_apply_of_injective s.symm.injective (shiftExp l) (s i)
      rw [Equiv.symm_apply_apply, hs] at h
      exact h.symm
    have hmono : StrictMono s := by
      intro i j hij
      have h := shiftExp_strictAnti hm hij
      rw [← e, ← e] at h
      by_contra hc
      exact absurd ((shiftExp_strictAnti hl).antitone (not_lt.mp hc)) (not_le.mpr h)
    have h1 : s = 1 := by
      have := Subsingleton.elim (hmono.orderIsoOfSurjective s s.surjective) (OrderIso.refl _)
      ext i
      have h := congrArg (fun f : Fin p ≃o Fin p => (f i : ℕ)) this
      simpa using h
    refine ⟨h1, funext fun i => ?_⟩
    have := e i
    rw [h1] at this
    simpa [shiftExp] using this
  have hcoeff : ∀ s : Equiv.Perm (Fin p),
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial (Fin p) B) *
        MvPolynomial.monomial ((shiftExp l).mapDomain s.symm) (1 : B)).coeff (shiftExp m) =
      if (shiftExp l).mapDomain s.symm = shiftExp m then ((Equiv.Perm.sign s : ℤ) : B) else 0 := by
    intro s
    rw [show ((Equiv.Perm.sign s : ℤ) : MvPolynomial (Fin p) B) =
      MvPolynomial.C ((Equiv.Perm.sign s : ℤ) : B) by simp, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial]
    simp [eq_comm]
  simp_rw [hcoeff]
  rw [Finset.sum_eq_single 1]
  · have : (shiftExp l).mapDomain (Equiv.symm (1 : Equiv.Perm (Fin p))) = shiftExp l :=
      Finsupp.mapDomain_id
    rw [this]
    by_cases h : l = m
    · simp [h]
    · have : shiftExp l ≠ shiftExp m := fun h' => h (by
        funext i
        have := DFunLike.congr_fun h' i
        simpa [shiftExp] using this)
      simp [h, this]
  · intro s _ hs
    rw [ite_eq_right fun h => hs (key s h).1]
  · simp

/-- Polynomials all of whose monomials have some exponent `≥ c`. -/
noncomputable def highIdeal (B : Type*) [CommRing B] (p c : ℕ) : Ideal (MvPolynomial (Fin p) B) :=
  Ideal.span ((fun s => MvPolynomial.monomial s (1 : B)) '' (Set.range fun i => Finsupp.single i c))

lemma coeff_of_mem_highIdeal {p c : ℕ} {f : MvPolynomial (Fin p) B} (hf : f ∈ highIdeal B p c)
    (m : Fin p →₀ ℕ) (hm : ∀ i, m i < c) : f.coeff m = 0 := by
  by_contra h
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := MvPolynomial.mem_ideal_span_monomial_image.mp hf m
    (MvPolynomial.mem_support_iff.mpr h)
  have := hle i
  simp only [Finsupp.single_eq_same] at this
  exact absurd (hm i) (not_lt.mpr this)

lemma monomial_mem_highIdeal {p c : ℕ} (m : Fin p →₀ ℕ) (i : Fin p) (hm : c ≤ m i) :
    MvPolynomial.monomial m (1 : B) ∈ highIdeal B p c := by
  classical
  refine MvPolynomial.mem_ideal_span_monomial_image.mpr fun x hx => ⟨_, ⟨i, rfl⟩, ?_⟩
  have := MvPolynomial.support_monomial_subset hx
  rw [mem_singleton] at this
  rw [this, Finsupp.single_le_iff]; exact hm

lemma toRoots_boxIdeal_mul_vdm {p w : ℕ} {f : MvPolynomial ℕ B} (hf : f ∈ boxIdeal B p w) :
    toRoots B p f * vdm B p ∈ highIdeal B p (p + w) := by
  have : boxIdeal B p w ≤
      Ideal.comap (toRoots B p) ((highIdeal B p (p + w)).colon ({vdm B p} : Set _)) := by
    refine Ideal.span_le.mpr ?_
    rintro x ((⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩) | rfl)
    · simp [toRoots_univA, rootA_of_lt hi]
    · show toRoots B p _ ∈ (highIdeal B p (p + w)).colon ({vdm B p} : Set (MvPolynomial (Fin p) B))
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      rcases p with _ | p
      · have : toRoots B 0 (hseq (univA B) n) = 0 := by
          have h := map_hseq (toRoots B 0 : MvPolynomial ℕ B →+* MvPolynomial (Fin 0) B)
            (univA_zero B) n
          have h2 := hseq_conv (a := fun n => rootA B 0 n) (rootA_zero 0) n
          rw [Finset.sum_eq_single (0, n)] at h2
          · rw [ite_eq_right (by lia)] at h2
            simp only [RingHom.coe_coe, toRoots_univA] at h
            rw [show toRoots B 0 (hseq (univA B) n) = _ from h]
            simpa [rootA_zero] using h2
          · intro x hx hne
            rw [HasAntidiagonal.mem_antidiagonal] at hx
            rw [rootA_of_lt, zero_mul]
            rcases Nat.eq_zero_or_pos x.1 with h0 | h0
            · exact absurd (Prod.ext h0 (by simp; lia)) hne
            · exact h0
          · simp
        rw [this, zero_mul]; exact zero_mem _
      · rw [← jt_single (univA_zero B) p n, toRoots_jt_mul_vdm, alternant_eq]
        refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
        refine monomial_mem_highIdeal _ (s.symm 0) ?_
        rw [Finsupp.mapDomain_apply_of_injective s.symm.injective]
        simp [shiftExp]; lia
    · simp [toRoots]
  have h := this hf
  rw [Ideal.mem_comap, Submodule.mem_colon_singleton] at h
  exact h

lemma dualFun_boxIdeal {p w : ℕ} (m : Box p w) {f : MvPolynomial ℕ B} (hf : f ∈ boxIdeal B p w) :
    dualFun B m.1 f = 0 := by
  rw [dualFun_apply]
  refine coeff_of_mem_highIdeal (toRoots_boxIdeal_mul_vdm hf) _ fun i => ?_
  have := m.2.2 i
  simp only [shiftExp, Finsupp.equivFunOnFinite_symm_apply_apply]
  lia

end universal

/-! ### The algebra and its basis -/

/-- The factorization algebra `R_{p,p+w}` over `B`. -/
abbrev FactorAlg (B : Type*) [CommRing B] (p w : ℕ) : Type _ := MvPolynomial ℕ B ⧸ boxIdeal B p w

section basis
variable (B : Type*) [CommRing B] (p w : ℕ)

/-- Jacobi–Trudi (Schubert) class of a partition. -/
noncomputable def schub (l : Box p w) : FactorAlg B p w :=
  Ideal.Quotient.mk _ (jt (univA B) l.1)

noncomputable def dualQ (m : Box p w) : FactorAlg B p w →ₗ[B] B :=
  ((boxIdeal B p w).restrictScalars B).liftQ (dualFun B m.1) fun _ hf => dualFun_boxIdeal m hf

lemma dualQ_schub (l m : Box p w) [Decidable (l = m)] :
    dualQ B p w m (schub B p w l) = if l = m then 1 else 0 := by
  classical
  refine (dualFun_jt l.2.1 m.2.1).trans ?_
  by_cases h : l = m
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]

theorem schub_linearIndependent : LinearIndependent B (schub B p w) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  ext m
  have h := congrArg (dualQ B p w m) hc
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at h
  simpa [dualQ_schub, Finsupp.sum_ite_eq'] using h

theorem schub_span : ⊤ ≤ Submodule.span B (Set.range (schub B p w)) := by
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (mem_jtSpan_sup p w f)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B (boxIdeal B p w)).toLinearMap) hy
  rw [jtSpan, Submodule.map_span, ← Set.range_comp] at this
  exact this

/-- **Schubert basis** of the factorization algebra, over every commutative ring. -/
noncomputable def schubBasis : Module.Basis (Box p w) B (FactorAlg B p w) :=
  .mk (schub_linearIndependent B p w) (schub_span B p w)

@[simp] lemma schubBasis_apply (l : Box p w) : schubBasis B p w l = schub B p w l := by
  simp [schubBasis]

end basis

end McKay
