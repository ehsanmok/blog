import McKayModuli.Normalization

/-!
# The forgetful map is birational onto its image

With at least two generators, the two cofactors on a branch are generically coprime, so the mark
polynomial is the gcd of two restricted generators and is determined by the source.
-/

open Finset Polynomial

namespace McKay
noncomputable section

section dependence
/-- Two polynomials in one variable over a domain are algebraically dependent. -/
lemma exists_dependence {E : Type*} [CommRing E] [IsDomain E] (q : Fin 2 → E[X]) :
    ∃ R : MvPolynomial (Fin 2) E, R ≠ 0 ∧ MvPolynomial.aeval q R = 0 := by
  by_contra h
  push Not at h
  have hq : AlgebraicIndependent E q := by
    rw [algebraicIndependent_iff]
    intro R hR
    by_contra hne
    exact h R hne hR
  have := hq.lift_cardinalMk_le_trdeg
  rw [Polynomial.trdeg_of_isDomain] at this
  simp at this

/-- Elimination of `X` from two polynomials `qₛ(X) + αₛ`. -/
lemma resultant_aux {E N : Type*} [CommRing E] [CommRing N] (ε : E →+* N) (q : Fin 2 → E[X])
    (α : Fin 2 → N) (R : MvPolynomial (Fin 2) E) (hR : MvPolynomial.aeval (fun s => -q s) R = 0) :
    ∃ A B : N[X], A * ((q 0).map ε + Polynomial.C (α 0)) + B * ((q 1).map ε + Polynomial.C (α 1)) =
      Polynomial.C (MvPolynomial.eval₂Hom ε α R) := by
  let I : Ideal N[X] := Ideal.span {(q 0).map ε + Polynomial.C (α 0), (q 1).map ε + Polynomial.C (α 1)}
  suffices h : Polynomial.C (MvPolynomial.eval₂Hom ε α R) ∈ I by
    obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp h
    exact ⟨A, B, hAB⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hs : ∀ s, (q s).map ε + Polynomial.C (α s) ∈ I := by
    intro s
    fin_cases s
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  have e : ((Ideal.Quotient.mk I).comp (Polynomial.C.comp (MvPolynomial.eval₂Hom ε α))) =
      ((Ideal.Quotient.mk I).comp ((Polynomial.mapRingHom ε).comp
        (MvPolynomial.aeval fun s => -q s).toRingHom)) := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) fun s => ?_
    · simp
    · change Ideal.Quotient.mk I (Polynomial.C (MvPolynomial.eval₂Hom ε α (MvPolynomial.X s))) =
        Ideal.Quotient.mk I (Polynomial.map ε (MvPolynomial.aeval (fun s => -q s) (MvPolynomial.X s)))
      rw [MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', Ideal.Quotient.eq, Polynomial.map_neg,
        sub_neg_eq_add, add_comm]
      exact hs s
  refine (DFunLike.congr_fun e R).trans ?_
  change Ideal.Quotient.mk I (Polynomial.map ε (MvPolynomial.aeval (fun s => -q s) R)) = 0
  rw [hR, Polynomial.map_zero, map_zero]

open Classical in
/-- A monic common factor with coprime cofactors is defined over any field of definition of the
products. -/
lemma lifts_of_coprime {K : Type*} [Field K] (K₀ : Subfield K) {F₀ F₁ P Q₀ Q₁ : K[X]}
    (h₀ : F₀ ∈ lifts K₀.subtype) (h₁ : F₁ ∈ lifts K₀.subtype) (e₀ : F₀ = P * Q₀) (e₁ : F₁ = P * Q₁)
    (hPm : P.Monic) (hcop : IsCoprime Q₀ Q₁) : P ∈ lifts K₀.subtype := by
  obtain ⟨f₀, hf₀⟩ := (mem_lifts _).mp h₀
  obtain ⟨f₁, hf₁⟩ := (mem_lifts _).mp h₁
  rw [← hf₀] at e₀
  rw [← hf₁] at e₁
  have hg := Polynomial.gcd_map (p := f₀) (q := f₁) K₀.subtype
  set g := EuclideanDomain.gcd f₀ f₁
  have hd1 : g.map K₀.subtype ∣ P := by
    obtain ⟨u, v, huv⟩ := hcop
    have : P = u * (f₀.map K₀.subtype) + v * (f₁.map K₀.subtype) := by
      rw [e₀, e₁]; linear_combination (-P) * huv
    rw [this, ← hg]
    exact dvd_add (Dvd.dvd.mul_left (EuclideanDomain.gcd_dvd_left _ _) _)
      (Dvd.dvd.mul_left (EuclideanDomain.gcd_dvd_right _ _) _)
  have hd2 : P ∣ g.map K₀.subtype := by
    rw [← hg]
    exact EuclideanDomain.dvd_gcd ⟨_, e₀⟩ ⟨_, e₁⟩
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero, zero_dvd_iff] at hd1
    exact hPm.ne_zero hd1
  refine (mem_lifts _).mpr ⟨g * Polynomial.C g.leadingCoeff⁻¹, ?_⟩
  have hm : (g * Polynomial.C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg0
  refine eq_of_monic_of_associated (hm.map _) hPm (associated_of_dvd_dvd ?_ ?_)
  · rw [Polynomial.map_mul, Polynomial.map_C]
    refine (associated_mul_unit_left _ _ ?_).dvd.trans hd1
    refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h => ?_)
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hg0) ((map_eq_zero K₀.subtype).mp h)
  · rw [Polynomial.map_mul]; exact Dvd.dvd.mul_right hd2 _

/-- A normal domain that is integral and birational over a subring is its normalization. -/
lemma normalization_aux {C N : Type*} [CommRing C] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    [Algebra C N] (H : Subalgebra C N) (hbir : ∀ y : N, ∃ h ∈ H, ∃ s ∈ H, s ≠ 0 ∧ s * y = h)
    (hint : ∀ y : N, IsIntegral H y) :
    IsFractionRing H (FractionRing N) ∧ IsIntegralClosure N H (FractionRing N) := by
  let K := FractionRing N
  have hne : ∀ {y : N}, y ≠ 0 → algebraMap N K y ≠ 0 := fun hy h =>
    hy (IsFractionRing.injective N K (h.trans (map_zero _).symm))
  constructor
  · have hinj : Function.Injective (algebraMap H K) := fun a b hab =>
      Subtype.ext (IsFractionRing.injective N K hab)
    have : FaithfulSMul H K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := N) z
    obtain ⟨h₁, hh₁, s₁, hs₁, n₁, e₁⟩ := hbir a
    obtain ⟨h₂, hh₂, s₂, hs₂, n₂, e₂⟩ := hbir b
    have hb' := hne (nonZeroDivisors.ne_zero hb)
    have n₁' := hne n₁
    have n₂' := hne n₂
    refine ⟨⟨h₁ * s₂, mul_mem hh₁ hs₂⟩, ⟨s₁ * h₂, mul_mem hs₁ hh₂⟩, ?_⟩
    change _ = algebraMap N K (h₁ * s₂) / algebraMap N K (s₁ * h₂)
    rw [← e₁, ← e₂, map_mul, map_mul, map_mul, map_mul,
      eq_div_iff (mul_ne_zero n₁' (mul_ne_zero n₂' hb')), div_mul_eq_mul_div, div_eq_iff hb']
    ring
  · refine ⟨IsFractionRing.injective _ _, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · exact IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := N))
    · rintro ⟨y, rfl⟩
      exact (hint y).algebraMap
end dependence

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
variable {C : Type*} [CommRing C] {r : ι → ℕ}

section injective
variable (M : Type*) [CommRing M] (js : Fin 2 → J) (i : ι)

/-- Two quotient constants on branch `i`, together with all `Pₗ(0)`. -/
def pairEmb : Fin 2 ⊕ ι → RVar J ι := Sum.elim (fun s => Sum.inr (js s, i)) Sum.inl

variable {js} in
omit [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι] in
lemma pairEmb_injective (hjs : Function.Injective js) : Function.Injective (pairEmb js i) := by
  rintro (s | l) (s' | l') h
  · simp only [pairEmb, Sum.elim_inl, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [hjs h]
  · simp [pairEmb] at h
  · simp [pairEmb] at h
  · simpa [pairEmb] using h

variable {js} in
lemma pair_deg_injective (hjs : Function.Injective js) :
    Function.Injective fun m : Fin 2 ⊕ ι →₀ ℕ => deg J ι (m.mapDomain (pairEmb js i)) := by
  intro m m' h
  have hv : ∀ m : Fin 2 ⊕ ι →₀ ℕ, ∀ v, (m.mapDomain (pairEmb js i)) (pairEmb js i v) = m v :=
    fun m v => Finsupp.mapDomain_apply_of_injective (pairEmb_injective i hjs) m v
  have h0 : ∀ m : Fin 2 ⊕ ι →₀ ℕ, ∀ j l, l ≠ i → (m.mapDomain (pairEmb js i)) (Sum.inr (j, l)) = 0 := by
    intro m j l hl
    refine Finsupp.mapDomain_notin_range _ _ ?_
    rintro ⟨s | l', h⟩
    · simp only [pairEmb, Sum.elim_inl, Sum.inr.injEq, Prod.mk.injEq] at h
      exact hl h.2.symm
    · simp [pairEmb] at h
  have h1 : ∀ s, m (Sum.inl s) = m' (Sum.inl s) := by
    intro s
    have h2 := congrFun h (Sum.inl (js s))
    simp only [deg_inl] at h2
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [h0 m _ l hl]; rfl) (by simp),
      Finset.sum_eq_single i (fun l _ hl => by rw [h0 m' _ l hl]; rfl) (by simp)] at h2
    have h3 : (m.mapDomain (pairEmb js i)) (Sum.inr (js s, i)) = _ := hv m (Sum.inl s)
    have h4 : (m'.mapDomain (pairEmb js i)) (Sum.inr (js s, i)) = _ := hv m' (Sum.inl s)
    rw [h3, h4] at h2
    exact_mod_cast h2
  have h1' : ∀ j, (m.mapDomain (pairEmb js i)) (Sum.inr (j, i)) =
      (m'.mapDomain (pairEmb js i)) (Sum.inr (j, i)) := by
    intro j
    by_cases hj : ∃ s, js s = j
    · obtain ⟨s, rfl⟩ := hj
      have h3 : (m.mapDomain (pairEmb js i)) (Sum.inr (js s, i)) = _ := hv m (Sum.inl s)
      have h4 : (m'.mapDomain (pairEmb js i)) (Sum.inr (js s, i)) = _ := hv m' (Sum.inl s)
      rw [h3, h4, h1]
    · have : Sum.inr (j, i) ∉ Set.range (pairEmb js i) := by
        rintro ⟨s | l', h⟩
        · simp only [pairEmb, Sum.elim_inl, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
          exact hj ⟨s, h⟩
        · simp [pairEmb] at h
      rw [Finsupp.mapDomain_notin_range _ _ this, Finsupp.mapDomain_notin_range _ _ this]
  ext (s | l)
  · exact h1 s
  · have h2 := congrFun h (Sum.inr l)
    simp only [deg_inr] at h2
    have h5 : ∑ j, ((m.mapDomain (pairEmb js i)) (Sum.inr (j, l)) : ℤ) =
        ∑ j, ((m'.mapDomain (pairEmb js i)) (Sum.inr (j, l)) : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hl : l = i
      · subst hl; rw [h1']
      · rw [h0 m j l hl, h0 m' j l hl]
    have h3 : (m.mapDomain (pairEmb js i)) (Sum.inl l) = _ := hv m (Sum.inr l)
    have h4 : (m'.mapDomain (pairEmb js i)) (Sum.inl l) = _ := hv m' (Sum.inr l)
    rw [h3, h4, h5] at h2
    have := sub_left_injective h2
    exact_mod_cast this

/-- The evaluation `E[A₀,A₁] → C[P,α]/resIdeal`, `E = M[P]`. -/
def pairEval : MvPolynomial (Fin 2) (MvPolynomial ι M) →+* ResRing J ι M :=
  (Ideal.Quotient.mk (resIdeal J ι M)).comp
    ((MvPolynomial.rename (pairEmb js i)).toRingHom.comp (MvPolynomial.sumAlgEquiv M (Fin 2) ι).symm.toRingHom)

variable {js} in
/-- **Two quotient constants on one branch are algebraically independent over the marks.** -/
lemma pairEval_injective (hjs : Function.Injective js) : Function.Injective (pairEval M js i) := by
  rw [injective_iff_map_eq_zero]
  intro R hR
  set f := (MvPolynomial.sumAlgEquiv M (Fin 2) ι).symm R with hf
  have h1 : MvPolynomial.rename (pairEmb js i) f ∈ resIdeal J ι M := Ideal.Quotient.eq_zero_iff_mem.mp hR
  rw [← ker_param] at h1
  have h2 : param J ι M (MvPolynomial.rename (pairEmb js i) f) = 0 := h1
  have h3 : (param J ι M (MvPolynomial.rename (pairEmb js i) f)).coeff =
      f.coeff.mapDomain fun m => deg J ι (m.mapDomain (pairEmb js i)) := by
    clear_value f
    clear hf h1 h2 hR
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [MvPolynomial.rename_monomial, param_monomial]
      change (Finsupp.single _ c : Lat J ι →₀ M) = Finsupp.mapDomain _ (Finsupp.single m c)
      rw [Finsupp.mapDomain_single]
    | add p q hp hq =>
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, hp, hq,
        Finsupp.mapDomain_add]
  rw [h2] at h3
  have h4 : f = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    have h6 : f.coeff.mapDomain (fun m => deg J ι (m.mapDomain (pairEmb js i))) =
        (0 : MvPolynomial (Fin 2 ⊕ ι) M).coeff.mapDomain
          (fun m => deg J ι (m.mapDomain (pairEmb js i))) := by
      rw [← h3]; simp [Finsupp.mapDomain_zero]
    exact Finsupp.mapDomain_injective (pair_deg_injective i hjs) h6
  exact (map_eq_zero_iff _ (MvPolynomial.sumAlgEquiv M (Fin 2) ι).symm.injective).mp h4

@[simp] lemma pairEval_X (s : Fin 2) :
    pairEval M js i (MvPolynomial.X s) = Ideal.Quotient.mk _ (vA M (js s) i) := by
  refine congrArg _ ((congrArg (MvPolynomial.rename (pairEmb js i)) (MvPolynomial.sumAlgEquiv_symm_X _ _ _ _)).trans ?_)
  exact (MvPolynomial.rename_X _ _)

@[simp] lemma pairEval_C_X (l : ι) :
    pairEval M js i (MvPolynomial.C (MvPolynomial.X l)) = Ideal.Quotient.mk _ (vP J ι M l) := by
  refine congrArg _ ((congrArg (MvPolynomial.rename (pairEmb js i)) (MvPolynomial.sumAlgEquiv_symm_C_X _ _ _ _)).trans ?_)
  exact (MvPolynomial.rename_X _ _)

@[simp] lemma pairEval_C_C (c : M) :
    pairEval M js i (MvPolynomial.C (MvPolynomial.C c)) = Ideal.Quotient.mk _ (MvPolynomial.C c) := by
  refine congrArg _ ((congrArg (MvPolynomial.rename (pairEmb js i)) (MvPolynomial.sumAlgEquiv_symm_C_C _ _ _ _)).trans ?_)
  exact (MvPolynomial.rename_C _ _)
end injective

section coprime
variable [Nonempty ι] (G : J → ι → C[X])

/-- **Generic coprimality of the cofactors.** -/
lemma cofactor_resultant [IsDomain C] (i : ι) {js : Fin 2 → J} (hjs : Function.Injective js) :
    ∃ ρ : ClRing J C r, ρ ≠ 0 ∧ ∃ A B : (ClRing J C r)[X],
      A * univCofactor G (js 0) i + B * univCofactor G (js 1) i = Polynomial.C ρ := by
  let M := MarkRing C r
  let E := MvPolynomial ι M
  let ev := pairEval M js i
  let ε : E →+* ClRing J C r := ev.comp MvPolynomial.C
  -- the mark polynomial and the nonconstant parts of the cofactors over `E`
  let PE : E[X] := markPoly (fun k => MvPolynomial.C (MvPolynomial.X ⟨i, k⟩)) (MvPolynomial.X i)
  have hPE : PE.map ε = univMark J C r i := by
    rw [map_markPoly, univMark]
    congr 1
    · funext k; exact pairEval_C_C _ _ _ _
    · exact pairEval_C_X _ _ _ _
  let q : Fin 2 → E[X] := fun s => quotPoly PE ((G (js s) i).map (algebraMap C E)) 0
  have hq : ∀ s, univCofactor G (js s) i =
      (q s).map ε + Polynomial.C ((univPt J C r).1.α (js s) i) := by
    intro s
    have hc : ε.comp (algebraMap C E) = algebraMap C (ClRing J C r) := by
      ext c; exact pairEval_C_C _ _ _ _
    rw [map_quotPoly ε (markPoly_monic _ _), hPE, Polynomial.map_map, hc, univCofactor, quotPoly,
      quotPoly, show ε 0 = 0 from map_zero ε, Polynomial.C_0, add_zero]
  obtain ⟨R, hR0, hR⟩ := exists_dependence fun s => -q s
  refine ⟨ev R, fun h => hR0 (pairEval_injective M i hjs (h.trans (map_zero _).symm)), ?_⟩
  obtain ⟨A, B, h⟩ := resultant_aux ε q (fun s => (univPt J C r).1.α (js s) i) R hR
  refine ⟨A, B, ?_⟩
  rw [hq, hq, h]
  congr 1
  refine DFunLike.congr_fun (?_ : MvPolynomial.eval₂Hom ε _ = ev) R
  refine MvPolynomial.ringHom_ext (fun x => ?_) fun s => ?_
  · simp [ε]
  · rw [MvPolynomial.eval₂Hom_X']; exact (pairEval_X _ _ _ _).symm
end coprime

section birational
variable [Nonempty ι] [IsDomain C] (G : J → ι → C[X])

/-- **The forgetful map is birational onto its image**: every function on the closure is a quotient of
functions coming from the source. -/
theorem srcMap_birational (hJ : 2 ≤ Fintype.card J) (hG : ∀ j i, (G j i).coeff 0 = 0)
    (y : ClRing J C r) : ∃ h s : SrcRing J C r, srcMap G s ≠ 0 ∧ srcMap G s * y = srcMap G h := by
  classical
  let N := ClRing J C r
  let K := FractionRing N
  let ψ : SrcRing J C r →+* K := (algebraMap N K).comp (srcMap G).toRingHom
  let K₀ : Subfield K := Subfield.closure (ψ.range : Set K)
  have hψ : ∀ x, ψ x ∈ K₀ := fun x => Subfield.subset_closure ⟨x, rfl⟩
  obtain ⟨js, hjs⟩ : ∃ js : Fin 2 → J, Function.Injective js := by
    have := Function.Embedding.nonempty_of_card_le (α := Fin 2) (β := J) (by simpa using hJ)
    exact ⟨this.some, this.some.injective⟩
  have hF : ∀ j i, ((univSrc (r := r) G j i).map (srcMap G).toRingHom).map (algebraMap N K) ∈
      lifts K₀.subtype := fun j i => (lifts_iff_coeff_lifts _).mpr fun n => by
        rw [Polynomial.map_map, coeff_map]
        exact ⟨⟨_, hψ ((univSrc (r := r) G j i).coeff n)⟩, rfl⟩
  have hP : ∀ i, (univMark J C r i).map (algebraMap N K) ∈ lifts K₀.subtype := by
    intro i
    obtain ⟨ρ, hρ, A, B, hAB⟩ := cofactor_resultant (r := r) G i hjs
    set P := (univMark J C r i).map (algebraMap N K) with hPdef
    have hPm : P.Monic := (univMark_monic i).map _
    have hcop : IsCoprime ((univCofactor G (js 0) i).map (algebraMap N K))
        ((univCofactor G (js 1) i).map (algebraMap N K)) := by
      have hne : algebraMap N K ρ ≠ 0 := fun h => hρ (IsFractionRing.injective N K (h.trans (map_zero _).symm))
      refine ⟨Polynomial.C (algebraMap N K ρ)⁻¹ * A.map (algebraMap N K),
        Polynomial.C (algebraMap N K ρ)⁻¹ * B.map (algebraMap N K), ?_⟩
      have h := congrArg (Polynomial.map (algebraMap N K)) hAB
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at h
      rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hne, C_1]
    exact lifts_of_coprime K₀ (hF (js 0) i) (hF (js 1) i)
      (by rw [univ_factor hG, Polynomial.map_mul]) (by rw [univ_factor hG, Polynomial.map_mul]) hPm hcop
  have hα : ∀ j i, algebraMap N K ((univPt J C r).1.α j i) ∈ K₀ := by
    intro j i
    have h := divByMonic_mem_lifts _ (hF j i) (hP i) ((univMark_monic i).map _)
    rw [univ_factor hG, Polynomial.map_mul, mul_divByMonic_cancel_left _ ((univMark_monic i).map _)] at h
    obtain ⟨z, hz⟩ := coeff_mem_of_lifts h 0
    rw [coeff_map, univCofactor, quotPoly_coeff_zero] at hz
    rw [← hz]; exact z.2
  let T : Subalgebra C N :=
    { K₀.toSubring.comap (algebraMap N K) with
      algebraMap_mem' := fun c => by
        have := (srcMap (r := r) G).commutes c
        rw [← this]
        exact hψ _ }
  have hy : algebraMap N K y ∈ K₀ := cl_generated' T (fun i n => by
    obtain ⟨z, hz⟩ := coeff_mem_of_lifts (hP i) n
    rw [coeff_map] at hz
    change algebraMap N K _ ∈ K₀
    rw [← hz]; exact z.2) hα y
  obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.mp hy
  rw [Subring.closure_eq] at ha hb
  obtain ⟨h, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  by_cases hs : srcMap G s = 0
  · have h0 : ψ s = 0 := by
      change algebraMap N K (srcMap G s) = 0
      rw [hs, map_zero]
    rw [h0, div_zero] at hab
    have : y = 0 := IsFractionRing.injective N K (hab.symm.trans (map_zero _).symm)
    exact ⟨0, 1, by simp, by rw [this]; simp⟩
  · refine ⟨h, s, hs, IsFractionRing.injective N K ?_⟩
    have hs' : ψ s ≠ 0 := fun h0 => hs (IsFractionRing.injective N K (h0.trans (map_zero _).symm))
    rw [map_mul]
    change ψ s * _ = ψ h
    rw [← hab, mul_div_cancel₀ _ hs']

/-- **The marked closure is the normalization of its image.**  `ClRing` is the integral closure, in its
fraction field, of the coordinate ring of the image of the forgetful map. -/
theorem closure_is_normalization [IsIntegrallyClosed C] (hJ : 2 ≤ Fintype.card J)
    (hG : ∀ j i, (G j i).coeff 0 = 0)
    (hlead : ∀ i, ∃ j, IsUnit (G j i).leadingCoeff ∧ r i + 1 < (G j i).natDegree) :
    IsFractionRing (srcMap (r := r) G).range (FractionRing (ClRing J C r)) ∧
    IsIntegralClosure (ClRing J C r) (srcMap (r := r) G).range (FractionRing (ClRing J C r)) ∧
    (srcMap (r := r) G).toRingHom.Finite := by
  have : IsIntegrallyClosed (MarkRing C r) := isIntegrallyClosed_mvPolynomial
  have : IsIntegrallyClosed (ClRing J C r) := isIntegrallyClosed_resRing J ι (MarkRing C r)
  obtain ⟨h1, h2⟩ := normalization_aux (srcMap (r := r) G).range (fun y => by
      obtain ⟨h, s, hs, e⟩ := srcMap_birational G hJ hG y
      exact ⟨_, ⟨h, rfl⟩, _, ⟨s, rfl⟩, hs, e⟩) (fun y => by
      obtain ⟨p, hp, hp0⟩ := srcMap_isIntegral G hG hlead y
      refine ⟨p.map (srcMap (r := r) G).rangeRestrict.toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp0)
  exact ⟨h1, h2, srcMap_finite G hG hlead⟩
end birational
end
end McKay
