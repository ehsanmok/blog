import McKayModuli.Toric

/-!
# Normality of the residual ring

If `C` is an integrally closed domain then `C[P,α]/resIdeal` is an integrally closed domain.
-/

open Finset

namespace McKay
noncomputable section

section laurent
variable (τ : Type*) [Fintype τ] (C : Type*) [CommRing C]

/-- `ℕ^τ → ℤ^τ`. -/
def castExp : (τ →₀ ℕ) →+ (τ → ℤ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Polynomials inside Laurent polynomials. -/
def polyToLaurent : MvPolynomial τ C →ₐ[C] AddMonoidAlgebra C (τ → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom C C (castExp τ)

variable {τ C}
lemma castExp_injective : Function.Injective (castExp τ) := by
  intro m m' h; ext i; exact Int.ofNat_inj.mp (congrFun h i)

lemma polyToLaurent_injective : Function.Injective (polyToLaurent τ C) :=
  AddMonoidAlgebra.mapDomain_injective castExp_injective

lemma polyToLaurent_monomial (m : τ →₀ ℕ) (c : C) :
    polyToLaurent τ C (MvPolynomial.monomial m c) = AddMonoidAlgebra.single (castExp τ m) c :=
  AddMonoidAlgebra.mapDomain_single

lemma nonneg_of_mem_range (f : MvPolynomial τ C) (e : τ → ℤ)
    (he : (polyToLaurent τ C f).coeff e ≠ 0) (i : τ) : 0 ≤ e i := by
  classical
  have h : e ∈ (Finsupp.mapDomain (castExp τ) f.coeff).support := Finsupp.mem_support_iff.mpr he
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact Int.natCast_nonneg _

/-- Monomials, as a multiplicative set of polynomials. -/
def monos (τ C : Type*) [CommRing C] : Submonoid (MvPolynomial τ C) where
  carrier := Set.range fun m => MvPolynomial.monomial m 1
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', by simp [MvPolynomial.monomial_mul]⟩

lemma isLocalization_laurent :
    letI := (polyToLaurent τ C).toRingHom.toAlgebra
    IsLocalization (monos τ C) (AddMonoidAlgebra C (τ → ℤ)) := by
  letI := (polyToLaurent τ C).toRingHom.toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    change IsUnit (polyToLaurent τ C (MvPolynomial.monomial m 1))
    rw [polyToLaurent_monomial]
    exact IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-castExp τ m) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl)
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨(0, 1), by simp⟩
    | add f g hf hg =>
      obtain ⟨⟨x, s⟩, hx⟩ := hf
      obtain ⟨⟨y, t⟩, hy⟩ := hg
      refine ⟨(x * t + y * s, s * t), ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at *
      rw [← hx, ← hy]; ring
    | single e c =>
      let m : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-e i).toNat
      let m' : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (e i).toNat
      refine ⟨(MvPolynomial.monomial m' c, ⟨_, m, rfl⟩), ?_⟩
      change _ * polyToLaurent τ C _ = polyToLaurent τ C _
      rw [polyToLaurent_monomial, polyToLaurent_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      funext i
      simp only [Pi.add_apply, castExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, m, m',
        Finsupp.equivFunOnFinite_symm_apply_apply]
      lia
  · intro x y h
    exact ⟨1, by rw [polyToLaurent_injective h]⟩

lemma monos_le [IsDomain C] : monos τ C ≤ nonZeroDivisors (MvPolynomial τ C) := by
  rintro _ ⟨m, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (by simp)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma isIntegrallyClosed_mvPolynomial [IsDomain C] [IsIntegrallyClosed C] :
    IsIntegrallyClosed (MvPolynomial τ C) := by
  let K := FractionRing C
  have hinj : Function.Injective (algebraMap (MvPolynomial τ C) (MvPolynomial τ K)) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective C K)
  have : FaithfulSMul (MvPolynomial τ C) (MvPolynomial τ K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsIntegrallyClosed (MvPolynomial τ K) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  suffices IsIntegrallyClosedIn (MvPolynomial τ C) (MvPolynomial τ K) from
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial τ K)
  refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {f} hf => ?_⟩
  have h := fun n => IsIntegrallyClosed.isIntegral_iff.mp
    (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hf n)
  choose c hc using h
  refine ⟨∑ m ∈ f.support, MvPolynomial.monomial m (c m), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← hc m]
  exact MvPolynomial.map_monomial _ _ _

instance isIntegrallyClosed_laurent [IsDomain C] [IsIntegrallyClosed C] :
    IsIntegrallyClosed (AddMonoidAlgebra C (τ → ℤ)) :=
  letI := (polyToLaurent τ C).toRingHom.toAlgebra
  haveI := isLocalization_laurent (τ := τ) (C := C)
  haveI := isIntegrallyClosed_mvPolynomial (τ := τ) (C := C)
  isIntegrallyClosed_of_isLocalization _ (monos τ C) monos_le

/-- A Laurent polynomial integral over the polynomials has no negative exponents. -/
lemma nonneg_of_isIntegral [IsDomain C] [IsIntegrallyClosed C] (f : AddMonoidAlgebra C (τ → ℤ))
    (hf : (polyToLaurent τ C).toRingHom.IsIntegralElem f) (e : τ → ℤ) (he : f.coeff e ≠ 0) (i : τ) :
    0 ≤ e i := by
  letI := (polyToLaurent τ C).toRingHom.toAlgebra
  haveI := isLocalization_laurent (τ := τ) (C := C)
  haveI := isIntegrallyClosed_mvPolynomial (τ := τ) (C := C)
  let K := FractionRing (MvPolynomial τ C)
  have hu : ∀ y : monos τ C, IsUnit (algebraMap (MvPolynomial τ C) K y) := fun y =>
    IsLocalization.map_units K (⟨y.1, monos_le y.2⟩ : nonZeroDivisors (MvPolynomial τ C))
  let g : AddMonoidAlgebra C (τ → ℤ) →+* K := IsLocalization.lift (M := monos τ C) hu
  have hg : ∀ x, g (algebraMap (MvPolynomial τ C) (AddMonoidAlgebra C (τ → ℤ)) x) =
    algebraMap (MvPolynomial τ C) K x := fun x => IsLocalization.lift_eq hu x
  letI := g.toAlgebra
  haveI : IsScalarTower (MvPolynomial τ C) (AddMonoidAlgebra C (τ → ℤ)) K :=
    IsScalarTower.of_algebraMap_eq fun x => (hg x).symm
  haveI : IsFractionRing (AddMonoidAlgebra C (τ → ℤ)) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (monos τ C) _ K
  have h : IsIntegral (MvPolynomial τ C) f := hf
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h.algebraMap (B := K))
  have : polyToLaurent τ C y = f := IsFractionRing.injective (AddMonoidAlgebra C (τ → ℤ)) K
    ((IsScalarTower.algebraMap_apply _ _ _ _).symm.trans hy)
  rw [← this] at he
  exact nonneg_of_mem_range y e he i

end laurent

section cone
variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]

/-- The facet functionals of the exponent cone. -/
def facet (J ι : Type*) [Fintype J] [Fintype ι] [DecidableEq ι] : (Lat J ι) →+ (J ⊕ Finset ι → ℤ) where
  toFun e := Sum.elim (fun j => e (Sum.inl j))
    (fun S => ∑ j, e (Sum.inl j) + ∑ i ∈ S, e (Sum.inr i))
  map_zero' := by ext (j | S) <;> simp
  map_add' e e' := by
    ext (j | S)
    · simp
    · simp [sum_add_distrib]; ring

@[simp] lemma facet_inl (e : Lat J ι) (j : J) : facet J ι e (Sum.inl j) = e (Sum.inl j) := rfl
@[simp] lemma facet_inr (e : Lat J ι) (S : Finset ι) :
    facet J ι e (Sum.inr S) = ∑ j, e (Sum.inl j) + ∑ i ∈ S, e (Sum.inr i) := rfl

lemma facet_injective : Function.Injective (facet J ι) := by
  intro e e' h
  have h1 : ∀ j, e (Sum.inl j) = e' (Sum.inl j) := fun j => congrFun h (Sum.inl j)
  ext (j | i)
  · exact h1 j
  · have := congrFun h (Sum.inr {i})
    simpa [h1] using this

lemma facet_deg_nonneg (m : RVar J ι →₀ ℕ) (x) : 0 ≤ facet J ι (deg J ι m) x := by
  rcases x with j | S
  · rw [facet_inl, deg_inl]; positivity
  · rw [facet_inr]
    simp only [deg_inl, deg_inr, sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    have h1 : ∑ i ∈ S, ∑ j, (m (Sum.inr (j, i)) : ℤ) ≤ ∑ i, ∑ j, (m (Sum.inr (j, i)) : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => by positivity
    have h2 : (0 : ℤ) ≤ ∑ i ∈ S, (m (Sum.inl i) : ℤ) := by positivity
    rw [Finset.sum_comm (s := univ) (t := S)]
    linarith

/-- **Saturation.** A lattice point satisfying all facet inequalities is an exponent. -/
lemma exists_deg_eq [Nonempty ι] : ∀ n : ℕ, ∀ e : Lat J ι, ∑ j, e (Sum.inl j) = n →
    (∀ x, 0 ≤ facet J ι e x) → ∃ m, deg J ι m = e := by
  intro n
  induction n with
  | zero =>
    intro e hn he
    have h0 : ∀ j, e (Sum.inl j) = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => he (Sum.inl j)).mp (by exact_mod_cast hn) j (mem_univ j)
    have h1 : ∀ i, 0 ≤ e (Sum.inr i) := fun i => by simpa [h0] using he (Sum.inr {i})
    refine ⟨Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (e (Sum.inr i)).toNat) fun _ => 0), ?_⟩
    ext (j | i)
    · simp [h0]
    · simp [h1]
  | succ n ih =>
    intro e hn he
    obtain ⟨j, hj⟩ : ∃ j, 0 < e (Sum.inl j) := by
      by_contra h; push Not at h
      have := Finset.sum_nonpos fun j (_ : j ∈ univ) => h j
      rw [hn] at this; push_cast at this; linarith
    have step : ∀ i, (∀ S, i ∉ S → 0 < facet J ι e (Sum.inr S)) → ∃ m, deg J ι m = e := by
      intro i hi
      have hs : ∑ k, (e - deg J ι (Finsupp.single (Sum.inr (j, i)) 1)) (Sum.inl k) = n := by
        rw [deg_vA]
        simp only [Pi.sub_apply, sum_sub_distrib, hn]
        simp [Pi.single_apply]
      obtain ⟨m, hm⟩ := ih (e - deg J ι (Finsupp.single (Sum.inr (j, i)) 1)) hs (by
        rintro (k | S)
        · rw [deg_vA]
          have := he (Sum.inl k)
          by_cases h : k = j
          · subst h; simp; lia
          · simpa [h] using this
        · rw [facet_inr, hs]
          have h2 := he (Sum.inr S)
          rw [facet_inr, hn] at h2
          have h3 : ∑ a ∈ S, (e - deg J ι (Finsupp.single (Sum.inr (j, i)) 1)) (Sum.inr a) =
              ∑ a ∈ S, e (Sum.inr a) + if i ∈ S then 1 else 0 := by
            rw [deg_vA]
            simp [sum_sub_distrib, Pi.single_apply, sum_add_distrib]
          rw [h3]
          by_cases h : i ∈ S
          · rw [ite_eq_left h]; push_cast at h2; linarith
          · have h4 := hi S h
            rw [facet_inr, hn] at h4
            rw [ite_eq_right h]; push_cast at h4; lia)
      exact ⟨m + Finsupp.single (Sum.inr (j, i)) 1, by rw [map_add, hm]; abel⟩
    by_cases hneg : ∃ i, e (Sum.inr i) < 0
    · obtain ⟨i, hi⟩ := hneg
      refine step i fun S hS => ?_
      have := he (Sum.inr (insert i S))
      rw [facet_inr, Finset.sum_insert hS] at this
      rw [facet_inr]; linarith
    · push Not at hneg
      refine step (Classical.arbitrary ι) fun S _ => ?_
      rw [facet_inr, hn]
      have := Finset.sum_nonneg fun i (_ : i ∈ S) => hneg i
      push_cast; linarith

variable (J ι) (C : Type*) [CommRing C]

/-- The residual ring `C[P,α]/(raw equations, minors)`. -/
abbrev ResRing : Type _ := MvPolynomial (RVar J ι) C ⧸ resIdeal J ι C

/-- The residual ring as a ring of Laurent polynomials. -/
def resToLaurent : ResRing J ι C →ₐ[C] AddMonoidAlgebra C (Lat J ι) :=
  Ideal.Quotient.liftₐ _ (param J ι C) fun _ h => resIdeal_le_ker h

lemma resToLaurent_injective : Function.Injective (resToLaurent J ι C) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_param]
  exact hx

instance [IsDomain C] : IsDomain (ResRing J ι C) :=
  (resToLaurent_injective J ι C).isDomain (resToLaurent J ι C).toRingHom

instance [IsDomain C] : (resIdeal J ι C).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- **Normality of the residual ring.** -/
instance isIntegrallyClosed_resRing [Nonempty ι] [IsDomain C] [IsIntegrallyClosed C] :
    IsIntegrallyClosed (ResRing J ι C) := by
  letI := (resToLaurent J ι C).toRingHom.toAlgebra
  haveI : FaithfulSMul (ResRing J ι C) (AddMonoidAlgebra C (Lat J ι)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (resToLaurent_injective J ι C)
  suffices IsIntegrallyClosedIn (ResRing J ι C) (AddMonoidAlgebra C (Lat J ι)) from
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (AddMonoidAlgebra C (Lat J ι))
  refine isIntegrallyClosedIn_iff.mpr ⟨resToLaurent_injective J ι C, fun {f} hf => ?_⟩
  -- pass to facet coordinates
  let Φ : AddMonoidAlgebra C (Lat J ι) →ₐ[C] AddMonoidAlgebra C (J ⊕ Finset ι → ℤ) :=
    AddMonoidAlgebra.mapDomainAlgHom C C (facet J ι)
  let g : (RVar J ι →₀ ℕ) → (J ⊕ Finset ι →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm fun x => (facet J ι (deg J ι m) x).toNat
  have key : ∀ x : ResRing J ι C, ∃ y, polyToLaurent _ C y = Φ (resToLaurent J ι C x) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ∃ y, polyToLaurent _ C y = Φ (param J ι C p)
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      refine ⟨MvPolynomial.monomial (g m) c, ?_⟩
      rw [param_monomial, polyToLaurent_monomial]
      refine Eq.trans ?_ AddMonoidAlgebra.mapDomain_single.symm
      congr 1
      funext x
      simp [g, castExp, facet_deg_nonneg m x]
    | add p q hp hq =>
      obtain ⟨y, hy⟩ := hp
      obtain ⟨z, hz⟩ := hq
      exact ⟨y + z, by rw [map_add, hy, hz, map_add, map_add]⟩
  have hint : (polyToLaurent _ C).toRingHom.IsIntegralElem (Φ f) := by
    choose y hy using key
    obtain ⟨p, hp, hp0⟩ := hf
    have hy0 : y 0 = 0 := polyToLaurent_injective (by rw [hy]; simp)
    have hyh : ∀ a b, y (a + b) = y a + y b := fun a b =>
      polyToLaurent_injective (by rw [map_add, hy, hy, hy]; simp)
    have hym : ∀ a b, y (a * b) = y a * y b := fun a b =>
      polyToLaurent_injective (by rw [map_mul, hy, hy, hy]; simp)
    have hy1 : y 1 = 1 := polyToLaurent_injective (by rw [hy]; simp)
    let Y : ResRing J ι C →+* MvPolynomial (J ⊕ Finset ι) C :=
      { toFun := y, map_one' := hy1, map_zero' := hy0, map_mul' := hym, map_add' := hyh }
    refine ⟨p.map Y, hp.map Y, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (polyToLaurent _ C).toRingHom.comp Y = Φ.toRingHom.comp (algebraMap (ResRing J ι C) _) :=
      RingHom.ext hy
    rw [this]
    have h2 := Polynomial.hom_eval₂ p (algebraMap (ResRing J ι C) _) Φ.toRingHom f
    refine h2.symm.trans ?_
    rw [hp0, map_zero]
  have hsupp : ∀ e, f.coeff e ≠ 0 → ∃ m, deg J ι m = e := by
    intro e he
    have h1 : ∀ x, 0 ≤ facet J ι e x := nonneg_of_isIntegral (Φ f) hint _ (by
      have : (Φ f).coeff (facet J ι e) = f.coeff e :=
        Finsupp.mapDomain_apply_of_injective facet_injective f.coeff e
      rw [this]; exact he)
    have h2 : 0 ≤ ∑ j, e (Sum.inl j) := Finset.sum_nonneg fun j _ => h1 (Sum.inl j)
    exact exists_deg_eq (∑ j, e (Sum.inl j)).toNat e (by rw [Int.toNat_of_nonneg h2]) h1
  -- rebuild a preimage
  choose! s hs using hsupp
  refine ⟨Ideal.Quotient.mk _ (f.coeff.sum fun e c => MvPolynomial.monomial (s e) c), ?_⟩
  change param J ι C _ = f
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_single f]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [param_monomial, hs e (Finsupp.mem_support_iff.mp he)]

end cone
end
end McKay
