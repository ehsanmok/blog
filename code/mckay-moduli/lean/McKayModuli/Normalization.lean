import McKayModuli.Incidence

/-!
# The forgetful map is finite and birational, and the closure is the normalization of its image
-/

open Finset Polynomial

namespace McKay
noncomputable section

section general
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Quotients by monic polynomials stay inside any coefficient ring. -/
lemma divByMonic_mem_lifts (φ : R →+* S) {f P : S[X]} (hf : f ∈ lifts φ) (hP : P ∈ lifts φ)
    (hm : P.Monic) : f /ₘ P ∈ lifts φ := by
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hP hm
  obtain ⟨g, rfl⟩ := (mem_lifts _).mp hf
  exact (mem_lifts _).mpr ⟨g /ₘ Q, by rw [map_divByMonic φ hQm, hQ]⟩

lemma coeff_mem_of_lifts {φ : R →+* S} {f : S[X]} (hf : f ∈ lifts φ) (n : ℕ) : f.coeff n ∈ φ.range := by
  have := (lifts_iff_coeff_lifts _).mp hf n
  exact this

/-- Elements integral along an algebra map, as a subalgebra. -/
def integralSub {C A N : Type*} [CommRing C] [CommRing A] [CommRing N] [Algebra C A] [Algebra C N]
    (φ : A →ₐ[C] N) : Subalgebra C N where
  carrier := {y | φ.toRingHom.IsIntegralElem y}
  mul_mem' hx hy := RingHom.IsIntegralElem.mul _ hx hy
  add_mem' hx hy := RingHom.IsIntegralElem.add _ hx hy
  algebraMap_mem' c := by
    have := φ.commutes c
    rw [← this]
    exact RingHom.isIntegralElem_map φ.toRingHom

lemma coeff_divByMonic_integral {A N : Type*} [CommRing A] [CommRing N] (φ : A →+* N) {f P : N[X]}
    (hf : ∀ n, φ.IsIntegralElem (f.coeff n)) (hP : ∀ n, φ.IsIntegralElem (P.coeff n)) (hm : P.Monic)
    (n : ℕ) : φ.IsIntegralElem ((f /ₘ P).coeff n) := by
  letI := φ.toAlgebra
  let O := integralClosure A N
  have h1 : f ∈ lifts (algebraMap O N) := (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hf n⟩, rfl⟩
  have h2 : P ∈ lifts (algebraMap O N) := (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨z, hz⟩ := coeff_mem_of_lifts (divByMonic_mem_lifts _ h1 h2 hm) n
  rw [← hz]; exact z.2

end general

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι] [Nonempty ι]
variable {C : Type*} [CommRing C] {r : ι → ℕ} (G : J → ι → C[X])

/-- The universal mark polynomial over the closure. -/
def univMark (J C : Type*) [Fintype J] [DecidableEq J] [CommRing C] (r : ι → ℕ) (i : ι) :
    (ClRing J C r)[X] := markPoly ((univPt J C r).1.e i) ((univPt J C r).1.x i)

omit [Nonempty ι] in
lemma univMark_monic (i : ι) : (univMark J C r i).Monic := markPoly_monic _ _

/-- The universal cofactor. -/
def univCofactor (j : J) (i : ι) : (ClRing J C r)[X] :=
  quotPoly (univMark J C r i) ((G j i).map (algebraMap C _)) ((univPt J C r).1.α j i)

variable {G} in
lemma univ_factor (hG : ∀ j i, (G j i).coeff 0 = 0) (j : J) (i : ι) :
    (univSrc (r := r) G j i).map (srcMap G).toRingHom = univMark J C r i * univCofactor G j i :=
  map_univSrc G hG j i

omit [Nonempty ι] in
/-- A subring of the closure containing `C` and all marks and quotient constants is everything. -/
lemma cl_generated (T : Subalgebra C (ClRing J C r)) (he : ∀ i k, (univPt J C r).1.e i k ∈ T)
    (hx : ∀ i, (univPt J C r).1.x i ∈ T) (hα : ∀ j i, (univPt J C r).1.α j i ∈ T) (y : ClRing J C r) :
    y ∈ T := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction f using MvPolynomial.induction_on with
  | C p =>
    induction p using MvPolynomial.induction_on with
    | C c => exact T.algebraMap_mem c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p k hp => rw [map_mul, map_mul]; exact mul_mem hp (he k.1 k.2)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases v with i | ⟨j, i⟩
    · exact hx i
    · exact hα j i

omit [Nonempty ι] in
/-- Same statement in terms of the coefficients of the mark polynomials. -/
lemma cl_generated' (T : Subalgebra C (ClRing J C r)) (hP : ∀ i n, (univMark J C r i).coeff n ∈ T)
    (hα : ∀ j i, (univPt J C r).1.α j i ∈ T) (y : ClRing J C r) : y ∈ T := by
  refine cl_generated T (fun i k => ?_) (fun i => ?_) hα y
  · have h := polyOf_coeff (seqOf (Fin.snoc ((univPt J C r).1.e i) ((univPt J C r).1.x i) :
      Fin (r i + 1) → ClRing J C r)) (show (k : ℕ) + 1 ≤ r i + 1 by have := k.2; lia)
    have h2 := seqOf_succ (Fin.snoc ((univPt J C r).1.e i) ((univPt J C r).1.x i) :
      Fin (r i + 1) → ClRing J C r) k.castSucc
    simp only [Fin.snoc_castSucc, Fin.val_castSucc] at h2
    rw [← h2, ← h]
    exact hP i _
  · rw [← markPoly_coeff_zero ((univPt J C r).1.e i) ((univPt J C r).1.x i)]
    exact hP i 0

/-! ### Finiteness -/

lemma univSrc_natDegree_le (j : J) (i : ι) (h : r i + 1 < (G j i).natDegree) :
    (univSrc (r := r) G j i).natDegree ≤ (G j i).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [univSrc, srcPoly_coeff_gt _ _ _ (by lia), coeff_map, coeff_eq_zero_of_natDegree_lt hm, map_zero]

lemma univSrc_coeff_natDegree (j : J) (i : ι) (h : r i + 1 < (G j i).natDegree) :
    (univSrc (r := r) G j i).coeff (G j i).natDegree = algebraMap C _ (G j i).leadingCoeff := by
  rw [univSrc, srcPoly_coeff_gt _ _ _ h, coeff_map]; rfl

/-- **The forgetful map is integral**, provided on each branch some generator has unit leading
coefficient and degree larger than the number of marks. -/
theorem srcMap_isIntegral (hG : ∀ j i, (G j i).coeff 0 = 0)
    (hlead : ∀ i, ∃ j, IsUnit (G j i).leadingCoeff ∧ r i + 1 < (G j i).natDegree) :
    (srcMap (r := r) G).toRingHom.IsIntegral := by
  letI := (srcMap (r := r) G).toRingHom.toAlgebra
  have hP : ∀ i n, (srcMap (r := r) G).toRingHom.IsIntegralElem ((univMark J C r i).coeff n) := by
    intro i n
    obtain ⟨j, hu, hd⟩ := hlead i
    obtain ⟨u, hu⟩ := hu
    let p : (SrcRing J C r)[X] := Polynomial.C (algebraMap C _ (↑u⁻¹ : C)) * univSrc G j i
    have hp : p.Monic := by
      refine monic_of_natDegree_le_of_coeff_eq_one (G j i).natDegree ?_ ?_
      · exact (natDegree_C_mul_le _ _).trans (univSrc_natDegree_le G j i hd)
      · rw [coeff_C_mul, univSrc_coeff_natDegree G j i hd, ← map_mul, ← hu, Units.inv_mul, map_one]
    refine isIntegral_coeff_of_dvd p _ hp (univMark_monic i) ?_ n
    rw [Polynomial.map_mul]
    refine Dvd.dvd.mul_left ?_ _
    exact ⟨_, univ_factor hG j i⟩
  have hα : ∀ j i, (srcMap (r := r) G).toRingHom.IsIntegralElem ((univPt J C r).1.α j i) := by
    intro j i
    have h := coeff_divByMonic_integral (srcMap (r := r) G).toRingHom
      (f := (univSrc (r := r) G j i).map (srcMap G).toRingHom)
      (fun n => by rw [coeff_map]; exact RingHom.isIntegralElem_map _) (hP i) (univMark_monic i) 0
    rwa [univ_factor hG j i, mul_divByMonic_cancel_left _ (univMark_monic i), univCofactor,
      quotPoly_coeff_zero] at h
  exact fun y => cl_generated' (integralSub (srcMap (r := r) G)) hP hα y

/-- **The forgetful map is finite.** -/
theorem srcMap_finite (hG : ∀ j i, (G j i).coeff 0 = 0)
    (hlead : ∀ i, ∃ j, IsUnit (G j i).leadingCoeff ∧ r i + 1 < (G j i).natDegree) :
    (srcMap (r := r) G).toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite (srcMap_isIntegral G hG hlead) ?_
  have h1 : (algebraMap C (ClRing J C r)).FiniteType := by
    have h2 : (algebraMap (MarkRing C r) (ClRing J C r)).FiniteType :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    have h3 : (algebraMap C (MarkRing C r)).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
    exact h2.comp h3
  have h4 : (srcMap (r := r) G).toRingHom.comp (algebraMap C _) = algebraMap C _ :=
    (srcMap (r := r) G).comp_algebraMap
  rw [← h4] at h1
  exact RingHom.FiniteType.of_comp_finiteType h1

end
end McKay
