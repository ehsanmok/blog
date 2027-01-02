import McKayModuli.Incidence
import McKayModuli.FieldCase

/-!
# The relative fibre of the marked closure

Fix a ring `B` and a `B`-valued source whose `j`-th generator restricts to `a_{ji} X^(pᵢ+wᵢ)` on branch
`i`, with unimodular columns `(a_{ji})_j`.  Base change of the marked closure along this source is the
coupled algebra `T_B/(I₂(aᵢ,aₗ) θᵢθₗ)`.
-/

open Finset Polynomial
open scoped TensorProduct

namespace McKay
noncomputable section
variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]

/-! ### Maps out of the coupled algebra -/
section maps
variable {B : Type*} [CommRing B] {p w : ι → ℕ} {S : Type*} [CommRing S] [Algebra B S]

/-- Universal property of the tensor product of branch algebras. -/
def branchLift (g : ∀ i, FactorAlg B (p i) (w i) →ₐ[B] S) : BranchAlg B p w →ₐ[B] S :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra B ι S).compLinearMap fun i => (g i).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

lemma branchLift_pureT (g : ∀ i, FactorAlg B (p i) (w i) →ₐ[B] S) (y : ∀ i, FactorAlg B (p i) (w i)) :
    branchLift g (pureT y) = ∏ i, g i (y i) := by
  refine (PiTensorProduct.lift.tprod _).trans ?_
  simp

@[simp] lemma branchLift_incl (g : ∀ i, FactorAlg B (p i) (w i) →ₐ[B] S) (i : ι)
    (y : FactorAlg B (p i) (w i)) : branchLift g (incl B p w i y) = g i y := by
  rw [incl_eq, branchLift_pureT, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro l _ hl; rw [Pi.mulSingle_eq_of_ne hl, map_one]
  · simp

lemma branch_hom_ext {f g : BranchAlg B p w →ₐ[B] S}
    (h : ∀ i, f.comp (incl B p w i) = g.comp (incl B p w i)) : f = g :=
  PiTensorProduct.algHom_ext (A := fun i => FactorAlg B (p i) (w i)) h

variable (a : J → ι → B)

/-- Generators of the coupled algebra: the coefficients of the `i`-th universal factor. -/
def cgen (i : ι) (k : Fin (p i)) : CoupledAlg a p w :=
  Ideal.Quotient.mk _ (incl B p w i (gen B (p i) (w i) k))

lemma coupled_hom_ext {f g : CoupledAlg a p w →ₐ[B] S} (h : ∀ i k, f (cgen a i k) = g (cgen a i k)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (branch_hom_ext fun i => factorAlg_hom_ext fun k => h i k)

variable {a}

lemma factorLift_hTop {p w : ℕ} (c : Fin p → S) (hc) :
    factorLift (B := B) (w := w) c hc (hTop B p w) = hseq (seqOf c) w := by
  rw [hTop, ← hseq_gen]
  have h := map_hseq ((factorLift (B := B) (w := w) c hc) : FactorAlg B p w →+* S)
    (a := seqOf (gen B p w)) rfl w
  refine h.trans ?_
  congr 1
  funext n
  rcases n with _ | n
  · simp
  · by_cases h : n < p <;> simp [seqOf, h]

/-- Maps out of the coupled algebra from monic factors satisfying the coupling relations. -/
def coupledLift (c : ∀ i, Fin (p i) → S) (hc : ∀ i n, w i < n → hseq (seqOf (c i)) n = 0)
    (h : ∀ j k i l, i ≠ l → algebraMap B S (a j i * a k l - a j l * a k i) *
      (hseq (seqOf (c i)) (w i) * hseq (seqOf (c l)) (w l)) = 0) : CoupledAlg a p w →ₐ[B] S :=
  Ideal.Quotient.liftₐ _ (branchLift fun i => factorLift (c i) (hc i)) (by
    intro x hx
    have : couplingIdeal p w a ≤ RingHom.ker (branchLift fun i => factorLift (B := B) (c i) (hc i)).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, k, i, l, hil, rfl⟩
      change branchLift _ _ = 0
      rw [map_smul, map_mul, theta, theta, branchLift_incl, branchLift_incl, factorLift_hTop,
        factorLift_hTop, Algebra.smul_def]
      exact h j k i l hil
    exact this hx)

@[simp] lemma coupledLift_cgen (c : ∀ i, Fin (p i) → S) (hc) (h) (i : ι) (k : Fin (p i)) :
    coupledLift (B := B) (a := a) (w := w) c hc h (cgen a i k) = c i k := by
  change branchLift _ (incl B p w i (gen B (p i) (w i) k)) = _
  rw [branchLift_incl, factorLift_gen]

lemma seqOf_cgen (i : ι) (n : ℕ) : seqOf (cgen (p := p) (w := w) a i) n =
    Ideal.Quotient.mk (couplingIdeal p w a) (incl B p w i (seqOf (gen B (p i) (w i)) n)) := by
  rcases n with _ | n
  · simp
  · by_cases h : n < p i <;> simp [seqOf, h, cgen]

lemma hseq_cgen (i : ι) (n : ℕ) : hseq (seqOf (cgen (p := p) (w := w) a i)) n =
    Ideal.Quotient.mk (couplingIdeal p w a) (incl B p w i
      (Ideal.Quotient.mk (boxIdeal B (p i) (w i)) (hseq (univA B) n))) := by
  rw [← hseq_gen]
  have h := map_hseq ((Ideal.Quotient.mk (couplingIdeal p w a)).comp (incl B p w i).toRingHom)
    (a := seqOf (gen B (p i) (w i))) rfl n
  refine Eq.trans ?_ h.symm
  congr 1; funext m; exact seqOf_cgen i m

lemma hseq_cgen_zero (i : ι) (n : ℕ) (hn : w i < n) :
    hseq (seqOf (cgen (p := p) (w := w) a i)) n = 0 := by
  rw [hseq_cgen, Ideal.Quotient.eq_zero_iff_mem.mpr (h_mem_boxIdeal hn), map_zero, map_zero]

lemma cgen_coupling (j k : J) (i l : ι) :
    algebraMap B (CoupledAlg a p w) (a j i * a k l - a j l * a k i) *
      (hseq (seqOf (cgen a i)) (w i) * hseq (seqOf (cgen a l)) (w l)) = 0 := by
  by_cases h : i = l
  · subst h; rw [sub_self, map_zero, zero_mul]
  · rw [hseq_cgen, hseq_cgen, ← map_mul, ← Algebra.smul_def]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, k, i, l, h, rfl⟩)

end maps

/-! ### Divisibility by a mark polynomial -/
section dvd
variable {S : Type*} [CommRing S] {n w : ℕ}

lemma mark_dvd_iff (c : Fin (n + 1) → S) :
    markPoly (Fin.init c) (c (Fin.last n)) ∣ X ^ (n + 1 + w) ↔ ∀ m, w < m → hseq (seqOf c) m = 0 := by
  rw [markPoly, Fin.snoc_init_self]
  exact polyOf_dvd_X_pow_iff rfl (seqOf_gt _)

lemma quot_const (c : Fin (n + 1) → S) (hc : ∀ m, w < m → hseq (seqOf c) m = 0) (u : S) :
    ((Polynomial.C u * X ^ (n + 1 + w)) /ₘ markPoly (Fin.init c) (c (Fin.last n))).coeff 0 =
      u * hseq (seqOf c) w := by
  have h := polyOf_mul_hseq (a := seqOf c) rfl (seqOf_gt _) hc
  have e : markPoly (Fin.init c) (c (Fin.last n)) = polyOf (seqOf c) (n + 1) := by
    rw [markPoly, Fin.snoc_init_self]
  rw [e, ← h, mul_left_comm, mul_divByMonic_cancel_left _ (polyOf_monic rfl _), coeff_C_mul,
    polyOf_coeff_zero]
end dvd

/-! ### The fibre -/
section fibre
variable {C : Type*} [CommRing C] {r w : ι → ℕ} {G : J → ι → C[X]}
variable {B : Type*} [CommRing B] [Algebra C B] {a : J → ι → B}

/-- A `B`-valued source whose restricted generators are exactly `a_{ji} X^(rᵢ+1+wᵢ)`, with unimodular
leading columns. -/
structure PunctualSource (r w : ι → ℕ) (G : J → ι → C[X]) (a : J → ι → B) where
  s : SrcRing J C r →ₐ[C] B
  restrict : ∀ j i, (univSrc G j i).map s.toRingHom = Polynomial.C (a j i) * X ^ (r i + 1 + w i)
  unimodular : ∀ i, ∃ u : J → B, ∑ j, u j * a j i = 1

variable [Nonempty ι] (hG : ∀ j i, (G j i).coeff 0 = 0) (σ : PunctualSource r w G a)
variable {S : Type*} [CommRing S] [Algebra C S] [Algebra B S] [IsScalarTower C B S]

/-- A point of the closure over the given source. -/
def OverSource (σ : PunctualSource r w G a) (φ : ClRing J C r →ₐ[C] S) : Prop :=
  φ.comp (srcMap G) = (IsScalarTower.toAlgHom C B S).comp σ.s

/-- All mark coefficients of a point of the closure. -/
def markOf (φ : ClRing J C r →ₐ[C] S) (i : ι) : Fin (r i + 1) → S :=
  Fin.snoc (fun k => φ ((univPt J C r).1.e i k)) (φ ((univPt J C r).1.x i))

include hG in
lemma over_eq (φ : ClRing J C r →ₐ[C] S) (hφ : OverSource σ φ) (j : J) (i : ι) :
    Polynomial.C (algebraMap B S (a j i)) * X ^ (r i + 1 + w i) =
      markPoly (Fin.init (markOf φ i)) (markOf φ i (Fin.last _)) *
        quotPoly (markPoly (Fin.init (markOf φ i)) (markOf φ i (Fin.last _)))
          ((G j i).map (algebraMap C S)) (φ ((univPt J C r).1.α j i)) := by
  have h1 := congrArg (Polynomial.map φ.toRingHom) (map_univSrc G hG j i)
  rw [Polynomial.map_map, Polynomial.map_mul, map_markPoly,
    map_quotPoly _ (markPoly_monic _ _), map_markPoly, Polynomial.map_map] at h1
  have h2 : φ.toRingHom.comp (srcMap G).toRingHom = (algebraMap B S).comp σ.s.toRingHom :=
    congrArg AlgHom.toRingHom hφ
  have h3 : φ.toRingHom.comp (algebraMap C (ClRing J C r)) = algebraMap C S := φ.comp_algebraMap
  rw [h2, ← Polynomial.map_map, σ.restrict j i, h3] at h1
  simpa [markOf] using h1

include hG in
lemma over_hseq (φ : ClRing J C r →ₐ[C] S) (hφ : OverSource σ φ) (i : ι) :
    ∀ n, w i < n → hseq (seqOf (markOf φ i)) n = 0 := by
  rw [← mark_dvd_iff]
  obtain ⟨u, hu⟩ := σ.unimodular i
  have : (X ^ (r i + 1 + w i) : S[X]) = ∑ j, Polynomial.C (algebraMap B S (u j)) *
      (Polynomial.C (algebraMap B S (a j i)) * X ^ (r i + 1 + w i)) := by
    simp_rw [← mul_assoc, ← C_mul, ← map_mul]
    rw [← Finset.sum_mul, ← map_sum, ← map_sum, hu, map_one, map_one, one_mul]
  rw [this]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ⟨_, over_eq hG σ φ hφ j i⟩ _

include hG in
/-- On the fibre the quotient constants are `a_{ji} h_{wᵢ}`. -/
lemma over_alpha (φ : ClRing J C r →ₐ[C] S) (hφ : OverSource σ φ) (j : J) (i : ι) :
    φ ((univPt J C r).1.α j i) = algebraMap B S (a j i) * hseq (seqOf (markOf φ i)) (w i) := by
  rw [← quot_const _ (over_hseq hG σ φ hφ i), over_eq hG σ φ hφ j i,
    mul_divByMonic_cancel_left _ (markPoly_monic _ _), quotPoly_coeff_zero]

/-- From a point of the closure over the source to a point of the coupled algebra. -/
def fibreTo (φ : ClRing J C r →ₐ[C] S) (hφ : OverSource σ φ) :
    CoupledAlg a (fun i => r i + 1) w →ₐ[B] S :=
  coupledLift (markOf φ) (over_hseq hG σ φ hφ) (by
    intro j k i l _
    have h := congrArg φ ((univPt J C r).2 j k i l)
    rw [map_mul, map_mul, over_alpha hG σ φ hφ, over_alpha hG σ φ hφ, over_alpha hG σ φ hφ,
      over_alpha hG σ φ hφ] at h
    rw [map_sub, map_mul, map_mul]
    linear_combination h)

lemma fibreTo_cgen (φ : ClRing J C r →ₐ[C] S) (hφ : OverSource σ φ) (i : ι) (k : Fin (r i + 1)) :
    fibreTo hG σ φ hφ (cgen a i k) = markOf φ i k := coupledLift_cgen _ _ _ _ _

lemma map_hseq_cgen (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) (i : ι) (n : ℕ) :
    hseq (seqOf fun k => ψ (cgen a i k)) n = ψ (hseq (seqOf (cgen a i)) n) := by
  have h := map_hseq (ψ : CoupledAlg a (fun i => r i + 1) w →+* S) (a := seqOf (cgen a i)) rfl n
  refine Eq.trans ?_ h.symm
  congr 1
  funext n
  rcases n with _ | n
  · simp
  · by_cases h : n < r i + 1 <;> simp [seqOf, h]

lemma restrict_map (j : J) (i : ι) :
    srcPoly (algebraMap B S (σ.s (MvPolynomial.X (Sum.inl j))))
      (fun k => algebraMap B S (σ.s (MvPolynomial.X (Sum.inr ⟨i, j, k⟩))))
      ((G j i).map (algebraMap C S)) =
    Polynomial.C (algebraMap B S (a j i)) * X ^ (r i + 1 + w i) := by
  have h := congrArg (Polynomial.map (algebraMap B S)) (σ.restrict j i)
  rw [univSrc, map_srcPoly, map_srcPoly, Polynomial.map_map, Polynomial.map_map] at h
  have h3 : ((algebraMap B S).comp σ.s.toRingHom).comp (algebraMap C (SrcRing J C r)) =
      algebraMap C S := by
    rw [RingHom.comp_assoc, show σ.s.toRingHom.comp (algebraMap C (SrcRing J C r)) = algebraMap C B from
      σ.s.comp_algebraMap, ← IsScalarTower.algebraMap_eq]
  rw [h3] at h
  simpa using h

/-- The incidence point attached to a point of the coupled algebra. -/
def coupledInc (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) : IncPt r G S where
  t₀ j := algebraMap B S (σ.s (MvPolynomial.X (Sum.inl j)))
  t i j k := algebraMap B S (σ.s (MvPolynomial.X (Sum.inr ⟨i, j, k⟩)))
  e i := Fin.init fun k => ψ (cgen a i k)
  x i := ψ (cgen a i (Fin.last _))
  dvd j i := by
    rw [restrict_map σ j i]
    refine Dvd.dvd.mul_left ?_ _
    refine (mark_dvd_iff fun k => ψ (cgen a i k)).mpr fun n hn => ?_
    rw [map_hseq_cgen, hseq_cgen_zero i n hn, map_zero]

lemma coupledInc_α (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) (j : J) (i : ι) :
    (coupledInc σ ψ).α j i = algebraMap B S (a j i) * ψ (hseq (seqOf (cgen a i)) (w i)) := by
  rw [IncPt.α]
  change (srcPoly (algebraMap B S (σ.s (MvPolynomial.X (Sum.inl j))))
      (fun k => algebraMap B S (σ.s (MvPolynomial.X (Sum.inr ⟨i, j, k⟩))))
      ((G j i).map (algebraMap C S)) /ₘ _).coeff 0 = _
  rw [restrict_map σ j i]
  refine (quot_const (fun k => ψ (cgen a i k)) (fun n hn => ?_) _).trans ?_
  · rw [map_hseq_cgen, hseq_cgen_zero i n hn, map_zero]
  · rw [map_hseq_cgen]

/-- From a point of the coupled algebra to a point of the closure. -/
def fibreFrom (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) : ClRing J C r →ₐ[C] S :=
  clRingEquiv.symm ⟨incEquivRaw hG (coupledInc σ ψ), fun j k i l => by
    change (coupledInc σ ψ).α j i * (coupledInc σ ψ).α k l =
      (coupledInc σ ψ).α j l * (coupledInc σ ψ).α k i
    have h := congrArg ψ (cgen_coupling (a := a) (p := fun i => r i + 1) (w := w) j k i l)
    rw [map_mul, map_mul, map_zero, AlgHom.commutes, map_sub, map_mul, map_mul] at h
    simp only [coupledInc_α]
    linear_combination h⟩

lemma clRingEquiv_apply_fibreFrom (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) :
    (univPt J C r).1.map (fibreFrom hG σ ψ).toRingHom = incEquivRaw hG (coupledInc σ ψ) :=
  congrArg Subtype.val (clRingEquiv.apply_symm_apply _)

lemma map_t₀ (φ : ClRing J C r →+* S) (j : J) :
    φ ((univPt J C r).1.t₀ j) = ((univPt J C r).1.map φ).t₀ j := by
  simp [RawPt.t₀, RawPt.map]

lemma map_t (φ : ClRing J C r →ₐ[C] S) (i : ι) (j : J) (k : Fin (r i + 1)) :
    φ ((univPt J C r).1.t G i j k) = ((univPt J C r).1.map φ.toRingHom).t G i j k := by
  have h3 : φ.toRingHom.comp (algebraMap C (ClRing J C r)) = algebraMap C S := φ.comp_algebraMap
  have : (((univPt J C r).1.map φ.toRingHom).t G i j k) = (Polynomial.map φ.toRingHom
      (markPoly ((univPt J C r).1.e i) ((univPt J C r).1.x i) *
        quotPoly (markPoly ((univPt J C r).1.e i) ((univPt J C r).1.x i))
          ((G j i).map (algebraMap C _)) ((univPt J C r).1.α j i) -
          (G j i).map (algebraMap C _))).coeff (k + 1) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_quotPoly _ (markPoly_monic _ _), map_markPoly,
      Polynomial.map_map, h3]
    rfl
  rw [this, coeff_map]; rfl

lemma fibreFrom_over (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) :
    OverSource σ (fibreFrom hG σ ψ) := by
  have h := clRingEquiv_apply_fibreFrom hG σ ψ
  have h2 := (incEquivRaw hG).symm_apply_apply (coupledInc σ ψ)
  refine MvPolynomial.algHom_ext ?_
  rintro (j | ⟨i, j, k⟩)
  · rw [AlgHom.comp_apply, srcMap, MvPolynomial.aeval_X]
    refine (map_t₀ (fibreFrom hG σ ψ).toRingHom j).trans ?_
    rw [h]
    exact congrFun (congrArg IncPt.t₀ h2) j
  · rw [AlgHom.comp_apply, srcMap, MvPolynomial.aeval_X]
    refine (map_t (G := G) (fibreFrom hG σ ψ) i j k).trans ?_
    rw [h]
    exact congrFun (congrFun (congrFun (congrArg IncPt.t h2) i) j) k

lemma fibreFrom_e (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) (i : ι) (k : Fin (r i)) :
    fibreFrom hG σ ψ ((univPt J C r).1.e i k) = ψ (cgen a i k.castSucc) :=
  congrFun (congrFun (congrArg RawPt.e (clRingEquiv_apply_fibreFrom hG σ ψ)) i) k

lemma fibreFrom_x (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) (i : ι) :
    fibreFrom hG σ ψ ((univPt J C r).1.x i) = ψ (cgen a i (Fin.last _)) :=
  congrFun (congrArg RawPt.x (clRingEquiv_apply_fibreFrom hG σ ψ)) i

lemma markOf_fibreFrom (ψ : CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) (i : ι) :
    markOf (fibreFrom hG σ ψ) i = fun k => ψ (cgen a i k) := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [markOf, fibreFrom_x]
  · simp [markOf, fibreFrom_e]

/-- **The relative fibre, on points.** For every `B`-algebra `S`, the `S`-points of the marked closure
lying over the source `σ` are the `B`-algebra maps `T_B/(I₂(aᵢ,aₗ)θᵢθₗ) → S`. -/
def fibreEquiv : {φ : ClRing J C r →ₐ[C] S // OverSource σ φ} ≃
    (CoupledAlg a (fun i => r i + 1) w →ₐ[B] S) where
  toFun φ := fibreTo hG σ φ.1 φ.2
  invFun ψ := ⟨fibreFrom hG σ ψ, fibreFrom_over hG σ ψ⟩
  left_inv φ := by
    apply Subtype.ext
    have he : ∀ i (k : Fin (r i)), fibreTo hG σ φ.1 φ.2 (cgen a i k.castSucc) =
        φ.1 ((univPt J C r).1.e i k) := fun i k => by
      rw [fibreTo_cgen]; simp [markOf]
    have hx : ∀ i, fibreTo hG σ φ.1 φ.2 (cgen a i (Fin.last _)) = φ.1 ((univPt J C r).1.x i) :=
      fun i => by rw [fibreTo_cgen]; simp [markOf]
    refine cl_hom_ext (fun i k => by rw [fibreFrom_e, he]) (fun i => by rw [fibreFrom_x, hx])
      fun j i => ?_
    rw [over_alpha hG σ _ (fibreFrom_over hG σ _), over_alpha hG σ _ φ.2, markOf_fibreFrom]
    congr 3
    funext k
    rw [fibreTo_cgen]
  right_inv ψ := by
    refine coupled_hom_ext (a := a) fun i k => ?_
    change fibreTo hG σ (fibreFrom hG σ ψ) (fibreFrom_over hG σ ψ) (cgen a i k) = _
    rw [fibreTo_cgen, markOf_fibreFrom]

/-- Naturality of `fibreEquiv` in the test algebra. -/
lemma fibreEquiv_natural {S' : Type*} [CommRing S'] [Algebra C S'] [Algebra B S'] [IsScalarTower C B S']
    (f : S →ₐ[B] S') (φ : {φ : ClRing J C r →ₐ[C] S // OverSource σ φ})
    (φ' : {φ : ClRing J C r →ₐ[C] S' // OverSource σ φ}) (h : ∀ x, φ'.1 x = f (φ.1 x)) :
    fibreEquiv hG σ φ' = f.comp (fibreEquiv hG σ φ) := by
  refine coupled_hom_ext (a := a) fun i k => ?_
  change fibreTo hG σ φ'.1 φ'.2 _ = f (fibreTo hG σ φ.1 φ.2 _)
  rw [fibreTo_cgen, fibreTo_cgen]
  refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [markOf, h]

end fibre

/-- A base change is determined by its points. -/
lemma tensor_of_points {H N B F : Type*} [CommRing H] [CommRing N] [CommRing B] [CommRing F]
    [Algebra H N] [Algebra H B] [Algebra B F] [Algebra H F] [IsScalarTower H B F] (φ : N →ₐ[H] F)
    (ex : ∃ g : F →ₐ[B] B ⊗[H] N, ∀ x, g (φ x) = 1 ⊗ₜ x)
    (un : ∀ f : F →ₐ[B] F, (∀ x, f (φ x) = φ x) → f = AlgHom.id B F) :
    ∃ e : (B ⊗[H] N) ≃ₐ[B] F, ∀ x, e (1 ⊗ₜ x) = φ x := by
  obtain ⟨g, hg⟩ := ex
  let f : B ⊗[H] N →ₐ[B] F := Algebra.TensorProduct.lift (Algebra.ofId B F) φ fun _ _ => Commute.all _ _
  have hf : ∀ b x, f (b ⊗ₜ x) = algebraMap B F b * φ x := fun b x =>
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  refine ⟨AlgEquiv.ofAlgHom f g (un _ fun x => ?_) ?_, fun x => ?_⟩
  · rw [AlgHom.comp_apply, hg, hf, map_one, one_mul]
  · refine Algebra.TensorProduct.ext' fun b x => ?_
    rw [AlgHom.comp_apply, hf, map_mul, AlgHom.commutes, hg, ← Algebra.smul_def, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, AlgHom.id_apply]
  · exact (hf 1 x).trans (by rw [map_one, one_mul])

section tensor
variable {C : Type*} [CommRing C] {r w : ι → ℕ} {G : J → ι → C[X]} [Nonempty ι]
variable {B : Type*} [CommRing B] [Algebra C B] {a : J → ι → B}

/-- The closure as an algebra over the source chart, through the forgetful map. -/
def ClOverSrc (_G : J → ι → C[X]) (r : ι → ℕ) : Type _ := ClRing J C r
instance : CommRing (ClOverSrc G r) := inferInstanceAs (CommRing (ClRing J C r))
instance : Algebra (SrcRing J C r) (ClOverSrc G r) := (srcMap (r := r) G).toRingHom.toAlgebra

/-- **The relative fibre, as an algebra.** The base change of the marked closure along the source `σ`
is the coupled algebra `T_B/(I₂(aᵢ,aₗ)θᵢθₗ)`. -/
theorem fibre_tensor (hG : ∀ j i, (G j i).coeff 0 = 0) (σ : PunctualSource r w G a)
    [Algebra (SrcRing J C r) B] (hB : algebraMap (SrcRing J C r) B = σ.s.toRingHom) :
    Nonempty ((B ⊗[SrcRing J C r] ClOverSrc G r) ≃ₐ[B] CoupledAlg a (fun i => r i + 1) w) := by
  let F := CoupledAlg a (fun i => r i + 1) w
  letI : Algebra C F := ((algebraMap B F).comp (algebraMap C B)).toAlgebra
  haveI : IsScalarTower C B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (SrcRing J C r) F := ((algebraMap B F).comp (algebraMap (SrcRing J C r) B)).toAlgebra
  haveI : IsScalarTower (SrcRing J C r) B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T := B ⊗[SrcRing J C r] ClOverSrc G r
  letI iT : Algebra C T := ((algebraMap B T).comp (algebraMap C B)).toAlgebra
  haveI : @IsScalarTower C B T _ _ iT.toSMul :=
    @IsScalarTower.of_algebraMap_eq C B T _ _ _ _ _ iT fun _ => rfl
  let φ := (fibreEquiv (S := F) hG σ).symm (AlgHom.id B F)
  let φ' : ClOverSrc G r →ₐ[SrcRing J C r] F :=
    { φ.1.toRingHom with
      commutes' := fun x => by
        refine (DFunLike.congr_fun φ.2 x).trans ?_
        change algebraMap B F (σ.s.toRingHom x) = algebraMap B F (algebraMap (SrcRing J C r) B x)
        rw [hB] }
  have hst : ∀ x, (1 : B) ⊗ₜ[SrcRing J C r] (algebraMap _ (ClOverSrc G r) x) =
      σ.s x ⊗ₜ[SrcRing J C r] 1 := fun x => by
    have := TensorProduct.smul_tmul (R := SrcRing J C r) x (1 : B) (1 : ClOverSrc G r)
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, hB] at this
    exact this.symm
  let κ : ClRing J C r →ₐ[C] T :=
    { (Algebra.TensorProduct.includeRight : ClOverSrc G r →ₐ[SrcRing J C r] T).toRingHom with
      commutes' := fun c => by
        have h := hst (algebraMap C _ c)
        rw [show algebraMap (SrcRing J C r) (ClOverSrc G r) (algebraMap C _ c) =
          algebraMap C (ClRing J C r) c from (srcMap G).commutes c, σ.s.commutes] at h
        exact h }
  have hκ : OverSource σ κ := AlgHom.ext hst
  have ex : ∃ g : F →ₐ[B] T, ∀ x, g (φ' x) = 1 ⊗ₜ x := by
    refine ⟨fibreEquiv hG σ ⟨κ, hκ⟩, fun x => ?_⟩
    let g := fibreEquiv hG σ ⟨κ, hκ⟩
    let gφ : ClRing J C r →ₐ[C] T := (g.restrictScalars C).comp φ.1
    have hgφ : OverSource σ gφ := by
      refine AlgHom.ext fun y => ?_
      have := congrArg g (DFunLike.congr_fun φ.2 y)
      exact this.trans (g.commutes (σ.s y))
    have h1 : fibreEquiv hG σ ⟨gφ, hgφ⟩ = fibreEquiv hG σ ⟨κ, hκ⟩ := by
      rw [fibreEquiv_natural hG σ g φ ⟨gφ, hgφ⟩ fun _ => rfl, Equiv.apply_symm_apply]
      exact AlgHom.comp_id g
    exact congrArg (fun z => z.1 x) ((fibreEquiv hG σ).injective h1)
  have un : ∀ f : F →ₐ[B] F, (∀ x, f (φ' x) = φ' x) → f = AlgHom.id B F := by
    intro f hf
    have h1 := fibreEquiv_natural hG σ f φ φ fun x => (hf x).symm
    rw [Equiv.apply_symm_apply, AlgHom.comp_id] at h1
    exact h1.symm
  obtain ⟨e, -⟩ := tensor_of_points (B := B) φ' ex un
  exact ⟨e⟩
end tensor
end
end McKay
