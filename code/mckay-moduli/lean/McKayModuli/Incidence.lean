import McKayModuli.Chart

/-!
# The incidence ring, its closure, and the source map

`RawRing` represents the incidence functor of the chart, and `ClRing` is its quotient by the
`∏ Pᵢ(0)`-power torsion, i.e. the coordinate ring of the closure of the locus where no mark lies at
the node.
-/

open Finset Polynomial

namespace McKay
noncomputable section
variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
variable {C : Type*} [CommRing C] (r : ι → ℕ)

/-- Free parameters: the non-constant coefficients of the mark polynomials, over `C`. -/
abbrev MarkRing (C : Type*) [CommRing C] (r : ι → ℕ) : Type _ := MvPolynomial (Σ i, Fin (r i)) C

variable (J C) in
/-- Coordinate ring of the eliminated incidence equations. -/
abbrev RawRing : Type _ := MvPolynomial (RVar J ι) (MarkRing C r) ⧸ rawIdeal J ι (MarkRing C r)

variable (J C) in
/-- Coordinate ring of the marked closure. -/
abbrev ClRing : Type _ := ResRing J ι (MarkRing C r)

variable {r}
variable {S S' : Type*} [CommRing S] [Algebra C S] [CommRing S'] [Algebra C S']

/-- The algebra map given by values of the free coefficients, of `Pᵢ(0)`, and of `αⱼᵢ`. -/
def dataHom (e : ∀ i, Fin (r i) → S) (x : ι → S) (α : J → ι → S) :
    MvPolynomial (RVar J ι) (MarkRing C r) →ₐ[C] S :=
  MvPolynomial.aevalTower (MvPolynomial.aeval fun k : Σ i, Fin (r i) => e k.1 k.2)
    (Sum.elim x fun ji => α ji.1 ji.2)

section
omit [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
variable (e : ∀ i, Fin (r i) → S) (x : ι → S) (α : J → ι → S)
@[simp] lemma dataHom_e (i : ι) (k : Fin (r i)) :
    dataHom (C := C) e x α (MvPolynomial.C (MvPolynomial.X ⟨i, k⟩)) = e i k := by
  simp [dataHom]
@[simp] lemma dataHom_P (i : ι) : dataHom (C := C) e x α (vP J ι _ i) = x i := by
  simp [dataHom, vP]
@[simp] lemma dataHom_A (j : J) (i : ι) : dataHom (C := C) e x α (vA _ j i) = α j i := by
  simp [dataHom, vA]

lemma dataHom_raw (h : ∀ j i l, x i * α j i = x l * α j l) :
    rawIdeal J ι (MarkRing C r) ≤ RingHom.ker (dataHom (C := C) e x α).toRingHom := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j, i, l, rfl⟩
  change dataHom e x α _ = 0
  simp [h j i l]

lemma dataHom_res (h : ∀ j i l, x i * α j i = x l * α j l)
    (h' : ∀ j k i l, α j i * α k l = α j l * α k i) :
    resIdeal J ι (MarkRing C r) ≤ RingHom.ker (dataHom (C := C) e x α).toRingHom := by
  refine sup_le (dataHom_raw e x α h) (Ideal.span_le.mpr ?_)
  rintro _ ⟨j, k, i, l, rfl⟩
  change dataHom e x α _ = 0
  simp [h' j k i l]

/-- Homomorphisms out of the big polynomial ring are determined on `e`, `P`, `α`. -/
lemma big_hom_ext {f g : MvPolynomial (RVar J ι) (MarkRing C r) →ₐ[C] S}
    (he : ∀ i k, f (MvPolynomial.C (MvPolynomial.X ⟨i, k⟩)) = g (MvPolynomial.C (MvPolynomial.X ⟨i, k⟩)))
    (hP : ∀ i, f (vP J ι _ i) = g (vP J ι _ i)) (hA : ∀ j i, f (vA _ j i) = g (vA _ j i)) : f = g := by
  refine AlgHom.toRingHom_injective (MvPolynomial.ringHom_ext' ?_ ?_)
  · refine MvPolynomial.ringHom_ext' ?_ ?_
    · ext c
      change f (algebraMap C _ c) = g (algebraMap C _ c)
      rw [f.commutes, g.commutes]
    · rintro ⟨i, k⟩; exact he i k
  · rintro (i | ⟨j, i⟩)
    · exact hP i
    · exact hA j i
end

/-! ### `RawRing` represents the incidence functor -/

/-- **`RawRing` represents solutions of the residual equations.** -/
def rawRingEquiv : (RawRing J C r →ₐ[C] S) ≃ RawPt r S J where
  toFun φ := ⟨fun i k => φ (Ideal.Quotient.mk _ (MvPolynomial.C (MvPolynomial.X ⟨i, k⟩))),
    fun i => φ (Ideal.Quotient.mk _ (vP J ι _ i)), fun j i => φ (Ideal.Quotient.mk _ (vA _ j i)),
    fun j i l => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨j, i, l, rfl⟩)⟩
  invFun y := Ideal.Quotient.liftₐ _ (dataHom y.e y.x y.α) fun _ h => dataHom_raw _ _ _ y.eq h
  left_inv φ := Ideal.Quotient.algHom_ext _ (big_hom_ext (fun i k => dataHom_e _ _ _ i k)
    (fun i => dataHom_P _ _ _ i) fun j i => dataHom_A _ _ _ j i)
  right_inv y := by
    ext
    · exact dataHom_e _ _ _ _ _
    · exact dataHom_P _ _ _ _
    · exact dataHom_A _ _ _ _ _

/-- **`RawRing` represents the incidence functor of the chart.** -/
def incidenceRepresented [Nonempty ι] (G : J → ι → C[X]) (hG : ∀ j i, (G j i).coeff 0 = 0) :
    (RawRing J C r →ₐ[C] S) ≃ IncPt r G S :=
  rawRingEquiv.trans (incEquivRaw hG).symm

/-- The closure map `RawRing → ClRing`. -/
def closureMap : RawRing J C r →ₐ[MvPolynomial (RVar J ι) (MarkRing C r)] ClRing J C r :=
  Ideal.Quotient.factorₐ _ le_sup_left

/-- **The closure.** `ClRing` is `RawRing` modulo `∏ Pᵢ(0)`-power torsion. -/
theorem closureMap_eq_zero_iff (x : RawRing J C r) :
    closureMap x = 0 ↔ ∃ n : ℕ, Ideal.Quotient.mk _ (prodP J ι (MarkRing C r)) ^ n * x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have : closureMap (Ideal.Quotient.mk (rawIdeal J ι (MarkRing C r)) f) =
    Ideal.Quotient.mk (resIdeal J ι (MarkRing C r)) f := rfl
  rw [this, Ideal.Quotient.eq_zero_iff_mem, mem_resIdeal_iff_saturation]
  simp_rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

lemma closureMap_surjective : Function.Surjective (closureMap (J := J) (C := C) (r := r)) :=
  Ideal.Quotient.factor_surjective le_sup_left

/-! ### Points of the closure -/

/-- Points of the closure: residual points whose quotient constants have vanishing minors. -/
def ClPt (r : ι → ℕ) (S : Type*) [CommRing S] (J : Type*) : Type _ :=
  {y : RawPt r S J // ∀ j k i l, y.α j i * y.α k l = y.α j l * y.α k i}

lemma cl_mk_eq {f g : MvPolynomial (RVar J ι) (MarkRing C r)} (h : f - g ∈ resIdeal J ι _) :
    Ideal.Quotient.mk (resIdeal J ι (MarkRing C r)) f = Ideal.Quotient.mk _ g :=
  Ideal.Quotient.eq.mpr h

/-- The universal point of the closure. -/
def univPt (J C : Type*) [Fintype J] [DecidableEq J] [CommRing C] (r : ι → ℕ) : ClPt r (ClRing J C r) J :=
  ⟨⟨fun i k => Ideal.Quotient.mk _ (MvPolynomial.C (MvPolynomial.X ⟨i, k⟩)),
    fun i => Ideal.Quotient.mk _ (vP J ι _ i), fun j i => Ideal.Quotient.mk _ (vA _ j i),
    fun j i l => by
      rw [← map_mul, ← map_mul]
      exact cl_mk_eq (Ideal.mem_sup_left (Ideal.subset_span ⟨j, i, l, rfl⟩))⟩,
    fun j k i l => by
      rw [← map_mul, ← map_mul]
      exact cl_mk_eq (Ideal.mem_sup_right (Ideal.subset_span ⟨j, k, i, l, rfl⟩))⟩

/-- Functoriality of residual points. -/
def RawPt.map (f : S →+* S') (y : RawPt r S J) : RawPt r S' J :=
  ⟨fun i k => f (y.e i k), fun i => f (y.x i), fun j i => f (y.α j i), fun j i l => by
    rw [← map_mul, ← map_mul, y.eq j i l]⟩

/-- **`ClRing` represents points of the closure.** -/
def clRingEquiv : (ClRing J C r →ₐ[C] S) ≃ ClPt r S J where
  toFun φ := ⟨(univPt J C r).1.map φ.toRingHom, fun j k i l => by
    have := congrArg φ ((univPt J C r).2 j k i l)
    rw [map_mul, map_mul] at this
    exact this⟩
  invFun y := Ideal.Quotient.liftₐ _ (dataHom y.1.e y.1.x y.1.α) fun _ h =>
    dataHom_res _ _ _ y.1.eq y.2 h
  left_inv φ := Ideal.Quotient.algHom_ext _ (big_hom_ext (fun i k => dataHom_e _ _ _ i k)
    (fun i => dataHom_P _ _ _ i) fun j i => dataHom_A _ _ _ j i)
  right_inv y := by
    apply Subtype.ext
    ext
    · exact dataHom_e _ _ _ _ _
    · exact dataHom_P _ _ _ _
    · exact dataHom_A _ _ _ _ _

lemma cl_hom_ext {f g : ClRing J C r →ₐ[C] S} (he : ∀ i k, f ((univPt J C r).1.e i k) = g ((univPt J C r).1.e i k))
    (hx : ∀ i, f ((univPt J C r).1.x i) = g ((univPt J C r).1.x i))
    (hα : ∀ j i, f ((univPt J C r).1.α j i) = g ((univPt J C r).1.α j i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (big_hom_ext he hx hα)

/-! ### The source map -/

/-- Source coordinates: the shared constants `t_{j0}` and the coefficients `t_{jik}`. -/
abbrev SVar (J : Type*) (r : ι → ℕ) := J ⊕ (Σ i, J × Fin (r i + 1))

/-- The chart of sources. -/
abbrev SrcRing (J C : Type*) [CommRing C] (r : ι → ℕ) : Type _ := MvPolynomial (SVar J r) C

/-- **The forgetful map** (marked closure → sources), on coordinate rings. -/
def srcMap [Nonempty ι] (G : J → ι → C[X]) : SrcRing J C r →ₐ[C] ClRing J C r :=
  MvPolynomial.aeval (Sum.elim (univPt J C r).1.t₀ fun x => (univPt J C r).1.t G x.1 x.2.1 x.2.2)

/-- The universal restricted generator. -/
def univSrc (G : J → ι → C[X]) (j : J) (i : ι) : (SrcRing J C r)[X] :=
  srcPoly (MvPolynomial.X (Sum.inl j)) (fun k : Fin (r i + 1) => MvPolynomial.X (Sum.inr ⟨i, j, k⟩))
    ((G j i).map (algebraMap C _))

/-- Over the closure the universal generator factors through the universal mark polynomial. -/
lemma map_univSrc [Nonempty ι] (G : J → ι → C[X]) (hG : ∀ j i, (G j i).coeff 0 = 0) (j : J) (i : ι) :
    (univSrc (r := r) G j i).map (srcMap G).toRingHom =
      markPoly ((univPt J C r).1.e i) ((univPt J C r).1.x i) *
        quotPoly (markPoly ((univPt J C r).1.e i) ((univPt J C r).1.x i))
          ((G j i).map (algebraMap C _)) ((univPt J C r).1.α j i) := by
  rw [← (univPt J C r).1.mul_eq hG j i, univSrc, map_srcPoly, Polynomial.map_map]
  have h1 : (srcMap (r := r) G).toRingHom.comp (algebraMap C _) = algebraMap C _ :=
    (srcMap (r := r) G).comp_algebraMap
  rw [h1]
  congr 1
  · simp [srcMap]
  · funext k; simp [srcMap]

end
end McKay
