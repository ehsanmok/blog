import McKayModuli.Socle
import McKayModuli.Fibre
import McKayModuli.Birational

/-!
# Unique geometric point, the explicit family, and non-vacuity of the hypotheses
-/
open Finset Polynomial
namespace McKay
noncomputable section
variable {J ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One geometric point -/
section point
variable {B : Type*} [CommRing B] {p w : ι → ℕ} {S : Type*} [CommRing S] [IsDomain S] [Algebra B S]
  {a : J → ι → B}

/-- Over a domain, every coefficient of a monic factor of `X^(p+w)` vanishes. -/
lemma coeffs_zero {p w : ℕ} (c : Fin p → S) (hc : ∀ n, w < n → hseq (seqOf c) n = 0) (k : Fin p) :
    c k = 0 := by
  have h1 := (polyOf_dvd_X_pow_iff (w := w) (seqOf_zero c) (seqOf_gt c)).mpr hc
  have hm : (polyOf (seqOf c) p).Monic := polyOf_monic (seqOf_zero c) p
  obtain ⟨m, hm', h2⟩ := (dvd_prime_pow prime_X _).mp h1
  have h3 := eq_of_monic_of_associated hm (monic_X_pow m) h2
  have h4 : m = p := by
    have := congrArg natDegree h3
    rw [polyOf_natDegree (seqOf_zero c), natDegree_X_pow] at this
    exact this.symm
  have h5 := polyOf_coeff (seqOf c) (p := p) (k := k + 1) (by lia)
  rw [seqOf_succ, h3, h4, coeff_X_pow, ite_eq_right (by lia)] at h5
  exact h5.symm

variable [Fintype J] [DecidableEq J] in
/-- **One geometric point**: any two points of the fibre with values in a domain agree. -/
theorem coupled_point_unique (f g : CoupledAlg a p w →ₐ[B] S) : f = g := by
  have key : ∀ f : CoupledAlg a p w →ₐ[B] S, ∀ i k, f (cgen a i k) = 0 := by
    intro f i k
    refine coeffs_zero (w := w i) (fun k => f (cgen a i k)) (fun n hn => ?_) k
    have h := map_hseq (f : CoupledAlg a p w →+* S) (a := seqOf (cgen a i)) rfl n
    rw [hseq_cgen_zero i n hn, map_zero] at h
    rw [h]
    congr 1
    funext m
    rcases m with _ | m
    · simp
    · by_cases h : m < p i <;> simp [seqOf, h]
  exact coupled_hom_ext a fun i k => by rw [key f, key g]
end point

/-! ### The number of socle generators as a number of proportionality classes -/
section blocks
variable {k : Type*} [Field k] (a : J → ι → k)

/-- Proportionality of leading columns. -/
def propSetoid (ha : ∀ i, ∃ j, a j i ≠ 0) : Setoid ι where
  r i l := ∀ j m, a j i * a m l = a j l * a m i
  iseqv :=
    { refl := fun _ _ _ => rfl
      symm := fun h j m => by rw [h j m]
      trans := fun {x y z} h1 h2 j m => by
        obtain ⟨n, hn⟩ := ha y
        have e1 := h1 j n
        have e2 := h1 m n
        have e3 := h2 j n
        have e4 := h2 m n
        refine mul_right_cancel₀ (mul_ne_zero hn hn) ?_
        calc a j x * a m z * (a n y * a n y) = (a j x * a n y) * (a m z * a n y) := by ring
          _ = (a j y * a n x) * (a m y * a n z) := by rw [e1, ← e4]
          _ = (a j y * a n z) * (a m y * a n x) := by ring
          _ = (a j z * a n y) * (a m x * a n y) := by rw [e3, ← e2]
          _ = a j z * a m x * (a n y * a n y) := by ring }

/-- **Socle count**: one dimension for each block of proportional leading columns. -/
theorem finrank_socle_blocks {p w : ι → ℕ} (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) [Nonempty ι]
    (ha : ∀ i, ∃ j, a j i ≠ 0) :
    Module.finrank k (coupledSocle p w a) = Nat.card (Quotient (propSetoid a ha)) := by
  classical
  rw [finrank_socle a hp hw, ← Nat.card_eq_fintype_card]
  symm
  let F : Quotient (propSetoid a ha) → Finset ι := fun q => univ.filter fun i => Quotient.mk _ i = q
  have hmem : ∀ q i, i ∈ F q ↔ Quotient.mk (propSetoid a ha) i = q := fun q i => by simp [F]
  have hF : ∀ q, MaxProp a (F q) := by
    intro q
    constructor
    · intro i hi l hl
      exact Quotient.exact (((hmem q i).mp hi).trans ((hmem q l).mp hl).symm)
    · intro i hi h
      obtain ⟨l, rfl⟩ := Quotient.exists_rep q
      refine hi ((hmem _ i).mpr (Quotient.sound ?_))
      exact h i (mem_insert_self _ _) l (mem_insert_of_mem ((hmem _ l).mpr rfl))
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨F q, hF q⟩) ⟨?_, ?_⟩)
  · intro q q' h
    obtain ⟨l, rfl⟩ := Quotient.exists_rep q
    have h1 : l ∈ F (Quotient.mk _ l) := (hmem _ l).mpr rfl
    have h2 : F (Quotient.mk _ l) = F q' := congrArg Subtype.val h
    rw [h2] at h1
    exact (hmem _ l).mp h1
  · rintro ⟨G, hG, hG'⟩
    have hne : G.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      obtain ⟨i⟩ := ‹Nonempty ι›
      refine hG' i (Finset.notMem_empty i) ?_
      intro n hn m hm
      simp only [insert_empty_eq, Finset.mem_singleton] at hn hm
      subst hn; subst hm; exact fun _ _ => rfl
    obtain ⟨l, hl⟩ := hne
    refine ⟨Quotient.mk _ l, Subtype.ext (Finset.ext fun i => ?_)⟩
    rw [hmem]
    constructor
    · intro h
      by_contra hi
      refine hG' i hi fun n hn m hm => ?_
      have hq : ∀ n ∈ insert i G, Quotient.mk (propSetoid a ha) n = Quotient.mk _ l := by
        intro n hn
        rcases mem_insert.mp hn with rfl | hn
        · exact h
        · exact Quotient.sound (hG n hn l hl)
      exact Quotient.exact ((hq n hn).trans (hq m hm).symm)
    · intro hi; exact Quotient.sound (hG i hi l hl)
end blocks

/-! ### The explicit family -/
/-- Leading matrix `(1,1), (0,t₁), …, (0,t_e)` of the explicit family. -/
def famMatrix {B : Type*} [CommRing B] {e : ℕ} (t : Fin e → B) : Fin (e + 1) → Fin 2 → B :=
  Fin.cons ![1, 1] fun j => ![0, t j]

/-- Its minor ideal is `(t₁, …, t_e)`. -/
theorem minorIdeal_fam {B : Type*} [CommRing B] {e : ℕ} (t : Fin e → B) :
    minorIdeal (famMatrix t) univ = Ideal.span (Set.range t) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, k, i, -, l, -, rfl⟩
    have ht : ∀ j, t j ∈ Ideal.span (Set.range t) := fun j => Ideal.subset_span ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      fin_cases i <;> fin_cases l <;> simp [famMatrix, ht]
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨0, j.succ, 0, mem_univ _, 1, mem_univ _, by simp [famMatrix]⟩

/-! ### The hypotheses are satisfiable -/
section nonvacuous
variable (K : Type*) [Field K]

/-- Two generators, both restricting to `X³` on each of two branches, one mark each. -/
def exG : Fin 2 → Fin 2 → K[X] := fun _ _ => X ^ 3

/-- The normalization theorem applies to this source. -/
example : IsIntegralClosure (ClRing (Fin 2) K (fun _ : Fin 2 => 0))
    (srcMap (r := fun _ : Fin 2 => 0) (exG K)).range
    (FractionRing (ClRing (Fin 2) K (fun _ : Fin 2 => 0))) :=
  (closure_is_normalization (r := fun _ : Fin 2 => 0) (G := exG K) (by simp)
    (fun _ _ => by simp [exG]) (fun _ => ⟨0, by simp [exG], by simp [exG]⟩)).2.1

/-- A punctual source over `K` for the relative fibre theorem. -/
def exSource : PunctualSource (B := K) (fun _ : Fin 2 => 0) (fun _ => 2) (exG K) (fun _ _ => 1) where
  s := MvPolynomial.aeval fun _ => 0
  restrict j i := by
    simp [univSrc, srcPoly, exG]
  unimodular i := ⟨fun j => if j = 0 then 1 else 0, by simp⟩
end nonvacuous
end
end McKay
