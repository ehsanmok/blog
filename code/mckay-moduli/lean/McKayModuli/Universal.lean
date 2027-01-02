import McKayModuli.Factor

/-!
# What the factorization algebra represents

A monic polynomial `P = ∑_{k ≤ p} a_k X^(p-k)` divides `X^(p+w)` iff `h_n(a) = 0` for all `n > w`,
and then the cofactor is `∑_{k ≤ w} h_k X^(w-k)`, with constant coefficient `h_w`.
Hence `B`-algebra maps `R_{p,p+w} → S` are the degree-`p` monic factors of `X^(p+w)` over `S`.
-/

open Finset Polynomial

namespace McKay
section
variable {A A' : Type*} [CommRing A] [CommRing A']

/-- `∑_{k ≤ p} a_k X^(p-k)`. -/
noncomputable def polyOf (a : ℕ → A) (p : ℕ) : A[X] := ∑ k ∈ range (p + 1), C (a k) * X ^ (p - k)

lemma polyOf_coeff (a : ℕ → A) {p k : ℕ} (hk : k ≤ p) : (polyOf a p).coeff (p - k) = a k := by
  rw [polyOf, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro l hl hlk
    rw [mem_range] at hl
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by lia), mul_zero]
  · intro h; exact absurd (mem_range.mpr (by lia)) h

lemma polyOf_coeff_zero (a : ℕ → A) (p : ℕ) : (polyOf a p).coeff 0 = a p := by
  simpa using polyOf_coeff a (le_refl p)

lemma polyOf_coeff_gt (a : ℕ → A) {p n : ℕ} (hn : p < n) : (polyOf a p).coeff n = 0 := by
  rw [polyOf, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ => by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by lia), mul_zero]

lemma polyOf_natDegree_le (a : ℕ → A) (p : ℕ) : (polyOf a p).natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn => polyOf_coeff_gt a hn

lemma polyOf_monic {a : ℕ → A} (h0 : a 0 = 1) (p : ℕ) : (polyOf a p).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one p (polyOf_natDegree_le a p) (by
    simpa [h0] using polyOf_coeff a (Nat.zero_le p))

lemma polyOf_natDegree [Nontrivial A] {a : ℕ → A} (h0 : a 0 = 1) (p : ℕ) :
    (polyOf a p).natDegree = p :=
  natDegree_eq_of_le_of_coeff_ne_zero (polyOf_natDegree_le a p) (by
    have := polyOf_coeff a (Nat.zero_le p)
    rw [Nat.sub_zero, h0] at this
    rw [this]; exact one_ne_zero)

lemma map_polyOf (f : A →+* A') (a : ℕ → A) (p : ℕ) :
    (polyOf a p).map f = polyOf (fun n => f (a n)) p := by
  simp [polyOf, Polynomial.map_sum]

/-- Any polynomial of degree `≤ w` is `polyOf` of its reversed coefficients. -/
lemma eq_polyOf {Q : A[X]} {w : ℕ} (hQ : Q.natDegree ≤ w) :
    Q = polyOf (fun k => if k ≤ w then Q.coeff (w - k) else 0) w := by
  ext n
  rcases le_or_gt n w with h | h
  · have := polyOf_coeff (fun k => if k ≤ w then Q.coeff (w - k) else 0) (Nat.sub_le w n)
    rw [show w - (w - n) = n by lia] at this
    rw [this]; simp
  · rw [polyOf_coeff_gt _ h, coeff_eq_zero_of_natDegree_lt (by lia)]

lemma polyOf_mul_coeff {a b : ℕ → A} {p w : ℕ} (ha : ∀ k, p < k → a k = 0)
    (hb : ∀ k, w < k → b k = 0) {n : ℕ} (hn : n ≤ p + w) :
    (polyOf a p * polyOf b w).coeff (p + w - n) = ∑ x ∈ antidiagonal n, a x.1 * b x.2 := by
  rw [polyOf, polyOf, Finset.sum_mul_sum, finsetSum_coeff]
  simp_rw [finsetSum_coeff]
  have : ∀ k ∈ range (p + 1), ∀ l ∈ range (w + 1),
      (C (a k) * X ^ (p - k) * (C (b l) * X ^ (w - l))).coeff (p + w - n) =
      if k + l = n then a k * b l else 0 := by
    intro k hk l hl
    rw [mem_range] at hk hl
    rw [show C (a k) * X ^ (p - k) * (C (b l) * X ^ (w - l)) =
      C (a k * b l) * X ^ ((p - k) + (w - l)) by rw [C_mul, pow_add]; ring, coeff_C_mul, coeff_X_pow]
    by_cases h : k + l = n
    · rw [ite_eq_left h, ite_eq_left (by lia), mul_one]
    · rw [ite_eq_right h, ite_eq_right (by lia), mul_zero]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl (this k hk), ← Finset.sum_product',
    ← Finset.sum_filter]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
  · intro x hx
    rw [mem_filter] at hx
    exact HasAntidiagonal.mem_antidiagonal.mpr hx.2
  · intro x hx
    rw [mem_sdiff, HasAntidiagonal.mem_antidiagonal, mem_filter, mem_product, mem_range, mem_range] at hx
    by_cases h1 : x.1 < p + 1
    · rw [hb x.2 (by by_contra h; exact hx.2 ⟨⟨h1, by lia⟩, hx.1⟩), mul_zero]
    · rw [ha x.1 (by lia), zero_mul]

lemma hseq_eq_zero_of_mul {a b : ℕ → A} (h0 : a 0 = 1) {p w : ℕ} (ha : ∀ k, p < k → a k = 0)
    (hb : ∀ k, w < k → b k = 0) (h : polyOf a p * polyOf b w = X ^ (p + w)) : b = hseq a := by
  refine hseq_unique h0 ?_
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases le_or_gt n (p + w) with hn | hn
  · rw [← polyOf_mul_coeff ha hb hn, h, coeff_X_pow]
    by_cases h0 : n = 0
    · simp [h0]
    · rw [ite_eq_right (by lia), ite_eq_right h0]
  · rw [ite_eq_right (by lia)]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_or_ge p x.1 with h | h
    · rw [ha _ h, zero_mul]
    · rw [hb _ (by lia), mul_zero]

lemma polyOf_mul_hseq {a : ℕ → A} (h0 : a 0 = 1) {p w : ℕ} (ha : ∀ k, p < k → a k = 0)
    (hh : ∀ n, w < n → hseq a n = 0) : polyOf a p * polyOf (hseq a) w = X ^ (p + w) := by
  ext m
  rcases le_or_gt m (p + w) with hm | hm
  · have := polyOf_mul_coeff ha hh (Nat.sub_le (p + w) m)
    rw [show p + w - (p + w - m) = m by lia] at this
    rw [this, hseq_conv h0, coeff_X_pow]
    by_cases h : m = p + w
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by lia)]
  · rw [coeff_X_pow, ite_eq_right (by lia)]
    refine coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt ?_)
    have h1 := polyOf_natDegree_le a p
    have h2 := polyOf_natDegree_le (hseq a) w
    lia

/-- **Divisibility of a power of `X` by a monic polynomial.** -/
theorem polyOf_dvd_X_pow_iff {a : ℕ → A} (h0 : a 0 = 1) {p w : ℕ} (ha : ∀ k, p < k → a k = 0) :
    polyOf a p ∣ X ^ (p + w) ↔ ∀ n, w < n → hseq a n = 0 := by
  constructor
  · rintro ⟨Q, hQ⟩ n hn
    have hdeg : Q.natDegree ≤ w := by
      rcases subsingleton_or_nontrivial A with _ | _
      · rw [Subsingleton.elim Q 0]; simp
      have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact (monic_X_pow _).ne_zero hQ
      have := (polyOf_monic h0 p).natDegree_mul' hQ0
      rw [← hQ, natDegree_X_pow, polyOf_natDegree h0] at this
      lia
    rw [eq_polyOf hdeg] at hQ
    have := hseq_eq_zero_of_mul h0 ha (fun k hk => ite_eq_right (by lia)) hQ.symm
    rw [← this]; exact ite_eq_right (by lia)
  · intro h
    exact ⟨_, (polyOf_mul_hseq h0 ha h).symm⟩

/-- `1, a₀, …, a_{p-1}, 0, 0, …`. -/
def seqOf {p : ℕ} (a : Fin p → A) : ℕ → A
  | 0 => 1
  | k + 1 => if h : k < p then a ⟨k, h⟩ else 0

@[simp] lemma seqOf_zero {p : ℕ} (a : Fin p → A) : seqOf a 0 = 1 := rfl
lemma seqOf_gt {p : ℕ} (a : Fin p → A) (k : ℕ) (hk : p < k) : seqOf a k = 0 := by
  rcases k with _ | k
  · lia
  · exact dite_eq_right (by lia)
lemma seqOf_succ {p : ℕ} (a : Fin p → A) (k : Fin p) : seqOf a (k + 1) = a k := by
  simp [seqOf]
end

section universal
variable (B : Type*) [CommRing B] (p w : ℕ) {S : Type*} [CommRing S] [Algebra B S]

/-- The universal coefficient `a_{k+1}` in `R_{p,p+w}`. -/
noncomputable def gen (k : Fin p) : FactorAlg B p w := Ideal.Quotient.mk _ (MvPolynomial.X (k + 1))

lemma mk_univA (n : ℕ) :
    (Ideal.Quotient.mk (boxIdeal B p w) (univA B n)) = seqOf (gen B p w) n := by
  rcases n with _ | n
  · simp
  · by_cases h : n < p
    · simp [seqOf, h, gen, univA]
    · rw [seqOf_gt _ _ (by lia), Ideal.Quotient.eq_zero_iff_mem]
      exact a_mem_boxIdeal (by lia)

variable {B p w}

lemma hseq_gen (n : ℕ) :
    hseq (seqOf (gen B p w)) n = Ideal.Quotient.mk (boxIdeal B p w) (hseq (univA B) n) := by
  rw [map_hseq _ (univA_zero B)]
  congr 1; funext n; exact (mk_univA B p w n).symm

/-- The algebra map out of `R_{p,p+w}` given by a monic factor. -/
noncomputable def factorLift (a : Fin p → S) (ha : ∀ n, w < n → hseq (seqOf a) n = 0) :
    FactorAlg B p w →ₐ[B] S :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun n => if n = 0 then 0 else seqOf a n) (by
    have hu : ∀ n, (MvPolynomial.aeval (R := B) fun n => if n = 0 then 0 else seqOf a n)
        (univA B n) = seqOf a n := by
      intro n
      rcases n with _ | n
      · simp
      · simp [univA]
    intro x hx
    have : boxIdeal B p w ≤ RingHom.ker
        (MvPolynomial.aeval (R := B) fun n => if n = 0 then 0 else seqOf a n).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro x ((⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩) | rfl)
      · exact (hu i).trans (seqOf_gt a i hi)
      · have := map_hseq (MvPolynomial.aeval (R := B) fun n => if n = 0 then 0 else
          seqOf a n).toRingHom (univA_zero B) n
        refine this.trans ?_
        refine Eq.trans ?_ (ha n hn)
        congr 1; funext n; exact hu n
      · simp
    exact this hx)

@[simp] lemma factorLift_gen (a : Fin p → S) (ha) (k : Fin p) :
    factorLift (B := B) (w := w) a ha (gen B p w k) = a k := by
  change (MvPolynomial.aeval (R := B) fun n => if n = 0 then 0 else seqOf a n)
    (MvPolynomial.X ((k : ℕ) + 1)) = a k
  simp [seqOf_succ]

lemma factorAlg_hom_ext {f g : FactorAlg B p w →ₐ[B] S} (h : ∀ k, f (gen B p w k) = g (gen B p w k)) :
    f = g := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun n => ?_)
  rcases n with _ | n
  · have : Ideal.Quotient.mk (boxIdeal B p w) (MvPolynomial.X 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr X0_mem_boxIdeal
    change f (Ideal.Quotient.mk (boxIdeal B p w) _) = g (Ideal.Quotient.mk (boxIdeal B p w) _)
    rw [this, map_zero, map_zero]
  · have := mk_univA B p w (n + 1)
    change f (Ideal.Quotient.mk (boxIdeal B p w) _) = g (Ideal.Quotient.mk (boxIdeal B p w) _)
    have e : univA B (n + 1) = MvPolynomial.X (n + 1) := by simp [univA]
    rw [← e, this]
    by_cases hn : n < p
    · simpa [seqOf, hn] using h ⟨n, hn⟩
    · rw [seqOf_gt _ _ (by lia), map_zero, map_zero]

/-- **Universal property.** `R_{p,p+w}` represents monic degree-`p` factors of `X^(p+w)`. -/
noncomputable def factorAlgEquiv :
    (FactorAlg B p w →ₐ[B] S) ≃ {a : Fin p → S // polyOf (seqOf a) p ∣ X ^ (p + w)} where
  toFun f := ⟨fun k => f (gen B p w k), by
    rw [polyOf_dvd_X_pow_iff rfl (seqOf_gt _)]
    intro n hn
    have h1 : seqOf (fun k => f (gen B p w k)) = fun n => f (seqOf (gen B p w) n) := by
      funext n
      rcases n with _ | n
      · simp
      · by_cases h : n < p <;> simp [seqOf, h]
    have h2 := map_hseq (f : FactorAlg B p w →+* S) (a := seqOf (gen B p w)) rfl n
    rw [h1]
    refine h2.symm.trans ?_
    rw [hseq_gen, Ideal.Quotient.eq_zero_iff_mem.mpr (h_mem_boxIdeal hn), map_zero]⟩
  invFun a := factorLift a.1 ((polyOf_dvd_X_pow_iff rfl (seqOf_gt _)).mp a.2)
  left_inv f := factorAlg_hom_ext fun k => by simp
  right_inv a := Subtype.ext (funext fun k => by simp)

end universal
end McKay
