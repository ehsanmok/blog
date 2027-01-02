import Mathlib

/-!
# Complete functions, Jacobi–Trudi determinants and the factorization algebra

`P = X^p + a₁ X^(p-1) + ⋯ + a_p` is a monic polynomial, recorded by a sequence `a : ℕ → A` with
`a 0 = 1`.  (In the paper `a k = (-1)^k e_k`.)  `hseq a` is the reciprocal sequence.
-/

open Finset

namespace McKay

section hseq
variable {A A' : Type*} [CommRing A] [CommRing A']

/-- The complete functions: coefficients of the reciprocal of `∑ a k T^k` (when `a 0 = 1`). -/
noncomputable def hseq (a : ℕ → A) (n : ℕ) : A :=
  PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.mk a) 1)

lemma mk_mul_hseq {a : ℕ → A} (h0 : a 0 = 1) :
    PowerSeries.mk a * PowerSeries.mk (hseq a) = 1 := by
  have : PowerSeries.mk (hseq a) = PowerSeries.invOfUnit (PowerSeries.mk a) 1 := by
    ext n; simp [hseq]
  rw [this]
  exact PowerSeries.mul_invOfUnit _ _ (by simp [h0])

lemma hseq_conv {a : ℕ → A} (h0 : a 0 = 1) (n : ℕ) :
    ∑ x ∈ antidiagonal n, a x.1 * hseq a x.2 = if n = 0 then 1 else 0 := by
  have := congrArg (PowerSeries.coeff n) (mk_mul_hseq h0)
  simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one] using this

@[simp] lemma hseq_zero {a : ℕ → A} (h0 : a 0 = 1) : hseq a 0 = 1 := by
  simpa [h0] using hseq_conv h0 0

/-- The recurrence `h_{n+1} = -∑_{k} a_{k+1} h_{n-k}`. -/
lemma hseq_succ {a : ℕ → A} (h0 : a 0 = 1) (n : ℕ) :
    hseq a (n + 1) = -∑ k ∈ range (n + 1), a (k + 1) * hseq a (n - k) := by
  have := hseq_conv h0 (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * hseq a j),
    Finset.sum_range_succ'] at this
  simp only [h0, Nat.add_sub_add_right, one_mul, Nat.sub_zero, Nat.succ_ne_zero, ite_false] at this
  linear_combination this

lemma hseq_unique {a g : ℕ → A} (h0 : a 0 = 1)
    (h : PowerSeries.mk a * PowerSeries.mk g = 1) : g = hseq a := by
  have h1 := mk_mul_hseq h0
  have : PowerSeries.mk g = PowerSeries.mk (hseq a) := by
    calc PowerSeries.mk g = (PowerSeries.mk a * PowerSeries.mk (hseq a)) * PowerSeries.mk g := by
          rw [h1, one_mul]
      _ = (PowerSeries.mk a * PowerSeries.mk g) * PowerSeries.mk (hseq a) := by ring
      _ = _ := by rw [h, one_mul]
  ext n
  simpa using congrArg (PowerSeries.coeff n) this

lemma map_hseq (f : A →+* A') {a : ℕ → A} (h0 : a 0 = 1) (n : ℕ) :
    f (hseq a n) = hseq (fun k => f (a k)) n := by
  have h := congrArg (PowerSeries.map f) (mk_mul_hseq h0)
  rw [map_mul, map_one] at h
  have : (fun n => f (hseq a n)) = hseq (fun k => f (a k)) := by
    apply hseq_unique (by simp [h0])
    convert h using 2 <;> (ext n; simp)
  exact congrFun this n

/-- Complete functions with integer index, zero in negative degree. -/
noncomputable def hz (a : ℕ → A) : ℤ → A
  | Int.ofNat n => hseq a n
  | Int.negSucc _ => 0

@[simp] lemma hz_natCast (a : ℕ → A) (n : ℕ) : hz a (n : ℤ) = hseq a n := rfl

lemma hz_of_neg (a : ℕ → A) {n : ℤ} (hn : n < 0) : hz a n = 0 := by
  cases n with
  | ofNat n => exact absurd hn (by simp)
  | negSucc n => rfl

lemma hz_zero {a : ℕ → A} (h0 : a 0 = 1) : hz a 0 = 1 := hseq_zero h0

lemma map_hz (f : A →+* A') {a : ℕ → A} (h0 : a 0 = 1) (n : ℤ) :
    f (hz a n) = hz (fun k => f (a k)) n := by
  cases n with
  | ofNat n => exact map_hseq f h0 n
  | negSucc n => simp [hz]

/-- The Jacobi–Trudi determinant `det (h_{λ_i - i + j})`. -/
noncomputable def jt (a : ℕ → A) {p : ℕ} (l : Fin p → ℕ) : A :=
  Matrix.det (Matrix.of fun i j : Fin p => hz a ((l i : ℤ) - i + j))

lemma map_jt (f : A →+* A') {a : ℕ → A} (h0 : a 0 = 1) {p : ℕ} (l : Fin p → ℕ) :
    f (jt a l) = jt (fun k => f (a k)) l := by
  rw [jt, RingHom.map_det]
  congr 1
  ext i j
  simp [map_hz f h0]

lemma jt_zero {a : ℕ → A} (h0 : a 0 = 1) (p : ℕ) : jt a (fun _ : Fin p => 0) = 1 := by
  rw [jt, Matrix.det_of_isUpperTriangular]
  · simp [hz_zero h0]
  · intro i j hij
    simp only [Matrix.of_apply]
    apply hz_of_neg
    have : (j : ℕ) < i := hij
    push_cast; lia

/-- First-row expansion when the later entries of the first row vanish modulo an ideal. -/
lemma jt_cons_mod (a : ℕ → A) {p : ℕ} (w : ℕ) (l : Fin p → ℕ) (I : Ideal A)
    (hI : ∀ n, w < n → hseq a n ∈ I) :
    jt a (Fin.cons w l : Fin (p + 1) → ℕ) - hseq a w * jt a l ∈ I := by
  rw [jt, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h1 : (Matrix.of fun i j : Fin (p+1) =>
      hz a (((Fin.cons w l : Fin (p + 1) → ℕ) i : ℤ) - i + j)).submatrix Fin.succ
        (Fin.succAbove 0) = Matrix.of fun i j : Fin p => hz a ((l i : ℤ) - i + j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.succAbove_zero,
      Fin.val_succ]
    congr 1; push_cast; ring
  have h2 : ∀ j : Fin p, hz a ((w : ℤ) - 0 + ((j : ℕ) + 1 : ℕ)) ∈ I := by
    intro j
    have : ((w : ℤ) - 0 + ((j : ℕ) + 1 : ℕ)) = ((w + j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, hz_natCast]
    exact hI _ (by lia)
  rw [h1]
  have h3 : hz a ((w : ℤ) - 0 + 0) = hseq a w := by simp
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Nat.cast_zero, h3]
  rw [← jt, add_sub_cancel_left]
  refine I.sum_mem fun j _ => ?_
  rw [mul_assoc]
  refine I.mul_mem_left _ (I.mul_mem_right _ ?_)
  simpa using h2 j

lemma jt_single {a : ℕ → A} (h0 : a 0 = 1) (p n : ℕ) :
    jt a (Fin.cons n (fun _ => 0) : Fin (p + 1) → ℕ) = hseq a n := by
  rw [jt, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [hz_zero h0]
  · intro i j hij
    have hij : (j : ℕ) < i := hij
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (show i ≠ 0 by rintro rfl; simp at hij)
    simp only [Matrix.of_apply, Fin.cons_succ]
    apply hz_of_neg
    push_cast; lia

/-! ### The bialternant formula -/

/-- Horner polynomials of `P` evaluated at `x`. -/
def horner (a : ℕ → A) (p : ℕ) (x : A) (j : ℕ) : A :=
  ∑ k ∈ range (p - j), a k * x ^ (p - 1 - j - k)

lemma horner_step (a : ℕ → A) {p : ℕ} (x : A) {j : ℕ} (hj : j + 1 < p) :
    horner a p x j = x * horner a p x (j + 1) + a (p - 1 - j) := by
  unfold horner
  have : p - j = (p - (j + 1)) + 1 := by lia
  rw [this, sum_range_succ, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have : p - 1 - j - k = (p - 1 - (j + 1) - k) + 1 := by lia
    rw [this, pow_succ]; ring
  · have h1 : p - (j + 1) = p - 1 - j := by lia
    rw [h1]; simp

/-- Division of a power by `P` in the Horner basis, at a root of `P`. -/
lemma pow_eq_sum_horner {a : ℕ → A} (h0 : a 0 = 1) {p : ℕ} (hp : ∀ k, p + 1 < k → a k = 0) {x : A}
    (hx : ∑ k ∈ range (p + 2), a k * x ^ (p + 1 - k) = 0) (N : ℕ) :
    x ^ N = ∑ j ∈ range (p + 1), hz a ((N : ℤ) - p + j) * horner a (p + 1) x j := by
  have hlast : horner a (p + 1) x p = 1 := by simp [horner, h0]
  have hfirst : x * horner a (p + 1) x 0 + a (p + 1) = 0 := by
    rw [← hx, sum_range_succ]
    unfold horner
    rw [mul_sum]
    congr 1
    · simp only [Nat.sub_zero]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have : p + 1 - k = (p + 1 - 1 - k) + 1 := by lia
      rw [this, pow_succ]; ring
    · simp
  induction N with
  | zero =>
    rw [sum_range_succ, sum_eq_zero]
    · simp [hlast, hz_zero h0]
    · intro j hj
      rw [mem_range] at hj
      rw [hz_of_neg a (by push_cast; lia), zero_mul]
  | succ N ih =>
    rw [pow_succ, ih, sum_mul, sum_range_succ', sum_range_succ]
    have e1 : ∀ j ∈ range p, hz a ((N : ℤ) - p + ((j + 1 : ℕ))) * horner a (p + 1) x (j + 1) * x
        = hz a (((N + 1 : ℕ) : ℤ) - p + j) * horner a (p + 1) x j
          - hz a ((N : ℤ) - p + ((j + 1 : ℕ))) * a (p - j) := by
      intro j hj
      rw [mem_range] at hj
      have := horner_step a (p := p + 1) x (j := j) (by lia)
      have hi : (((N + 1 : ℕ) : ℤ) - p + j) = ((N : ℤ) - p + ((j + 1 : ℕ))) := by push_cast; ring
      rw [hi, this]
      have : p + 1 - 1 - j = p - j := by lia
      rw [this]; ring
    rw [sum_congr rfl e1, sum_sub_distrib]
    have e2 : hz a (((N + 1 : ℕ) : ℤ) - p + p) = hseq a (N + 1) := by
      rw [← hz_natCast]; congr 1; push_cast; ring
    have e3 : hseq a (N + 1) = -(∑ j ∈ range p, hz a ((N : ℤ) - p + ((j + 1 : ℕ))) * a (p - j)
        + hz a ((N : ℤ) - p + (0 : ℕ)) * a (p + 1)) := by
      rw [hseq_succ h0]
      congr 1
      have l1 : ∑ k ∈ range (N + 1), a (k + 1) * hseq a (N - k)
          = ∑ k ∈ range (N + p + 1), a (k + 1) * hz a ((N : ℤ) - k) := by
        have : N + p + 1 = (N + 1) + p := by ring
        rw [this, sum_range_add _ (N + 1) p, sum_eq_zero (s := range p), add_zero]
        · apply sum_congr rfl
          intro k hk
          rw [mem_range] at hk
          rw [← hz_natCast]; congr 2; push_cast [Nat.cast_sub (show k ≤ N by lia)]; ring
        · intro k _
          rw [hz_of_neg a (by push_cast; lia), mul_zero]
      have l2 : ∑ k ∈ range (N + p + 1), a (k + 1) * hz a ((N : ℤ) - k)
          = ∑ k ∈ range (p + 1), a (k + 1) * hz a ((N : ℤ) - k) := by
        have : N + p + 1 = (p + 1) + N := by ring
        rw [this, sum_range_add _ (p + 1) N, sum_eq_zero (s := range N), add_zero]
        intro k _
        rw [hp _ (by lia), zero_mul]
      rw [l1, l2, sum_range_succ]
      congr 1
      · rw [← sum_range_reflect]
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        have h1 : p - 1 - j + 1 = p - j := by lia
        rw [h1, mul_comm]
        congr 2
        push_cast [show ((p - 1 - j : ℕ) : ℤ) = p - 1 - j by lia]; ring
      · rw [mul_comm]; congr 2; push_cast; ring
    rw [e2, hlast, e3]
    linear_combination (hz a ((N : ℤ) - p + (0 : ℕ))) * hfirst

/-- **Bialternant formula**: if `x` are `p` roots of `P`, then
`s_λ · det (x_l^{p-1-i}) = det (x_l^{λ_i+p-1-i})`. -/
theorem jt_mul_vandermonde {a : ℕ → A} (h0 : a 0 = 1) {p : ℕ} (hp : ∀ k, p < k → a k = 0)
    (x : Fin p → A) (hx : ∀ i, ∑ k ∈ range (p + 1), a k * x i ^ (p - k) = 0) (l : Fin p → ℕ) :
    jt a l * Matrix.det (Matrix.of fun i j : Fin p => x j ^ (p - 1 - (i : ℕ)))
      = Matrix.det (Matrix.of fun i j : Fin p => x j ^ (l i + (p - 1 - (i : ℕ)))) := by
  cases p with
  | zero => simp [jt]
  | succ p =>
    have key : ∀ l : Fin (p+1) → ℕ,
        (Matrix.of fun i j : Fin (p+1) => x j ^ (l i + (p + 1 - 1 - (i : ℕ))))
        = (Matrix.of fun i j : Fin (p+1) => hz a ((l i : ℤ) - i + j)) *
          (Matrix.of fun j k : Fin (p+1) => horner a (p+1) (x k) j) := by
      intro l
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      rw [pow_eq_sum_horner h0 hp (hx j), Finset.sum_range]
      apply sum_congr rfl
      intro k _
      congr 2
      have h2 := i.2
      have h3 : ((l i + (p + 1 - 1 - (i : ℕ)) : ℕ) : ℤ) = l i + (p - i) := by lia
      rw [h3]; ring
    have h00 := key (fun _ => 0)
    have hd := congrArg Matrix.det h00
    rw [Matrix.det_mul, ← jt, jt_zero h0, one_mul] at hd
    rw [key l, Matrix.det_mul, ← jt, ← hd]
    simp

end hseq

end McKay
