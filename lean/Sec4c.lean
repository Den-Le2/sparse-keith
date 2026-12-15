import Mathlib
import Sec4b
open Finset Real
namespace SparseKeith

variable (d : ℕ) (a : ℕ → ℕ)

theorem pow_split (b : ℝ) (hb : b ≠ 0) {n m j : ℕ} (h : j + m ≤ n) :
    b ^ n * (1 / b) ^ j = b ^ (n - j - m) * b ^ m := by
  rw [← pow_add, show n - j - m + m = n - j by omega]
  rw [show b ^ n = b ^ (n - j) * b ^ j by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  rw [mul_assoc, ← mul_pow, mul_one_div_cancel hb, one_pow, mul_one]

theorem scaleX {P : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d) :
    (10 : ℝ) ^ (d - 1) * Xc a P = 10 ^ (d - P) * ((∑ j ∈ range P, a j * 10 ^ (P - 1 - j) : ℕ) : ℝ) := by
  unfold Xc; push_cast; rw [mul_sum, mul_sum]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj
  have := pow_split 10 (by norm_num) (n := d - 1) (m := P - 1 - j) (j := j) (by omega)
  rw [show d - 1 - j - (P - 1 - j) = d - P by omega] at this
  calc (10 : ℝ) ^ (d - 1) * (a j * (1 / 10) ^ j) = a j * (10 ^ (d - 1) * (1 / 10) ^ j) := by ring
    _ = 10 ^ (d - P) * (a j * 10 ^ (P - 1 - j)) := by rw [this]; ring

theorem sumB_le (P : ℕ) (hPd : P ≤ d) :
    ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) ≤ 2 ^ (P - 1) * ∑ j ∈ range d, a j := by
  calc ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) ≤ ∑ j ∈ range P, a j * 2 ^ (P - 1) := by
        apply sum_le_sum; intro j _
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ (P - 1) * ∑ j ∈ range P, a j := by rw [← sum_mul, mul_comm]
    _ ≤ 2 ^ (P - 1) * ∑ j ∈ range d, a j :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono hPd))

theorem scaleY (t : ℕ) {P : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d) (hPt : P ≤ t - d) :
    (2 : ℝ) ^ (t - d) * Yc d a P
      = 2 ^ (t - d - P) * (((∑ j ∈ range d, a j) * 2 ^ P - ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) : ℕ) : ℝ) := by
  have hle : ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) ≤ (∑ j ∈ range d, a j) * 2 ^ P := by
    have := sumB_le d a P hPd
    have h2 : 2 ^ (P - 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc _ ≤ 2 ^ (P - 1) * ∑ j ∈ range d, a j := this
      _ ≤ 2 ^ P * ∑ j ∈ range d, a j := Nat.mul_le_mul_right _ h2
      _ = _ := mul_comm _ _
  rw [Nat.cast_sub hle]
  unfold Yc Sr; push_cast
  rw [mul_sub, mul_sub]
  congr 1
  · rw [show (2 : ℝ) ^ (t - d) = 2 ^ (t - d - P) * 2 ^ P by rw [← pow_add, Nat.sub_add_cancel hPt]]; ring
  · rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    have := pow_split 2 (by norm_num) (n := t - d) (m := P - 1 - j) (j := j + 1) (by omega)
    rw [show t - d - (j + 1) - (P - 1 - j) = t - d - P by omega] at this
    calc (2 : ℝ) ^ (t - d) * (a j * (1 / 2) ^ (j + 1)) = a j * (2 ^ (t - d) * (1 / 2) ^ (j + 1)) := by ring
      _ = 2 ^ (t - d - P) * (a j * 2 ^ (P - 1 - j)) := by rw [this]; ring

/-- **Lemma 4.2 (non-vanishing), real form**: if `Λ(P) = 0` then `5^(d−P) ≤ S·2^P`. -/
theorem lam_ne_zero (t : ℕ) {P : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d) (hPt : P ≤ t - d) (h0 : 1 ≤ a 0)
    (hL : Lam d a t P = 0) : 5 ^ (d - P) ≤ (∑ j ∈ range d, a j) * 2 ^ P := by
  have hd : 1 ≤ d := by omega
  have hX := Xc_ge_one a hP h0
  have hY := Yc_ge_half d a hPd hd h0
  -- exponentiate: 10^(d-1) X_P = 2^(t-d) Y_P
  have heq : (10 : ℝ) ^ (d - 1) * Xc a P = 2 ^ (t - d) * Yc d a P := by
    have hpos1 : (0 : ℝ) < 10 ^ (d - 1) * Xc a P := by positivity
    have hpos2 : (0 : ℝ) < 2 ^ (t - d) * Yc d a P := by positivity
    apply log_injOn_pos (Set.mem_Ioi.mpr hpos1) (Set.mem_Ioi.mpr hpos2)
    rw [log_mul (by positivity) (by linarith), log_mul (by positivity) (by linarith), log_pow, log_pow]
    unfold Lam at hL
    rw [log_div (by linarith) (by linarith)] at hL
    push_cast [Nat.cast_sub hd] at hL ⊢
    have htd : d ≤ t := by omega
    rw [Nat.cast_sub htd]; linarith
  set S := ∑ j ∈ range d, a j
  set A := ∑ j ∈ range P, a j * 10 ^ (P - 1 - j)
  set B := S * 2 ^ P - ∑ j ∈ range P, a j * 2 ^ (P - 1 - j)
  rw [scaleX d a hP hPd, scaleY d a t hP hPd hPt] at heq
  have hnat : 5 ^ (d - P) * 2 ^ (d - P) * A = 2 ^ (t - d - P) * B := by
    have : ((10 ^ (d - P) * A : ℕ) : ℝ) = ((2 ^ (t - d - P) * B : ℕ) : ℝ) := by push_cast; exact heq
    rw [← mul_pow]; exact_mod_cast this
  have hS : 1 ≤ S := by
    have := single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < d))
    omega
  have hBpos : 0 < B := by
    have h1 : ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) ≤ 2 ^ (P - 1) * S := sumB_le d a P hPd
    have h2 : 2 ^ (P - 1) * S < S * 2 ^ P := by
      rw [show 2 ^ P = 2 ^ (P - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hP]]
      nlinarith [Nat.one_le_two_pow (n := P - 1)]
    have hBdef : B = S * 2 ^ P - ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) := rfl
    omega
  have := five_pow_le hBpos hnat
  omega

end SparseKeith
