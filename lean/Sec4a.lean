import Mathlib
import Bounds
open Finset Real
namespace SparseKeith

variable (d : ℕ) (a : ℕ → ℕ)

/-- truncated decimal mantissa `Σ_{j<P} a_j 10^{-j}` -/
noncomputable def Xc (P : ℕ) : ℝ := ∑ j ∈ range P, (a j : ℝ) * (1 / 10) ^ j
/-- digit sum as a real -/
noncomputable def Sr : ℝ := ∑ j ∈ range d, (a j : ℝ)
/-- truncated `Y`: `S − Σ_{j<P} a_j 2^{-(j+1)}` -/
noncomputable def Yc (P : ℕ) : ℝ := Sr d a - ∑ j ∈ range P, (a j : ℝ) * (1 / 2) ^ (j + 1)

section tails
variable {d a}
variable (hdig : ∀ j, a j ≤ 9)
include hdig

theorem tailX {P p : ℕ} (hPp : P ≤ p) (hpd : p ≤ d) (hz : ∀ j, P ≤ j → j < p → a j = 0) :
    0 ≤ Xc a d - Xc a P ∧ Xc a d - Xc a P ≤ 10 * (1 / 10) ^ p := by
  have hsplit : Xc a d - Xc a P = ∑ j ∈ Ico P d, (a j : ℝ) * (1 / 10) ^ j := by
    unfold Xc; rw [← sum_range_add_sum_Ico _ (hPp.trans hpd)]; ring
  have hzero : ∑ j ∈ Ico P d, (a j : ℝ) * (1 / 10) ^ j = ∑ j ∈ Ico p d, (a j : ℝ) * (1 / 10) ^ j := by
    rw [← sum_Ico_consecutive _ hPp hpd]
    have : ∑ j ∈ Ico P p, (a j : ℝ) * (1 / 10) ^ j = 0 := by
      apply sum_eq_zero; intro j hj; rw [mem_Ico] at hj; simp [hz j hj.1 hj.2]
    rw [this, zero_add]
  rw [hsplit, hzero]
  constructor
  · exact sum_nonneg (fun j _ => by positivity)
  · calc ∑ j ∈ Ico p d, (a j : ℝ) * (1 / 10) ^ j ≤ ∑ j ∈ Ico p d, 9 * (1 / 10 : ℝ) ^ j := by
          apply sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdig j) (by positivity)
      _ = 9 * ∑ j ∈ Ico p d, (1 / 10 : ℝ) ^ j := by rw [mul_sum]
      _ ≤ 9 * ((1 / 10 : ℝ) ^ p / (1 - 1 / 10)) := by
          apply mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
      _ = 10 * (1 / 10) ^ p := by ring

theorem tailY {P p : ℕ} (hPp : P ≤ p) (hpd : p ≤ d) (hz : ∀ j, P ≤ j → j < p → a j = 0) :
    0 ≤ Yc d a P - Yc d a d ∧ Yc d a P - Yc d a d ≤ 9 * (1 / 2) ^ p := by
  have hsplit : Yc d a P - Yc d a d = ∑ j ∈ Ico P d, (a j : ℝ) * (1 / 2) ^ (j + 1) := by
    unfold Yc; rw [← sum_range_add_sum_Ico _ (hPp.trans hpd)]; ring
  have hzero : ∑ j ∈ Ico P d, (a j : ℝ) * (1 / 2) ^ (j + 1) = ∑ j ∈ Ico p d, (a j : ℝ) * (1 / 2) ^ (j + 1) := by
    rw [← sum_Ico_consecutive _ hPp hpd]
    have : ∑ j ∈ Ico P p, (a j : ℝ) * (1 / 2) ^ (j + 1) = 0 := by
      apply sum_eq_zero; intro j hj; rw [mem_Ico] at hj; simp [hz j hj.1 hj.2]
    rw [this, zero_add]
  rw [hsplit, hzero]
  constructor
  · exact sum_nonneg (fun j _ => by positivity)
  · calc ∑ j ∈ Ico p d, (a j : ℝ) * (1 / 2) ^ (j + 1) ≤ ∑ j ∈ Ico p d, (9 / 2) * (1 / 2 : ℝ) ^ j := by
          apply sum_le_sum; intro j _
          rw [pow_succ]
          have : (a j : ℝ) ≤ 9 := by exact_mod_cast hdig j
          have hp : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
          nlinarith
      _ = (9 / 2) * ∑ j ∈ Ico p d, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
      _ ≤ (9 / 2) * ((1 / 2 : ℝ) ^ p / (1 - 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
      _ = 9 * (1 / 2) ^ p := by ring
end tails

theorem Xc_ge_one {P : ℕ} (hP : 1 ≤ P) (h0 : 1 ≤ a 0) : 1 ≤ Xc a P := by
  unfold Xc
  have hmem : 0 ∈ range P := mem_range.mpr (by omega)
  have this : (a 0 : ℝ) * (1 / 10) ^ 0 ≤ ∑ j ∈ range P, (a j : ℝ) * (1 / 10) ^ j :=
    single_le_sum (f := fun j => (a j : ℝ) * (1 / 10) ^ j) (fun j _ => by positivity) hmem
  rw [pow_zero, mul_one] at this
  have h0' : (1 : ℝ) ≤ a 0 := by exact_mod_cast h0
  linarith

theorem Yc_ge_half {P : ℕ} (hPd : P ≤ d) (hd : 1 ≤ d) (h0 : 1 ≤ a 0) : 1 / 2 ≤ Yc d a P := by
  unfold Yc Sr
  have h1 : ∑ j ∈ range P, (a j : ℝ) * (1 / 2) ^ (j + 1) ≤ ∑ j ∈ range P, (a j : ℝ) * (1 / 2) := by
    apply sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]; have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have h2 : ∑ j ∈ range P, (a j : ℝ) ≤ ∑ j ∈ range d, (a j : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hPd) (fun _ _ _ => by positivity)
  have h3 : (1 : ℝ) ≤ ∑ j ∈ range d, (a j : ℝ) := by
    have hmem : 0 ∈ range d := mem_range.mpr (by omega)
    have := single_le_sum (f := fun j => (a j : ℝ)) (fun j _ => by positivity) hmem
    have h0' : (1 : ℝ) ≤ a 0 := by exact_mod_cast h0
    linarith
  rw [← sum_mul] at h1
  linarith

end SparseKeith
