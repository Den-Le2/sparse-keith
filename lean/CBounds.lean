import Mathlib
import Exact
namespace SparseKeith

variable (d : ℕ)

theorem cc_mono : ∀ n, ∀ i j, i ≤ j → j ≤ n → cc d i ≤ cc d j
  | 0, i, j, hij, hj => by
    have : i = j := by omega
    subst this; exact le_rfl
  | n + 1, i, j, hij, hj => by
    have ih := cc_mono n
    have step : cc d n ≤ cc d (n + 1) := by
      rw [cc_succ]
      split_ifs with h
      · have := ih (n - d) n (by omega) le_rfl; linarith
      · have := ih 0 n (Nat.zero_le _) le_rfl
        rw [cc_zero] at this; linarith
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact ih i j hij (by omega)
    · have hj' : j = n + 1 := by omega
      subst hj'
      rcases Nat.lt_or_ge i (n + 1) with h2 | h2
      · exact (ih i n (by omega) le_rfl).trans step
      · have : i = n + 1 := by omega
        subst this; exact le_rfl

theorem cc_pos (n : ℕ) : 0 < cc d n := by
  have := cc_mono d n 0 n (Nat.zero_le _) le_rfl
  rw [cc_zero] at this; linarith

theorem cc_le_pow : ∀ n, cc d n ≤ 2 ^ n
  | 0 => by rw [cc_zero]; norm_num
  | n + 1 => by
    rw [cc_succ, pow_succ]
    have ih := cc_le_pow n
    split_ifs with h
    · have := cc_pos d (n - d); linarith
    · linarith

/-- deficit `e(j) = 2^j - c_j` -/
theorem cc_deficit : ∀ j, 0 ≤ 2 ^ j - cc d j ∧ 2 ^ d * (2 ^ j - cc d j) ≤ (j : ℤ) * 2 ^ j
  | 0 => by rw [cc_zero]; simp
  | j + 1 => by
    obtain ⟨h0, h1⟩ := cc_deficit j
    rw [cc_succ]
    split_ifs with h
    · have hp := cc_pos d (j - d)
      have hle := cc_le_pow d (j - d)
      have e : (2 : ℤ) ^ d * 2 ^ (j - d) = 2 ^ j := by
        rw [← pow_add, Nat.add_sub_cancel' h]
      have hd : (0 : ℤ) < 2 ^ d := by positivity
      have hj : (0 : ℤ) < 2 ^ j := by positivity
      constructor
      · rw [pow_succ]; linarith
      · rw [pow_succ]
        have : 2 ^ d * cc d (j - d) ≤ 2 ^ j := by rw [← e]; exact mul_le_mul_of_nonneg_left hle hd.le
        push_cast
        nlinarith
    · have hj : (0 : ℤ) < 2 ^ j := by positivity
      constructor
      · rw [pow_succ]; linarith
      · rw [pow_succ]; push_cast; nlinarith

/-- main term of `c_n`: `2^n - (n-d)·2^(n-d-1)` for `n ≥ d+1` -/
def mt (n : ℕ) : ℤ := 2 ^ n - (if d + 1 ≤ n then ((n - d : ℕ) : ℤ) * 2 ^ (n - d - 1) else 0)

theorem cc_second_order : ∀ n, 0 ≤ cc d n - mt d n ∧ 2 ^ (2 * d) * (cc d n - mt d n) ≤ (n : ℤ) ^ 2 * 2 ^ n
  | 0 => by simp [mt, cc_zero]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := cc_second_order n
    have hrec : cc d (n + 1) - mt d (n + 1)
        = 2 * (cc d n - mt d n) + (if d ≤ n then 2 ^ (n - d) - cc d (n - d) else 0) := by
      rw [cc_succ]; unfold mt
      by_cases ha : d + 1 ≤ n
      · rw [if_pos (by omega : d ≤ n), if_pos (by omega : d + 1 ≤ n + 1), if_pos ha, if_pos (by omega : d ≤ n)]
        have e1 : n + 1 - d - 1 = n - d := by omega
        have e2 : n - d = (n - d - 1) + 1 := by omega
        rw [e1, show n + 1 - d = (n - d) + 1 by omega]
        rw [e2, pow_succ]; push_cast; ring
      · by_cases hb : d = n
        · subst hb
          simp [cc_zero, pow_succ]; ring
        · rw [if_neg (by omega : ¬ d ≤ n), if_neg (by omega : ¬ d + 1 ≤ n + 1), if_neg ha, if_neg (by omega : ¬ d ≤ n)]
          rw [pow_succ]; ring
    rw [hrec]
    split_ifs with h
    · obtain ⟨e0, e1⟩ := cc_deficit d (n - d)
      have hpow : (2 : ℤ) ^ (2 * d) * (2 ^ (n - d) - cc d (n - d)) ≤ ((n - d : ℕ) : ℤ) * 2 ^ n := by
        have e : (2 : ℤ) ^ d * 2 ^ (n - d) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' h]
        rw [two_mul, pow_add, mul_assoc]
        calc (2 : ℤ) ^ d * (2 ^ d * (2 ^ (n - d) - cc d (n - d)))
            ≤ 2 ^ d * (((n - d : ℕ) : ℤ) * 2 ^ (n - d)) := by
              apply mul_le_mul_of_nonneg_left e1; positivity
          _ = ((n - d : ℕ) : ℤ) * 2 ^ n := by rw [← e]; ring
      have hnd : ((n - d : ℕ) : ℤ) ≤ n := by omega
      have hn : (0 : ℤ) < 2 ^ n := by positivity
      have hm : ((n - d : ℕ) : ℤ) * 2 ^ n ≤ (n : ℤ) * 2 ^ n := mul_le_mul_of_nonneg_right hnd hn.le
      have h3 : (0 : ℤ) ≤ (3 * (n : ℤ) + 2) * 2 ^ n := by positivity
      constructor
      · linarith
      · push_cast
        calc (2 : ℤ) ^ (2 * d) * (2 * (cc d n - mt d n) + (2 ^ (n - d) - cc d (n - d)))
            = 2 * (2 ^ (2 * d) * (cc d n - mt d n)) + 2 ^ (2 * d) * (2 ^ (n - d) - cc d (n - d)) := by ring
          _ ≤ 2 * ((n : ℤ) ^ 2 * 2 ^ n) + (n : ℤ) * 2 ^ n := by linarith
          _ ≤ ((n : ℤ) + 1) ^ 2 * 2 ^ (n + 1) := by
            rw [show (2 : ℤ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n]; nlinarith
    · have hn : (0 : ℤ) < 2 ^ n := by positivity
      have h3 : (0 : ℤ) ≤ (4 * (n : ℤ) + 2) * 2 ^ n := by positivity
      constructor
      · linarith
      · push_cast
        calc (2 : ℤ) ^ (2 * d) * (2 * (cc d n - mt d n) + 0)
            = 2 * (2 ^ (2 * d) * (cc d n - mt d n)) := by ring
          _ ≤ 2 * ((n : ℤ) ^ 2 * 2 ^ n) := by linarith
          _ ≤ ((n : ℤ) + 1) ^ 2 * 2 ^ (n + 1) := by
            rw [show (2 : ℤ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n]; nlinarith

end SparseKeith
