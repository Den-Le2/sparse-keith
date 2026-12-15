import Mathlib
import Exact
open Finset
namespace SparseKeith

theorem rsum_eq_sum (f : ℕ → ℕ) : ∀ n, rsum f n = ∑ j ∈ range n, f j
  | 0 => rfl
  | n + 1 => by rw [rsum, rsum_eq_sum f n, sum_range_succ]

theorem keith_eq_sum' (d : ℕ) (a : ℕ → ℕ) {n : ℕ} (h : d ≤ n) :
    keith d a n = ∑ j ∈ range d, keith d a (n - d + j) := by
  rw [keith_eq_sum d a h, rsum_eq_sum]

variable {d : ℕ} {a : ℕ → ℕ}

/-- `K(d) = S`, the digit sum. -/
theorem keith_d (d : ℕ) (a : ℕ → ℕ) : keith d a d = ∑ j ∈ range d, a j := by
  rw [keith_eq_sum' d a le_rfl]
  refine sum_congr rfl (fun j hj => ?_)
  rw [show d - d + j = j by omega, keith_of_lt d a (mem_range.mp hj)]

/-- monotone from index `d - 1` on -/
theorem keith_mono_step (hd : 1 ≤ d) {t : ℕ} (ht : d ≤ t + 1) :
    keith d a t ≤ keith d a (t + 1) := by
  rw [keith_eq_sum' d a ht]
  have hmem : d - 1 ∈ range d := mem_range.mpr (by omega)
  have := single_le_sum (f := fun j => keith d a (t + 1 - d + j)) (fun _ _ => Nat.zero_le _) hmem
  simpa [show t + 1 - d + (d - 1) = t by omega] using this

theorem keith_mono (hd : 1 ≤ d) {s t : ℕ} (hs : d ≤ s + 1) (hst : s ≤ t) :
    keith d a s ≤ keith d a t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact ih.trans (keith_mono_step hd (by omega))

/-- Fibonacci-type growth -/
theorem keith_fib (hd : 2 ≤ d) {t : ℕ} (ht : d ≤ t + 2) :
    keith d a (t + 1) + keith d a t ≤ keith d a (t + 2) := by
  rw [keith_eq_sum' d a ht]
  have hsub : ({d - 2, d - 1} : Finset ℕ) ⊆ range d := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega
  have := sum_le_sum_of_subset (f := fun j => keith d a (t + 2 - d + j)) hsub
  rw [sum_pair (by omega)] at this
  simpa [show t + 2 - d + (d - 2) = t by omega, show t + 2 - d + (d - 1) = t + 1 by omega,
    add_comm] using this

/-- doubling upper bound -/
theorem keith_le_double {t : ℕ} (ht : d ≤ t) : keith d a (t + 1) ≤ 2 * keith d a t := by
  have := keith_rec d a ht; omega

theorem keith_upper {t : ℕ} (ht : d ≤ t) :
    keith d a t ≤ (∑ j ∈ range d, a j) * 2 ^ (t - d) := by
  induction t, ht using Nat.le_induction with
  | base => simp [keith_d]
  | succ t ht ih =>
    calc keith d a (t + 1) ≤ 2 * keith d a t := keith_le_double ht
      _ ≤ 2 * ((∑ j ∈ range d, a j) * 2 ^ (t - d)) := by omega
      _ = (∑ j ∈ range d, a j) * 2 ^ (t + 1 - d) := by
        rw [show t + 1 - d = (t - d) + 1 by omega, pow_succ]; ring

theorem keith_lower (hd : 2 ≤ d) (hS : 1 ≤ ∑ j ∈ range d, a j) :
    ∀ j, 2 ^ j ≤ keith d a (d + 2 * j)
  | 0 => by simpa [keith_d] using hS
  | j + 1 => by
    have ih := keith_lower hd hS j
    have h1 := keith_fib (a := a) hd (t := d + 2 * j) (by omega)
    have h2 := keith_mono_step (a := a) (by omega : 1 ≤ d) (t := d + 2 * j) (by omega)
    rw [show d + 2 * (j + 1) = d + 2 * j + 2 by ring, pow_succ]
    omega

/-- **Lemma 3.1, upper part**: if `K(m) < 10^d` then `m < 9d` (0-indexed). -/
theorem m_lt (hd : 2 ≤ d) (hS : 1 ≤ ∑ j ∈ range d, a j) {m : ℕ}
    (hm : keith d a m < 10 ^ d) : m < 9 * d := by
  by_contra h
  have h1 := keith_lower (a := a) hd hS (4 * d)
  have h2 := keith_mono (a := a) (by omega : 1 ≤ d) (s := d + 2 * (4 * d)) (t := m) (by omega) (by omega)
  have h3 : 10 ^ d ≤ 2 ^ (4 * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) d
  omega

/-- **Lemma 3.1, lower part**: `10^(d-1) ≤ S·2^(m-d)` when `K(m) ≥ 10^(d-1)`, `m ≥ d`. -/
theorem lower_m {m : ℕ} (hmd : d ≤ m) (hm : 10 ^ (d - 1) ≤ keith d a m) :
    10 ^ (d - 1) ≤ (∑ j ∈ range d, a j) * 2 ^ (m - d) :=
  hm.trans (keith_upper hmd)

end SparseKeith
