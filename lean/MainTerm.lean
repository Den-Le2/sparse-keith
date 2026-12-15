import Mathlib
import CBounds
namespace SparseKeith

variable (d : ℕ) (a : ℕ → ℕ)

theorem pow_step {t m : ℕ} (h : m < t) : (2 : ℤ) ^ (t - m) = 2 * 2 ^ (t - (m + 1)) := by
  rw [show t - m = (t - (m + 1)) + 1 by omega, pow_succ]; ring

/-- telescoping for `Σ (a_q - 2 a_(q-1)) 2^(t-q)` -/
theorem G_lemma (t : ℕ) : ∀ m, 1 ≤ m → m ≤ t + 1 →
    isum (fun q => ((a q : ℤ) - 2 * prev a q) * 2 ^ (t - q)) m = (a (m - 1) : ℤ) * 2 ^ (t + 1 - m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp [isum, prev]
  | succ m hm ih =>
    intro hmt
    rw [isum, ih (by omega)]
    simp only [prev, show m ≠ 0 by omega, if_false]
    rw [show t + 1 - m = (t - m) + 1 by omega, show t + 1 - (m + 1) = t - m by omega,
      show m + 1 - 1 = m by omega, pow_succ]
    ring

theorem sumA (hd : 1 ≤ d) (t : ℕ) (ht : d ≤ t) :
    isum (fun q => Q d a q * 2 ^ (t - q)) (d + 1) = S d a * 2 ^ (t - d) := by
  rw [isum]
  have hc : isum (fun q => Q d a q * 2 ^ (t - q)) d
      = isum (fun q => ((a q : ℤ) - 2 * prev a q) * 2 ^ (t - q)) d :=
    isum_congr (fun q hq => by simp [Q, hq])
  rw [hc, G_lemma a t d hd (by omega)]
  simp only [Q, lt_irrefl, if_false, if_true]
  rw [show t + 1 - d = (t - d) + 1 by omega, pow_succ]
  ring

/-- `W' = Σ_j a_j 2^(t-d-1-j)` (this is `2^(t-d)·W0/2`) -/
def Wp (t : ℕ) : ℤ := isum (fun j => (a j : ℤ) * 2 ^ (t - d - 1 - j)) d

theorem H_lemma (t : ℕ) (ht : 2 * d + 1 ≤ t) : ∀ m, 1 ≤ m → m ≤ d →
    isum (fun q => ((a q : ℤ) - 2 * prev a q) * (((t : ℤ) - q - d) * 2 ^ (t - q - d - 1))) m
      = (a (m - 1) : ℤ) * (((t : ℤ) - (m - 1 : ℕ) - d) * 2 ^ (t - m - d))
        + isum (fun j => (a j : ℤ) * 2 ^ (t - d - 1 - j)) (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp [isum, prev, show t - d - 1 = t - 1 - d by omega]
  | succ m hm ih =>
    intro hmd
    rw [isum, ih (by omega)]
    simp only [prev, show m ≠ 0 by omega, if_false]
    rw [show m + 1 - 1 = m by omega, show m = (m - 1) + 1 by omega, isum]
    rw [show m - 1 + 1 = m by omega]
    have e2 : t - m - d = (t - (m + 1) - d) + 1 := by omega
    have e3 : t - m - d - 1 = t - (m + 1) - d := by omega
    have e4 : t - d - 1 - (m - 1) = t - m - d := by omega
    rw [e4, e3, e2, pow_succ]
    push_cast [show (m - 1 : ℕ) = (m : ℤ) - 1 by omega]
    ring

theorem sumB (hd : 1 ≤ d) (t : ℕ) (ht : 2 * d + 1 ≤ t) :
    isum (fun q => Q d a q * (((t : ℤ) - q - d) * 2 ^ (t - q - d - 1))) (d + 1)
      = Wp d a t + ((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1) := by
  rw [isum]
  have hc : isum (fun q => Q d a q * (((t : ℤ) - q - d) * 2 ^ (t - q - d - 1))) d
      = isum (fun q => ((a q : ℤ) - 2 * prev a q) * (((t : ℤ) - q - d) * 2 ^ (t - q - d - 1))) d :=
    isum_congr (fun q hq => by simp [Q, hq])
  rw [hc, H_lemma d a t ht d hd le_rfl]
  simp only [Q, lt_irrefl, if_false, if_true]
  unfold Wp
  rw [show d = (d - 1) + 1 by omega, isum]
  rw [show d - 1 + 1 = d by omega]
  have e1 : t - d - d = (t - 2 * d - 1) + 1 := by omega
  have e2 : t - d - d - 1 = t - 2 * d - 1 := by omega
  have e3 : t - d - 1 - (d - 1) = t - d - d := by omega
  rw [e3, e2, e1, pow_succ]
  push_cast [show (d - 1 : ℕ) = (d : ℤ) - 1 by omega]
  ring

end SparseKeith
