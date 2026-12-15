import Mathlib
import Sec4a
open Finset Real
namespace SparseKeith

variable (d : ℕ) (a : ℕ → ℕ)

/-- the linear form `Λ(P) = (d−1) log 10 − (t−d) log 2 + log (X_P / Y_P)` -/
noncomputable def Lam (t P : ℕ) : ℝ :=
  ((d : ℝ) - 1) * log 10 - ((t : ℝ) - d) * log 2 + log (Xc a P / Yc d a P)

/-- perturbation of `log (X/Y)` -/
theorem log_pert {Xp X Yp Y ex ey : ℝ} (hXp : 1 ≤ Xp) (hX1 : Xp ≤ X) (hX2 : X - Xp ≤ ex)
    (hY : 1 / 2 ≤ Y) (hY1 : Y ≤ Yp) (hY2 : Yp - Y ≤ ey) :
    |log (Xp / Yp) - log (X / Y)| ≤ ex + 2 * ey := by
  have hXp0 : 0 < Xp := by linarith
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hYp0 : 0 < Yp := by linarith
  have e : log (X / Y) - log (Xp / Yp) = log (X / Xp) + log (Yp / Y) := by
    rw [log_div hX0.ne' hY0.ne', log_div hXp0.ne' hYp0.ne', log_div hX0.ne' hXp0.ne',
      log_div hYp0.ne' hY0.ne']; ring
  have a1 : 0 ≤ log (X / Xp) := log_nonneg (by rw [le_div_iff₀ hXp0]; linarith)
  have a2 : log (X / Xp) ≤ ex := by
    have := log_le_sub_one_of_pos (div_pos hX0 hXp0)
    have : X / Xp - 1 ≤ ex := by
      rw [div_sub_one hXp0.ne', div_le_iff₀ hXp0]; nlinarith
    linarith
  have b1 : 0 ≤ log (Yp / Y) := log_nonneg (by rw [le_div_iff₀ hY0]; linarith)
  have b2 : log (Yp / Y) ≤ 2 * ey := by
    have := log_le_sub_one_of_pos (div_pos hYp0 hY0)
    have : Yp / Y - 1 ≤ 2 * ey := by
      rw [div_sub_one hY0.ne', div_le_iff₀ hY0]; nlinarith
    linarith
  rw [abs_sub_comm, abs_le]; constructor <;> linarith

/-- `|Λ(P) − Λ(d)| ≤ 28·2^{-p}` when digits in `[P, p)` vanish -/
theorem lam_diff (t : ℕ) (hdig : ∀ j, a j ≤ 9) (h0 : 1 ≤ a 0) {P p : ℕ} (hP : 1 ≤ P)
    (hPp : P ≤ p) (hpd : p ≤ d) (hz : ∀ j, P ≤ j → j < p → a j = 0) :
    |Lam d a t P - Lam d a t d| ≤ 28 * (1 / 2) ^ p := by
  obtain ⟨x0, x1⟩ := tailX hdig hPp hpd hz
  obtain ⟨y0, y1⟩ := tailY hdig hPp hpd hz
  have hd : 1 ≤ d := by omega
  have h := log_pert (Xc_ge_one a hP h0) (by linarith) x1 (Yc_ge_half d a le_rfl hd h0) (by linarith) y1
  have e : Lam d a t P - Lam d a t d = log (Xc a P / Yc d a P) - log (Xc a d / Yc d a d) := by
    unfold Lam; ring
  rw [e]
  have hp : (1 / 10 : ℝ) ^ p ≤ (1 / 2) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
  linarith

/-- `|log r| ≤ 2|r − 1|` for `|r − 1| ≤ 1/2` -/
theorem abs_log_le {r δ : ℝ} (h : |r - 1| ≤ δ) (hδ : δ ≤ 1 / 2) : |log r| ≤ 2 * δ := by
  rw [abs_le] at h
  have hr : 0 < r := by linarith
  have u := log_le_sub_one_of_pos hr
  have l := one_sub_inv_le_log_of_pos hr
  have : -(2 * δ) ≤ 1 - r⁻¹ := by
    rw [show 1 - r⁻¹ = (r - 1) / r by field_simp]
    rw [le_div_iff₀ hr]; nlinarith
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 4.1 (full form)**: from the main-term estimate to `|Λ(d)| ≤ 2δ`. -/
theorem lam_full (t : ℕ) (hd : 1 ≤ d) (htd : d ≤ t) (h0 : 1 ≤ a 0) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hmain : |(10 : ℝ) ^ (d - 1) * Xc a d - 2 ^ (t - d) * Yc d a d| ≤ δ * (2 ^ (t - d) * Yc d a d)) :
    |Lam d a t d| ≤ 2 * δ := by
  have hX := Xc_ge_one a hd h0
  have hY := Yc_ge_half d a le_rfl hd h0
  have hden : 0 < (2 : ℝ) ^ (t - d) * Yc d a d := by positivity
  set r := (10 : ℝ) ^ (d - 1) * Xc a d / (2 ^ (t - d) * Yc d a d) with hr
  have hr1 : |r - 1| ≤ δ := by
    rw [hr, div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]; exact hmain
  have e : Lam d a t d = log r := by
    rw [hr, log_div (by positivity) hden.ne', log_mul (by positivity) (by linarith),
      log_mul (by positivity) (by linarith), log_pow, log_pow]
    unfold Lam
    rw [log_div (by linarith) (by linarith)]
    push_cast [Nat.cast_sub hd, Nat.cast_sub htd]
    ring
  rw [e]; exact abs_log_le hr1 hδ

end SparseKeith
