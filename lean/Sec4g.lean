import Mathlib
import Sec4f
open Finset Real Filter
namespace SparseKeith

/-- `ℓ = 1 + log 9d` -/
noncomputable def ell (d : ℕ) : ℝ := 1 + Real.log (9 * d)

theorem ell_ge_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ ell d := by
  unfold ell
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 ≤ Real.log (9 * d) := Real.log_nonneg (by linarith)
  linarith

theorem log_le_ell {d : ℕ} (hd : 1 ≤ d) : Real.log d ≤ ell d := by
  unfold ell
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := Real.log_le_log (by linarith) (show (d : ℝ) ≤ 9 * d by linarith); linarith

/-- constants -/
noncomputable def cA (S0 : ℕ) : ℝ := Real.log 20 + Real.log S0
noncomputable def K1 (S0 : ℕ) : ℝ := (Real.log 56 + C3 * cA S0) / Real.log 2
noncomputable def K2 (S0 : ℕ) : ℝ := K1 S0 + 4

theorem cA_pos {S0 : ℕ} (hS : 1 ≤ S0) : 0 < cA S0 := by
  unfold cA
  have := Real.log_pos (show (1:ℝ) < 20 by norm_num)
  have := Real.log_nonneg (show (1:ℝ) ≤ S0 by exact_mod_cast hS); linarith

theorem K1_pos {S0 : ℕ} (hS : 1 ≤ S0) : 0 < K1 S0 := by
  unfold K1
  have := Real.log_pos (show (1:ℝ) < 56 by norm_num)
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have := C3_pos; have := cA_pos hS; positivity

theorem A3_le {P S0 : ℕ} (hS : 1 ≤ S0) : A3 P S0 ≤ (P + 1) * cA S0 := by
  unfold A3 cA
  have := Real.log_nonneg (show (1:ℝ) ≤ S0 by exact_mod_cast hS)
  have : (0 : ℝ) ≤ P := by positivity
  nlinarith

theorem nxt_le {d S0 P : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S0) :
    (nxt d S0 P : ℝ) + 1 ≤ K2 S0 * ell d * (P + 1) := by
  have hl := ell_ge_one hd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl56 : 0 < Real.log 56 := Real.log_pos (by norm_num)
  have hA := A3_le (P := P) hS
  have hcA := cA_pos hS
  have hP : (0 : ℝ) ≤ P := by positivity
  set g := (Real.log 56 + Lc d * A3 P S0) / Real.log 2
  have hLc : Lc d = C3 * ell d := rfl
  have hA30 : 0 ≤ A3 P S0 := by
    unfold A3
    have h20 := Real.log_pos (show (1:ℝ) < 20 by norm_num)
    have hS0 := Real.log_nonneg (show (1:ℝ) ≤ S0 by exact_mod_cast hS)
    positivity
  have hg0 : 0 ≤ g := by
    have := Lc_nonneg hd
    positivity
  have hg : g ≤ K1 S0 * ell d * (P + 1) := by
    show (Real.log 56 + Lc d * A3 P S0) / Real.log 2 ≤ _
    unfold K1
    rw [div_le_iff₀ hl2, hLc]
    have := C3_pos
    have h1 : C3 * ell d * A3 P S0 ≤ C3 * ell d * ((P + 1) * cA S0) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h2 : Real.log 56 ≤ Real.log 56 * (ell d * (P + 1)) := by
      have : 1 ≤ ell d * (P + 1) := by nlinarith
      nlinarith
    have e : (Real.log 56 + C3 * cA S0) / Real.log 2 * ell d * (P + 1) * Real.log 2
        = (Real.log 56 + C3 * cA S0) * ell d * (P + 1) := by
      field_simp
    rw [e]
    nlinarith
  have hceil : (⌈g⌉₊ : ℝ) < g + 1 := Nat.ceil_lt_add_one hg0
  have hmax : (nxt d S0 P : ℝ) ≤ P + 1 + (g + 2) := by
    show ((max (P + 1) (⌈g⌉₊ + 1) : ℕ) : ℝ) ≤ _
    push_cast
    apply max_le <;> linarith
  unfold K2
  have hK1 := K1_pos hS
  nlinarith

theorem cut_le {d S0 : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S0) :
    ∀ i, (cut d S0 i : ℝ) + 1 ≤ 2 * (K2 S0 * ell d) ^ i
  | 0 => by simp [cut]; norm_num
  | i + 1 => by
    have ih := cut_le hd hS i
    have h := nxt_le (P := cut d S0 i) hd hS
    have hK : 0 ≤ K2 S0 * ell d := by
      have := K1_pos hS; have := ell_ge_one hd; unfold K2; positivity
    show (nxt d S0 (cut d S0 i) : ℝ) + 1 ≤ _
    calc (nxt d S0 (cut d S0 i) : ℝ) + 1 ≤ K2 S0 * ell d * (cut d S0 i + 1) := h
      _ ≤ K2 S0 * ell d * (2 * (K2 S0 * ell d) ^ i) := mul_le_mul_of_nonneg_left ih hK
      _ = 2 * (K2 S0 * ell d) ^ (i + 1) := by ring

/-- polylogarithms are eventually below `d` -/
theorem ev_polylog (C : ℝ) (n : ℕ) : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → C * ell d ^ n ≤ d := by
  have ho := (isLittleO_pow_log_id_atTop (n := n)).bound (c := 1 / (|C| * 3 ^ n + 1)) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop, |C| * (3 * Real.log x) ^ n ≤ x ∧ 9 ≤ x := by
    filter_upwards [ho, eventually_ge_atTop (9 : ℝ)] with x hx h9
    refine ⟨?_, h9⟩
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    simp only [Real.norm_eq_abs, id, abs_pow, abs_of_nonneg hlog, abs_of_nonneg (show (0:ℝ) ≤ x by linarith)] at hx
    have hc : 0 < |C| * 3 ^ n + 1 := by positivity
    rw [mul_pow]
    have : |C| * 3 ^ n * Real.log x ^ n ≤ |C| * 3 ^ n * (1 / (|C| * 3 ^ n + 1) * x) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    calc |C| * (3 ^ n * Real.log x ^ n) = |C| * 3 ^ n * Real.log x ^ n := by ring
      _ ≤ |C| * 3 ^ n * (1 / (|C| * 3 ^ n + 1) * x) := this
      _ ≤ x := by
          rw [← mul_assoc, mul_one_div]
          have : |C| * 3 ^ n / (|C| * 3 ^ n + 1) ≤ 1 := by rw [div_le_one hc]; linarith
          nlinarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨X, fun d hd => ?_⟩
  obtain ⟨h1, h9⟩ := hX d hd
  have hlog1 : 1 ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp 1]; apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hell : ell d ≤ 3 * Real.log d := by
    unfold ell
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 9 ≤ Real.log d := Real.log_le_log (by norm_num) h9
    linarith
  have hell0 : 0 ≤ ell d := by unfold ell; have := Real.log_nonneg (show (1:ℝ) ≤ 9 * d by linarith); linarith
  calc C * ell d ^ n ≤ |C| * ell d ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (3 * Real.log d) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell0 hell n) (abs_nonneg C)
    _ ≤ d := h1

end SparseKeith
