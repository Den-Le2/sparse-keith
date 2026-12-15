import Mathlib
import Sec4g
open Finset Real Filter
namespace SparseKeith

/-- relative error from Prop. 3.3 -/
noncomputable def δf (S0 d : ℕ) : ℝ := 810 * S0 * (d : ℝ) ^ 2 / 2 ^ d

/-- **All asymptotic conditions hold for large `d`.** -/
theorem asymptotics (k : ℕ) (hk : 1 ≤ k) : ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 ≤ d ∧ cut d (9 * k) k ≤ d ∧
    (9 * k) * 2 ^ (cut d (9 * k) k) < 5 ^ (d - cut d (9 * k) k) ∧
    28 * (1 / 2 : ℝ) ^ d + 2 * δf (9 * k) d ≤ Real.exp (-(Lc d * A3 (cut d (9 * k) k) (9 * k))) / 2 ∧
    δf (9 * k) d ≤ 1 / 2 ∧
    (9 * k) * 2 ^ (d + 1) < 10 ^ (d - 1) := by
  set S0 := 9 * k with hS0def
  have hS : 1 ≤ S0 := by omega
  have hS' : (1 : ℝ) ≤ S0 := by exact_mod_cast hS
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlS : 0 ≤ Real.log S0 := Real.log_nonneg hS'
  have hK2 : 0 < K2 S0 := by have := K1_pos hS; unfold K2; linarith
  set M := 2 * K2 S0 ^ k with hM
  have hM0 : 0 < M := by positivity
  have hcA := cA_pos hS
  have hC3 := C3_pos
  have h3296 : 0 ≤ Real.log (3296 * S0) := Real.log_nonneg (by linarith)
  have h1620 : 0 ≤ Real.log (1620 * S0) := Real.log_nonneg (by linarith)
  set Cii := (M * Real.log 10 + Real.log S0 + 1) / Real.log 5 with hCiid
  set Ciii := (Real.log (3296 * S0) + 2 + C3 * cA S0 * M) / Real.log 2 with hCiiid
  set Civ := (Real.log (1620 * S0) + 2) / Real.log 2 with hCivd
  set Cv := (Real.log S0 + 3 * Real.log 10 + 1) / Real.log 5 with hCvd
  have hCii : 0 ≤ Cii := by positivity
  have hCiii : 0 ≤ Ciii := by positivity
  have hCiv : 0 ≤ Civ := by positivity
  have hCv : 0 ≤ Cv := by positivity
  obtain ⟨D0, hD0⟩ := ev_polylog (M + Cii + Ciii + Civ + Cv) (k + 2)
  refine ⟨max D0 2, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := le_of_max_le_right hd
  have hd1 : 1 ≤ d := by omega
  have hpoly := hD0 d (le_of_max_le_left hd)
  set lv := ell d with hlv
  have hl := ell_ge_one hd1
  set E := lv ^ (k + 2) with hE
  have hE1 : 1 ≤ E := one_le_pow₀ hl
  have hlE : lv ≤ E := by
    rw [hE]; calc lv = lv ^ 1 := (pow_one lv).symm
      _ ≤ lv ^ (k + 2) := pow_le_pow_right₀ hl (by omega)
  have hlogd := log_le_ell hd1
  have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hE0 : 0 ≤ E := by linarith
  have sumE : (M + Cii + Ciii + Civ + Cv) * E ≤ d := hpoly
  have hpi : M * E ≤ d := by nlinarith [mul_nonneg hCii hE0, mul_nonneg hCiii hE0, mul_nonneg hCiv hE0, mul_nonneg hCv hE0]
  have hpii : Cii * E ≤ d := by nlinarith [mul_nonneg hM0.le hE0, mul_nonneg hCiii hE0, mul_nonneg hCiv hE0, mul_nonneg hCv hE0]
  have hpiii : Ciii * E ≤ d := by nlinarith [mul_nonneg hM0.le hE0, mul_nonneg hCii hE0, mul_nonneg hCiv hE0, mul_nonneg hCv hE0]
  have hpiv : Civ * E ≤ d := by nlinarith [mul_nonneg hM0.le hE0, mul_nonneg hCii hE0, mul_nonneg hCiii hE0, mul_nonneg hCv hE0]
  have hpv : Cv * E ≤ d := by nlinarith [mul_nonneg hM0.le hE0, mul_nonneg hCii hE0, mul_nonneg hCiii hE0, mul_nonneg hCiv hE0]
  -- unpack the divided constants
  have uii : (M * Real.log 10 + Real.log S0 + 1) * E ≤ d * Real.log 5 := by
    have := mul_le_mul_of_nonneg_right hpii hl5.le
    have e : Cii * E * Real.log 5 = (M * Real.log 10 + Real.log S0 + 1) * E := by
      rw [show Cii * E * Real.log 5 = (Cii * Real.log 5) * E by ring, hCiid, div_mul_cancel₀ _ hl5.ne']
    linarith
  have uiii : (Real.log (3296 * S0) + 2 + C3 * cA S0 * M) * E ≤ d * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hpiii hl2.le
    have e : Ciii * E * Real.log 2 = (Real.log (3296 * S0) + 2 + C3 * cA S0 * M) * E := by
      rw [show Ciii * E * Real.log 2 = (Ciii * Real.log 2) * E by ring, hCiiid, div_mul_cancel₀ _ hl2.ne']
    linarith
  have uiv : (Real.log (1620 * S0) + 2) * E ≤ d * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hpiv hl2.le
    have e : Civ * E * Real.log 2 = (Real.log (1620 * S0) + 2) * E := by
      rw [show Civ * E * Real.log 2 = (Civ * Real.log 2) * E by ring, hCivd, div_mul_cancel₀ _ hl2.ne']
    linarith
  have uv : (Real.log S0 + 3 * Real.log 10 + 1) * E ≤ d * Real.log 5 := by
    have := mul_le_mul_of_nonneg_right hpv hl5.le
    have e : Cv * E * Real.log 5 = (Real.log S0 + 3 * Real.log 10 + 1) * E := by
      rw [show Cv * E * Real.log 5 = (Cv * Real.log 5) * E by ring, hCvd, div_mul_cancel₀ _ hl5.ne']
    linarith
  -- the cutoff
  set c := cut d S0 k
  have hck : (c : ℝ) + 1 ≤ M * lv ^ k := by
    have h := cut_le hd1 hS k
    have h1 : 2 * (K2 S0 * lv) ^ k = M * lv ^ k := by rw [mul_pow, hM]; ring
    linarith
  have hlvk : lv ^ k ≤ E := by rw [hE]; exact pow_le_pow_right₀ hl (by omega)
  have hlvk1 : lv ^ k * lv ≤ E := by
    rw [hE, ← pow_succ]; exact pow_le_pow_right₀ hl (by omega)
  have hlvk0 : 0 ≤ lv ^ k := by positivity
  have hc : (c : ℝ) + 1 ≤ M * E := by
    have := mul_le_mul_of_nonneg_left hlvk hM0.le; linarith
  have hcd : c ≤ d := by
    have : (c : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hlogE : Real.log d ≤ E := hlogd.trans hlE
  have hlSE : Real.log S0 ≤ Real.log S0 * E := by
    have := mul_le_mul_of_nonneg_left hE1 hlS; linarith
  refine ⟨hd2, hcd, ?_, ?_, ?_, ?_⟩
  · -- (ii)  S0 · 2^c < 5^(d-c)
    have hreal : ((S0 : ℝ) * 2 ^ c) < (5 : ℝ) ^ (d - c) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Nat.cast_sub hcd]
      have h2 : (c : ℝ) * Real.log 10 ≤ M * Real.log 10 * E := by
        have hl10p : 0 < Real.log 10 := by linarith
        have := mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ M * E by linarith) hl10p.le
        linarith [show M * E * Real.log 10 = M * Real.log 10 * E by ring]
      have e1 : (M * Real.log 10 + Real.log S0 + 1) * E = M * Real.log 10 * E + Real.log S0 * E + E := by ring
      have e2 : (c : ℝ) * Real.log 10 = c * Real.log 2 + c * Real.log 5 := by rw [hl10]; ring
      have e3 : ((d : ℝ) - c) * Real.log 5 = d * Real.log 5 - c * Real.log 5 := by ring
      linarith
    exact_mod_cast hreal
  · -- (iii)
    have hA := A3_le (P := c) hS
    set y := C3 * cA S0 * M * E with hy
    have hLA : Lc d * A3 c S0 ≤ y := by
      have hLc : Lc d = C3 * lv := rfl
      rw [hLc]
      have h1 : C3 * lv * A3 c S0 ≤ C3 * lv * ((c + 1) * cA S0) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      have h2 : ((c : ℝ) + 1) * lv ≤ M * lv ^ k * lv := mul_le_mul_of_nonneg_right hck (by linarith)
      have h3 : M * lv ^ k * lv ≤ M * E := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlvk1 hM0.le
      have h4 : C3 * cA S0 * (((c : ℝ) + 1) * lv) ≤ C3 * cA S0 * (M * E) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      have e : C3 * lv * ((c + 1) * cA S0) = C3 * cA S0 * (((c : ℝ) + 1) * lv) := by ring
      rw [hy]; linarith [show C3 * cA S0 * (M * E) = C3 * cA S0 * M * E by ring]
    have hexp : Real.exp (-y) ≤ Real.exp (-(Lc d * A3 c S0)) := Real.exp_le_exp.mpr (by linarith)
    have hdd : (1 : ℝ) ≤ S0 * (d : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hS' (one_le_pow₀ (by linarith))
    have key : 2 * (28 + 1620 * S0 * (d : ℝ) ^ 2) ≤ 2 ^ d * Real.exp (-y) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        show Real.log (2 ^ d * Real.exp (-y)) = d * Real.log 2 - y by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]; ring]
      have h1 : Real.log (2 * (28 + 1620 * S0 * (d : ℝ) ^ 2)) ≤ Real.log (3296 * S0 * (d : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (3296 * S0 * (d : ℝ) ^ 2) = Real.log (3296 * S0) + 2 * Real.log d := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      have h3296E : Real.log (3296 * S0) ≤ Real.log (3296 * S0) * E := by
        have := mul_le_mul_of_nonneg_left hE1 h3296; linarith
      have e1 : (Real.log (3296 * S0) + 2 + C3 * cA S0 * M) * E
          = Real.log (3296 * S0) * E + 2 * E + y := by rw [hy]; ring
      linarith
    have hlhs : 28 * (1 / 2 : ℝ) ^ d + 2 * δf S0 d = (28 + 1620 * S0 * (d : ℝ) ^ 2) / 2 ^ d := by
      unfold δf; rw [one_div_pow]; ring
    rw [hlhs, div_le_iff₀ (by positivity)]
    have : Real.exp (-y) / 2 * 2 ^ d ≤ Real.exp (-(Lc d * A3 c S0)) / 2 * 2 ^ d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    linarith
  · -- (iv)
    have hdd : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have key : 1620 * S0 * (d : ℝ) ^ 2 ≤ 2 ^ d := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      have h1620E : Real.log (1620 * S0) ≤ Real.log (1620 * S0) * E := by
        have := mul_le_mul_of_nonneg_left hE1 h1620; linarith
      have e1 : (Real.log (1620 * S0) + 2) * E = Real.log (1620 * S0) * E + 2 * E := by ring
      push_cast; linarith
    unfold δf; rw [div_le_iff₀ (by positivity)]; linarith
  · -- (v)
    have hreal : ((S0 : ℝ) * 2 ^ (d + 1)) < (10 : ℝ) ^ (d - 1) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Nat.cast_sub hd1, hl10]
      push_cast
      have hA : 0 ≤ 3 * (Real.log 2 + Real.log 5) := by linarith
      have h10E : 3 * (Real.log 2 + Real.log 5) ≤ 3 * (Real.log 2 + Real.log 5) * E := by
        have := mul_le_mul_of_nonneg_left hE1 hA; linarith
      have uv' := uv
      rw [hl10] at uv'
      have e1 : (Real.log S0 + 3 * (Real.log 2 + Real.log 5) + 1) * E
          = Real.log S0 * E + 3 * (Real.log 2 + Real.log 5) * E + E := by ring
      have e2 : ((d : ℝ) - 1) * (Real.log 2 + Real.log 5)
          = d * Real.log 2 + d * Real.log 5 - Real.log 2 - Real.log 5 := by ring
      have e3 : ((d : ℝ) + 1) * Real.log 2 = d * Real.log 2 + Real.log 2 := by ring
      linarith
    exact_mod_cast hreal

end SparseKeith
