import Mathlib
import Sec4d
open Finset Real
namespace SparseKeith

variable (d : ℕ) (a : ℕ → ℕ)

/-- Matveev's constant for `n = 3` times `log 10 · log 2`, doubled to absorb the passage
from the multiplicative to the additive form and the degenerate case `X_P/Y_P = 1`. -/
noncomputable def C3 : ℝ := 2 * (1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (Real.log 10 * Real.log 2))

/-- the height bound used for the third number `X_P / Y_P` -/
noncomputable def A3 (P S0 : ℕ) : ℝ := (P + 1) * Real.log 20 + Real.log S0

theorem Xc_le_ten (hdig : ∀ j, a j ≤ 9) {P : ℕ} (hPd : P ≤ d) : Xc a P ≤ 10 := by
  obtain ⟨h1, _⟩ := tailX (d := d) hdig (le_refl P) hPd (fun j h1 h2 => by omega)
  obtain ⟨_, h2⟩ := tailX (d := d) hdig (le_refl 0) (Nat.zero_le d) (fun j h1 h2 => by omega)
  have : Xc a 0 = 0 := by simp [Xc]
  simp at h2; linarith

theorem Yc_le_S {P : ℕ} : Yc d a P ≤ Sr d a := by
  unfold Yc; have : 0 ≤ ∑ j ∈ range P, (a j : ℝ) * (1 / 2) ^ (j + 1) := sum_nonneg (fun _ _ => by positivity)
  linarith

/-- **Matveev applied to `Λ(P)`.** -/
theorem lam_lower (t : ℕ) {P S0 : ℕ} (hdig : ∀ j, a j ≤ 9) (h0 : 1 ≤ a 0) (hP : 1 ≤ P) (hPd : P ≤ d)
    (hd2 : 2 ≤ d) (htd1 : d + 1 ≤ t) (ht9 : t < 9 * d) (hS0 : ∑ j ∈ range d, a j ≤ S0)
    (hL : Lam d a t P ≠ 0) :
    Real.log |Lam d a t P| > -(C3 * (1 + Real.log (9 * d)) * A3 P S0) := by
  have hd : 1 ≤ d := by omega
  have htd : d ≤ t := by omega
  set A := ∑ j ∈ range P, a j * 10 ^ (P - 1 - j) with hA
  set B := (∑ j ∈ range d, a j) * 2 ^ P - ∑ j ∈ range P, a j * 2 ^ (P - 1 - j) with hB
  have hXA : (10 : ℝ) ^ (P - 1) * Xc a P = A := by
    have := scaleX P a hP le_rfl; rw [Nat.sub_self, pow_zero, one_mul] at this; exact this
  have hYB : (2 : ℝ) ^ P * Yc d a P = B := by
    have := scaleY d a (d + P) hP hPd (by omega)
    rw [show d + P - d = P by omega, show P - P = 0 by omega, pow_zero, one_mul] at this; exact this
  have hX1 := Xc_ge_one a hP h0
  have hX10 := Xc_le_ten d a hdig hPd
  have hY := Yc_ge_half d a hPd hd h0
  have hYS : Yc d a P ≤ S0 := by
    have := Yc_le_S d a (P := P)
    have h2 : Sr d a ≤ S0 := by unfold Sr; exact_mod_cast hS0
    linarith
  have hS0pos : (1 : ℝ) ≤ S0 := by
    have h1 := single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < d))
    have : 1 ≤ S0 := by omega
    exact_mod_cast this
  have hApos : 0 < A := by
    have : (0 : ℝ) < A := by rw [← hXA]; positivity
    exact_mod_cast this
  have hBpos : 0 < B := by
    have : (0 : ℝ) < B := by rw [← hYB]; positivity
    exact_mod_cast this
  set u := 2 ^ P * A
  set v := 10 ^ (P - 1) * B
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  set q : ℚ := (u : ℚ) / v with hq
  have hqR : ((q : ℚ) : ℝ) = Xc a P / Yc d a P := by
    rw [hq]; simp only [u, v]; push_cast
    rw [← hXA, ← hYB]
    have : (0 : ℝ) < Yc d a P := by linarith
    field_simp
  have hqpos : 0 < q := by rw [hq]; positivity
  -- bounds on u, v
  have hA10 : (A : ℝ) ≤ 10 ^ P := by
    rw [← hXA, show (10 : ℝ) ^ P = 10 ^ (P - 1) * 10 by rw [← pow_succ, Nat.sub_add_cancel hP]]
    exact mul_le_mul_of_nonneg_left hX10 (by positivity)
  have hBS : (B : ℝ) ≤ S0 * 2 ^ P := by
    rw [← hYB]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hYS (by positivity)
  have hu20 : (u : ℝ) ≤ 20 ^ P * S0 := by
    simp only [u]; push_cast
    rw [show (20 : ℝ) ^ P = 2 ^ P * 10 ^ P by rw [← mul_pow]; norm_num]
    have : (A : ℝ) ≤ 10 ^ P * S0 := by nlinarith [pow_pos (show (0:ℝ) < 10 by norm_num) P]
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) P]
  have hv20 : (v : ℝ) ≤ 20 ^ P * S0 := by
    simp only [v]; push_cast
    rw [show (20 : ℝ) ^ P = 2 ^ P * 10 ^ P by rw [← mul_pow]; norm_num]
    have h1 : (10 : ℝ) ^ (P - 1) ≤ 10 ^ P := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℝ) ≤ B := by positivity
    calc (10 : ℝ) ^ (P - 1) * B ≤ 10 ^ P * (S0 * 2 ^ P) :=
          mul_le_mul h1 hBS h2 (by positivity)
      _ = 2 ^ P * 10 ^ P * S0 := by ring
  have hlog20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hlogS0 : 0 ≤ Real.log S0 := Real.log_nonneg hS0pos
  have hheight : ratHeight q ≤ A3 P S0 := by
    rw [hq]
    refine (ratHeight_le u v hu hv).trans ?_
    have hm : (max (u : ℝ) v) ≤ 20 ^ P * S0 := max_le hu20 hv20
    have hm0 : (0 : ℝ) < max (u : ℝ) v := lt_max_of_lt_left (by exact_mod_cast hu)
    calc Real.log (max (u : ℝ) v) ≤ Real.log (20 ^ P * S0) := Real.log_le_log hm0 hm
      _ = P * Real.log 20 + Real.log S0 := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ A3 P S0 := by unfold A3; nlinarith
  have hlogq : |Real.log (q : ℝ)| ≤ A3 P S0 := by
    rw [hqR, Real.log_div (by linarith) (by linarith)]
    have a1 : 0 ≤ Real.log (Xc a P) := Real.log_nonneg hX1
    have a2 : Real.log (Xc a P) ≤ Real.log 10 := Real.log_le_log (by linarith) hX10
    have b1 : -Real.log 2 ≤ Real.log (Yc d a P) := by
      have := Real.log_le_log (by norm_num) hY
      rw [one_div, Real.log_inv] at this; linarith
    have b2 : Real.log (Yc d a P) ≤ Real.log S0 := Real.log_le_log (by linarith) hYS
    have e : Real.log 10 + Real.log 2 = Real.log 20 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    unfold A3; rw [abs_le]; constructor <;> nlinarith
  -- common constants
  have hl2 : (0.69 : ℝ) < Real.log 2 := log_two_bd
  have hl10 : Real.log 2 < Real.log 10 := log_ten_bd
  have hl2lt1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hell : 1 ≤ 1 + Real.log (9 * d) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 9 * d by linarith); linarith
  have hA3 : 1 ≤ A3 P S0 := by
    unfold A3
    have : (2.7 : ℝ) < Real.log 20 := by
      have h := Real.log_two_gt_d9
      have e : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
        rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
      have h5 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  have h3pow : (1 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  set M3 := 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (9 * d)) *
    (Real.log 10 * Real.log 2 * A3 P S0) with hM3
  have h10b : (2.07 : ℝ) < Real.log 10 := by
    have e : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h5 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hLL : 1 ≤ Real.log 10 * Real.log 2 := by
    have := mul_le_mul h10b.le hl2.le (by norm_num) (by linarith)
    linarith
  have hM3ge : 1 ≤ M3 := by
    have h1 : (1 : ℝ) ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) h3pow
    have h2 : (1 : ℝ) ≤ Real.log 10 * Real.log 2 * A3 P S0 := one_le_mul_of_one_le_of_one_le hLL hA3
    have h12 := one_le_mul_of_one_le_of_one_le h1 hell
    exact one_le_mul_of_one_le_of_one_le h12 h2
  have hgoal : -(C3 * (1 + Real.log (9 * d)) * A3 P S0) = -(2 * M3) := by
    unfold C3; rw [hM3]; ring
  rw [hgoal]
  have hdm1 : ((d : ℤ) - 1) ≠ 0 := by omega
  have htdz : -((t : ℤ) - d) ≠ 0 := by omega
  have hBd : ∀ (z : ℤ), z = (d : ℤ) - 1 ∨ z = -((t : ℤ) - d) → |(z : ℝ)| ≤ 9 * d := by
    intro z hz
    have h1 : (t : ℝ) < 9 * d := by exact_mod_cast ht9
    have h2 : (d : ℝ) ≤ t := by exact_mod_cast htd
    rcases hz with rfl | rfl <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have hA10 : ratHeight ((10 : ℚ)) ≤ Real.log 10 ∧ |Real.log ((10 : ℚ) : ℝ)| ≤ Real.log 10 ∧
      (0.16 : ℝ) ≤ Real.log 10 := by
    have := ratHeight_nat 10 (by norm_num); push_cast at this
    have hc : ((10 : ℚ) : ℝ) = 10 := by norm_num
    refine ⟨le_of_eq (by simpa using this), ?_, by linarith⟩
    rw [hc, abs_of_pos (Real.log_pos (by norm_num))]
  have hA2 : ratHeight ((2 : ℚ)) ≤ Real.log 2 ∧ |Real.log ((2 : ℚ) : ℝ)| ≤ Real.log 2 ∧
      (0.16 : ℝ) ≤ Real.log 2 := by
    have := ratHeight_nat 2 (by norm_num); push_cast at this
    have hc : ((2 : ℚ) : ℝ) = 2 := by norm_num
    refine ⟨le_of_eq (by simpa using this), ?_, by linarith⟩
    rw [hc, abs_of_pos (Real.log_pos (by norm_num))]
  by_cases hq1 : q = 1
  · -- degenerate case: `log (X_P/Y_P) = 0`, a form in two logarithms
    have hlog0 : Real.log ((q : ℚ) : ℝ) = 0 := by rw [hq1]; simp
    have hLam2 : Lam d a t P = ((d : ℤ) - 1 : ℤ) * Real.log ((10 : ℚ) : ℝ)
        + ((-((t : ℤ) - d) : ℤ) : ℝ) * Real.log ((2 : ℚ) : ℝ) := by
      unfold Lam; rw [← hqR, hlog0]; push_cast; ring
    have hM := matveev_add 2 ![(10 : ℚ), 2] ![(d : ℤ) - 1, -((t : ℤ) - d)] (9 * d)
      ![Real.log 10, Real.log 2]
      (by intro j; fin_cases j <;> simp)
      (by intro j; fin_cases j <;> simp)
      (by intro j; fin_cases j
          · exact hdm1
          · exact htdz)
      (by intro j; fin_cases j
          · exact hBd _ (Or.inl rfl)
          · exact hBd _ (Or.inr rfl))
      (by intro j; fin_cases j
          · exact hA10
          · exact hA2)
      (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [← hLam2]; exact hL)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.prod_univ_two] at hM
    rw [← hLam2] at hM
    have key : ∀ Y : ℝ, Real.log |Lam d a t P| > -Y - Real.log 2 → Y ≤ M3 →
        Real.log |Lam d a t P| > -(2 * M3) := by
      intro Y h1 h2; linarith
    refine key _ hM ?_
    have hp : (2 : ℝ) ^ (4.5 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hpos : 0 ≤ (1 + Real.log (9 * d)) * (Real.log 10 * Real.log 2) := by positivity
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (4.5 : ℝ) := by positivity
    have c1 : (1.4 : ℝ) * 30 ^ (2 + 3) ≤ 1.4 * 30 ^ (3 + 3) := by norm_num
    have hc6 : (0 : ℝ) ≤ 1.4 * 30 ^ (3 + 3) := by norm_num
    have step1 : (1.4 : ℝ) * 30 ^ (2 + 3) * (2 : ℝ) ^ (4.5 : ℝ)
        ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * A3 P S0 := by
      calc (1.4 : ℝ) * 30 ^ (2 + 3) * (2 : ℝ) ^ (4.5 : ℝ)
          ≤ 1.4 * 30 ^ (3 + 3) * (2 : ℝ) ^ (4.5 : ℝ) := mul_le_mul_of_nonneg_right c1 h2p
        _ ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) := mul_le_mul_of_nonneg_left hp hc6
        _ ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * A3 P S0 :=
            le_mul_of_one_le_right (by positivity) hA3
    have step2 := mul_le_mul_of_nonneg_right step1 hpos
    simp only [Nat.cast_ofNat]
    calc _ = (1.4 : ℝ) * 30 ^ (2 + 3) * (2 : ℝ) ^ (4.5 : ℝ) *
            ((1 + Real.log (9 * d)) * (Real.log 10 * Real.log 2)) := by ring
      _ ≤ _ := step2
      _ = M3 := by rw [hM3]; ring
  · -- generic case: three logarithms
    have hM := matveev_add 3 ![(10 : ℚ), 2, q] ![(d : ℤ) - 1, -((t : ℤ) - d), 1] (9 * d)
      ![Real.log 10, Real.log 2, A3 P S0]
      (by intro j; fin_cases j <;> simp [hqpos])
      (by intro j; fin_cases j <;> simp [hq1])
      (by intro j; fin_cases j
          · exact hdm1
          · exact htdz
          · simp)
      (by intro j; fin_cases j
          · exact hBd _ (Or.inl rfl)
          · exact hBd _ (Or.inr rfl)
          · simp; linarith)
      (by intro j; fin_cases j
          · exact hA10
          · exact hA2
          · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons]
            exact ⟨hheight, hlogq, by linarith⟩)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        rw [hqR]; push_cast
        intro h; apply hL; unfold Lam; linarith)
    have hsum : ∑ j, ((![(d : ℤ) - 1, -((t : ℤ) - d), 1] j : ℤ) : ℝ) * Real.log ((![(10 : ℚ), 2, q] j : ℚ) : ℝ)
        = Lam d a t P := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [hqR]; push_cast; unfold Lam; ring
    rw [hsum] at hM
    have hprod : ∏ j, (![Real.log 10, Real.log 2, A3 P S0] j) = Real.log 10 * Real.log 2 * A3 P S0 := by
      simp [Fin.prod_univ_three]
    rw [hprod] at hM
    have e : 1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (9 * d)) *
        (Real.log 10 * Real.log 2 * A3 P S0) = M3 := by rw [hM3]; push_cast; ring
    rw [e] at hM
    have h2M : Real.log 2 ≤ M3 := by linarith
    calc Real.log |Lam d a t P| > -M3 - Real.log 2 := hM
      _ ≥ -(2 * M3) := by linarith

end SparseKeith
