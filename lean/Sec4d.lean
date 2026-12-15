import Mathlib
import Sec4c
open Finset Real
namespace SparseKeith

/-- Absolute logarithmic height of a rational number. -/
noncomputable def ratHeight (x : ℚ) : ℝ := Real.log (max |(x.num : ℝ)| (x.den : ℝ))

/-- **Matveev's theorem** (E. M. Matveev, Izv. Math. 64 (2000); in the form of
Bugeaud–Mignotte–Siksek, Ann. of Math. 163 (2006), Theorem 9), specialised to the
field `K = ℚ` (so `D = 1` and `D²(1 + log D) = 1`).

Hypotheses as in the literature: the `α j` are positive rationals, the `b j` are
integers, `B ≥ max |b j|`, `A j ≥ max (D·h(α j), |log α j|, 0.16)`, and
`Γ = ∏ α_j^(b_j) − 1 ≠ 0`. We additionally assume `α j ≠ 1` and `b j ≠ 0`; these
extra hypotheses only weaken the axiom.

NOT proved here: this is an axiom. -/
axiom matveev (n : ℕ) (α : Fin n → ℚ) (b : Fin n → ℤ) (B : ℝ) (A : Fin n → ℝ)
    (hα : ∀ j, 0 < α j) (hα1 : ∀ j, α j ≠ 1) (hb : ∀ j, b j ≠ 0)
    (hB : ∀ j, |(b j : ℝ)| ≤ B)
    (hA : ∀ j, ratHeight (α j) ≤ A j ∧ |Real.log (α j)| ≤ A j ∧ (0.16 : ℝ) ≤ A j)
    (hΓ : (∏ j, ((α j : ℚ) : ℝ) ^ (b j)) - 1 ≠ 0) :
    Real.log |(∏ j, ((α j : ℚ) : ℝ) ^ (b j)) - 1| >
      -(1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * ∏ j, A j)

/-- The additive form, derived from the axiom: the bound for `Λ = Σ b_j log α_j`
holds with an extra `− log 2`. -/
theorem matveev_add (n : ℕ) (α : Fin n → ℚ) (b : Fin n → ℤ) (B : ℝ) (A : Fin n → ℝ)
    (hα : ∀ j, 0 < α j) (hα1 : ∀ j, α j ≠ 1) (hb : ∀ j, b j ≠ 0)
    (hB : ∀ j, |(b j : ℝ)| ≤ B)
    (hA : ∀ j, ratHeight (α j) ≤ A j ∧ |Real.log (α j)| ≤ A j ∧ (0.16 : ℝ) ≤ A j)
    (hΛ : ∑ j, (b j : ℝ) * Real.log (α j) ≠ 0) :
    Real.log |∑ j, (b j : ℝ) * Real.log (α j)| >
      -(1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * ∏ j, A j) - Real.log 2 := by
  set Λ := ∑ j, (b j : ℝ) * Real.log (α j)
  have hprod : (∏ j, ((α j : ℚ) : ℝ) ^ (b j)) = Real.exp Λ := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl; intro j _
    rw [Real.exp_intCast_mul, Real.exp_log (by exact_mod_cast hα j)]
  have hΓ : (∏ j, ((α j : ℚ) : ℝ) ^ (b j)) - 1 ≠ 0 := by
    rw [hprod]; intro h; apply hΛ
    have : Real.exp Λ = 1 := by linarith
    exact Real.exp_eq_one_iff Λ |>.mp this
  have hM := matveev n α b B A hα hα1 hb hB hA hΓ
  rw [hprod] at hM hΓ
  set M := 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * ∏ j, A j
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h : |Λ| ≤ 1
  · have h1 := Real.abs_exp_sub_one_le h
    have hpos : 0 < |Real.exp Λ - 1| := abs_pos.mpr hΓ
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul (by norm_num) (abs_pos.mpr hΛ).ne'] at h2
    linarith
  · push_neg at h
    have hpos : 0 < Real.log |Λ| := Real.log_pos h
    -- `M ≥ 0`
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; exact absurd (by simp [Λ]) hΛ
      · exact h0
    have hB1 : 1 ≤ B := by
      have h1 := hB ⟨0, hn⟩
      have h2 : (1 : ℝ) ≤ |(b ⟨0, hn⟩ : ℝ)| := by
        have := hb ⟨0, hn⟩
        have : (1 : ℤ) ≤ |b ⟨0, hn⟩| := Int.one_le_abs this
        exact_mod_cast this
      linarith
    have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
    have hA0 : 0 ≤ ∏ j, A j := Finset.prod_nonneg (fun j _ => by linarith [(hA j).2.2])
    have hM0 : 0 ≤ M := by positivity
    linarith

theorem ratHeight_le (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ratHeight ((u : ℚ) / v) ≤ Real.log (max u v) := by
  have e : ((u : ℚ) / v) = Rat.divInt u v := by rw [Rat.divInt_eq_div]; push_cast; rfl
  have hn := Rat.num_dvd (u : ℤ) (b := (v : ℤ)) (by exact_mod_cast hv.ne')
  have hd := Rat.den_dvd (u : ℤ) (v : ℤ)
  rw [← e] at hn hd
  have h1 : |((u : ℚ) / v).num| ≤ u := Int.le_of_dvd (by exact_mod_cast hu) ((abs_dvd _ _).mpr hn)
  have h2 : ((((u : ℚ) / v).den : ℕ) : ℤ) ≤ v := Int.le_of_dvd (by exact_mod_cast hv) hd
  unfold ratHeight
  apply Real.log_le_log
  · exact lt_max_of_lt_right (by exact_mod_cast ((u : ℚ) / v).den_pos)
  · apply max_le_max
    · have : ((|((u : ℚ) / v).num| : ℤ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using this
    · exact_mod_cast h2

theorem ratHeight_nat (n : ℕ) (hn : 0 < n) : ratHeight (n : ℚ) = Real.log n := by
  unfold ratHeight; simp
  rw [max_eq_left (by exact_mod_cast hn)]

theorem log_two_bd : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

theorem log_ten_bd : Real.log 2 < Real.log 10 := Real.log_lt_log (by norm_num) (by norm_num)

end SparseKeith
