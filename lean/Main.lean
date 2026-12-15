import Mathlib
import Prop33
import Sec4h
open Finset Real
namespace SparseKeith

theorem isum_eq_sum (f : ℕ → ℤ) : ∀ n, isum f n = ∑ j ∈ range n, f j
  | 0 => rfl
  | n + 1 => by rw [isum, isum_eq_sum f n, sum_range_succ]

variable (d : ℕ) (a : ℕ → ℕ)

theorem S_cast : ((S d a : ℤ) : ℝ) = Sr d a := by
  unfold S Sr; rw [isum_eq_sum]; push_cast; rfl

theorem Wp_cast (t : ℕ) (ht : 2 * d + 1 ≤ t) :
    ((Wp d a t : ℤ) : ℝ) = 2 ^ (t - d) * ∑ j ∈ range d, (a j : ℝ) * (1 / 2) ^ (j + 1) := by
  unfold Wp; rw [isum_eq_sum]; push_cast; rw [mul_sum]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj
  have := pow_split 2 (by norm_num) (n := t - d) (m := 0) (j := j + 1) (by omega)
  rw [pow_zero, mul_one, show t - d - (j + 1) - 0 = t - d - 1 - j by omega] at this
  rw [mul_left_comm, this]

theorem main_cast (t : ℕ) (ht : 2 * d + 1 ≤ t) :
    (((S d a * 2 ^ (t - d) - Wp d a t : ℤ)) : ℝ) = 2 ^ (t - d) * Yc d a d := by
  push_cast; rw [S_cast, Wp_cast d a t ht]; unfold Yc; ring

theorem N_cast (hd : 1 ≤ d) :
    (((∑ j ∈ range d, a j * 10 ^ (d - 1 - j) : ℕ)) : ℝ) = 10 ^ (d - 1) * Xc a d := by
  rw [scaleX d a hd le_rfl, Nat.sub_self, pow_zero, one_mul]

theorem Xc_lt_ten (hdig : ∀ j, a j ≤ 9) : Xc a d < 10 := by
  unfold Xc
  calc ∑ j ∈ range d, (a j : ℝ) * (1 / 10) ^ j ≤ ∑ j ∈ range d, 9 * (1 / 10 : ℝ) ^ j := by
        apply sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdig j) (by positivity)
    _ = 9 * (((1 / 10 : ℝ) ^ d - 1) / (1 / 10 - 1)) := by rw [← mul_sum, geom_sum_eq (by norm_num)]
    _ < 10 := by
        have : (0 : ℝ) < (1 / 10) ^ d := by positivity
        have e : 9 * (((1 / 10 : ℝ) ^ d - 1) / (1 / 10 - 1)) = 10 - 10 * (1 / 10) ^ d := by ring
        rw [e]; linarith

theorem sum_le_cnt (hdig : ∀ j, a j ≤ 9) : ∑ j ∈ range d, a j ≤ 9 * cnt a d := by
  unfold cnt
  rw [← sum_filter_ne_zero]
  calc ∑ j ∈ (range d).filter (fun j => a j ≠ 0), a j ≤ ∑ _j ∈ (range d).filter (fun j => a j ≠ 0), 9 :=
        sum_le_sum (fun j _ => hdig j)
    _ = 9 * ((range d).filter (fun j => a j ≠ 0)).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Main theorem (digit form).** For each `k`, Keith numbers whose `d` digits contain at most
`k` nonzero digits do not exist once `d` is large enough. Depends on the axiom `matveev`. -/
theorem main_digits (k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ a : ℕ → ℕ, (∀ j, a j ≤ 9) → 1 ≤ a 0 →
    cnt a d ≤ k → ∀ t, keith d a t ≠ ∑ j ∈ range d, a j * 10 ^ (d - 1 - j) := by
  set k' := max k 1
  have hk' : 1 ≤ k' := le_max_right _ _
  obtain ⟨D, hD⟩ := asymptotics k' hk'
  refine ⟨D, fun d hd a hdig h0 hcnt t hK => ?_⟩
  obtain ⟨hd2, hcutd, hsmall, hfin, hδ, hv⟩ := hD d hd
  have hd1 : 1 ≤ d := by omega
  set S0 := 9 * k'
  set N := ∑ j ∈ range d, a j * 10 ^ (d - 1 - j)
  have hcnt' : cnt a d ≤ k' := hcnt.trans (le_max_left _ _)
  have hSle : ∑ j ∈ range d, a j ≤ S0 := (sum_le_cnt d a hdig).trans (by omega)
  have hS1 : 1 ≤ ∑ j ∈ range d, a j :=
    (single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < d))).trans' h0
  -- size of N
  have hNR := N_cast d a hd1
  have hX1 := Xc_ge_one a hd1 h0
  have hX10 := Xc_lt_ten d a hdig
  have hNlo : 10 ^ (d - 1) ≤ N := by
    have : ((10 ^ (d - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [hNR]; push_cast; have : (0:ℝ) < 10 ^ (d - 1) := by positivity
      nlinarith
    exact_mod_cast this
  have hNhi : N < 10 ^ d := by
    have : (N : ℝ) < ((10 ^ d : ℕ) : ℝ) := by
      rw [hNR]; push_cast
      rw [show (10 : ℝ) ^ d = 10 ^ (d - 1) * 10 by rw [← pow_succ, Nat.sub_add_cancel hd1]]
      exact mul_lt_mul_of_pos_left hX10 (by positivity)
    exact_mod_cast this
  -- range of t
  have htd : d ≤ t := by
    by_contra h
    push_neg at h
    rw [keith_of_lt d a h] at hK
    have : 10 ≤ 10 ^ (d - 1) := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hdig t
    omega
  have ht9 : t < 9 * d := m_lt (a := a) hd2 hS1 (by rw [hK]; exact hNhi)
  have ht2 : 2 * d + 1 ≤ t := by
    by_contra h
    push_neg at h
    have h1 := lower_m (a := a) htd (by rw [hK]; exact hNlo)
    have h2 : (∑ j ∈ range d, a j) * 2 ^ (t - d) ≤ S0 * 2 ^ (d + 1) :=
      Nat.mul_le_mul hSle (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  -- main term estimate in real form
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h33 := prop33 a e t ht2
  rw [hK] at h33
  have hY := Yc_ge_half (e + 1) a le_rfl hd1 h0
  have hR := (Int.cast_le (R := ℝ)).mpr h33
  simp only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at hR
  have hM := main_cast (e + 1) a t ht2
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hM
  rw [hM, hNR] at hR
  set Z : ℝ := 2 ^ (t - (e + 1)) with hZ
  set Y := Yc (e + 1) a (e + 1)
  set Sx : ℝ := ((S (e + 1) a : ℤ) : ℝ)
  have hSx : Sx ≤ S0 := by
    show ((S (e + 1) a : ℤ) : ℝ) ≤ S0
    rw [S_cast]; unfold Sr; exact_mod_cast hSle
  have hSx0 : 0 ≤ Sx := by
    show (0 : ℝ) ≤ ((S (e + 1) a : ℤ) : ℝ)
    rw [S_cast]; unfold Sr; positivity
  have ht81 : (t : ℝ) ^ 2 ≤ 81 * ((e + 1 : ℕ) : ℝ) ^ 2 := by
    have : (t : ℝ) ≤ 9 * ((e + 1 : ℕ) : ℝ) := by exact_mod_cast ht9.le
    have h0t : (0 : ℝ) ≤ t := by positivity
    nlinarith
  have hZ0 : 0 < Z := by positivity
  have h2t : (2 : ℝ) ^ t = Z * 2 ^ (e + 1) := by
    rw [hZ, ← pow_add, Nat.sub_add_cancel htd]
  have h2d : (2 : ℝ) ^ (2 * (e + 1)) = 2 ^ (e + 1) * 2 ^ (e + 1) := by rw [two_mul, pow_add]
  have hpd : (0 : ℝ) < 2 ^ (e + 1) := by positivity
  have hmain : |(10 : ℝ) ^ (e + 1 - 1) * Xc a (e + 1) - Z * Y| ≤ δf S0 (e + 1) * (Z * Y) := by
    set D := |(10 : ℝ) ^ (e + 1 - 1) * Xc a (e + 1) - Z * Y|
    have hD0 : 0 ≤ D := abs_nonneg _
    rw [h2t, h2d] at hR
    -- hR : 2^d * 2^d * D ≤ 5 * Sx * t^2 * (Z * 2^d)
    have h1 : 2 ^ (e + 1) * D ≤ 5 * Sx * (t : ℝ) ^ 2 * Z := by
      have : 2 ^ (e + 1) * (2 ^ (e + 1) * D) ≤ 2 ^ (e + 1) * (5 * Sx * (t : ℝ) ^ 2 * Z) := by
        calc (2 : ℝ) ^ (e + 1) * (2 ^ (e + 1) * D) = 2 ^ (e + 1) * 2 ^ (e + 1) * D := by ring
          _ ≤ 5 * Sx * (t : ℝ) ^ 2 * (Z * 2 ^ (e + 1)) := hR
          _ = 2 ^ (e + 1) * (5 * Sx * (t : ℝ) ^ 2 * Z) := by ring
      exact le_of_mul_le_mul_left this hpd
    have h2 : 5 * Sx * (t : ℝ) ^ 2 * Z ≤ 810 * S0 * ((e + 1 : ℕ) : ℝ) ^ 2 * (Z * Y) := by
      have a1 : Sx * (t : ℝ) ^ 2 ≤ S0 * (81 * ((e + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hSx ht81 (by positivity) (by positivity)
      have a2 : (5 : ℝ) * (Sx * (t : ℝ) ^ 2) * Z ≤ 5 * (S0 * (81 * ((e + 1 : ℕ) : ℝ) ^ 2)) * Z := by
        apply mul_le_mul_of_nonneg_right _ hZ0.le; linarith
      have a3 : (5 : ℝ) * (S0 * (81 * ((e + 1 : ℕ) : ℝ) ^ 2)) * Z ≤ 810 * S0 * ((e + 1 : ℕ) : ℝ) ^ 2 * (Z * Y) := by
        have : (0 : ℝ) ≤ S0 * ((e + 1 : ℕ) : ℝ) ^ 2 * Z := by positivity
        nlinarith
      linarith [show (5 : ℝ) * Sx * (t : ℝ) ^ 2 * Z = 5 * (Sx * (t : ℝ) ^ 2) * Z by ring]
    unfold δf
    rw [div_mul_eq_mul_div, le_div_iff₀ hpd]
    linarith [show D * 2 ^ (e + 1) = 2 ^ (e + 1) * D by ring]
  have hΛ := lam_full (e + 1) a t hd1 htd h0 hδ hmain
  exact no_sparse (e + 1) a t k' S0 hdig h0 hd2 (by omega) ht9 hSle hcnt' hΛ hcutd hsmall hfin

end SparseKeith
