import Mathlib
import Sec4e
open Finset Real
namespace SparseKeith

/-- `L = C3 · (1 + log 9d)` -/
noncomputable def Lc (d : ℕ) : ℝ := C3 * (1 + Real.log (9 * d))

/-- next cutoff -/
noncomputable def nxt (d S0 P : ℕ) : ℕ :=
  max (P + 1) (⌈(Real.log 56 + Lc d * A3 P S0) / Real.log 2⌉₊ + 1)

/-- cutoffs `P_0 = 1, P_(i+1) = nxt P_i` -/
noncomputable def cut (d S0 : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => nxt d S0 (cut d S0 i)

theorem cut_mono (d S0 : ℕ) {i j : ℕ} (h : i ≤ j) : cut d S0 i ≤ cut d S0 j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by show cut d S0 j ≤ nxt d S0 (cut d S0 j); unfold nxt; omega)

theorem C3_pos : 0 < C3 := by
  unfold C3; have := Real.log_pos (show (1:ℝ) < 10 by norm_num)
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num); positivity

theorem Lc_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Lc d := by
  unfold Lc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 ≤ Real.log (9 * d) := Real.log_nonneg (by linarith)
  have := C3_pos; positivity

theorem A3_mono {P P' S0 : ℕ} (h : P ≤ P') : A3 P S0 ≤ A3 P' S0 := by
  unfold A3
  have : (P : ℝ) ≤ P' := by exact_mod_cast h
  have := Real.log_pos (show (1:ℝ) < 20 by norm_num); nlinarith

theorem small_mono {S0 d P P' : ℕ} (h : P ≤ P') (hs : S0 * 2 ^ P' < 5 ^ (d - P')) :
    S0 * 2 ^ P < 5 ^ (d - P) := by
  calc S0 * 2 ^ P ≤ S0 * 2 ^ P' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
    _ < 5 ^ (d - P') := hs
    _ ≤ 5 ^ (d - P) := Nat.pow_le_pow_right (by norm_num) (by omega)

variable (d : ℕ) (a : ℕ → ℕ)

/-- `|Λ(P)| > exp(−L·A3(P))` for small `P`. -/
theorem lam_big (t : ℕ) {P S0 : ℕ} (hdig : ∀ j, a j ≤ 9) (h0 : 1 ≤ a 0) (hP : 1 ≤ P) (hPd : P ≤ d)
    (hd2 : 2 ≤ d) (htd : 2 * d ≤ t) (ht9 : t < 9 * d) (hS0 : ∑ j ∈ range d, a j ≤ S0)
    (hsmall : S0 * 2 ^ P < 5 ^ (d - P)) :
    Real.exp (-(Lc d * A3 P S0)) < |Lam d a t P| := by
  have hL : Lam d a t P ≠ 0 := by
    intro h
    have := lam_ne_zero d a t hP hPd (by omega) h0 h
    have : (∑ j ∈ range d, a j) * 2 ^ P ≤ S0 * 2 ^ P := Nat.mul_le_mul_right _ hS0
    omega
  have hlow := lam_lower d a t hdig h0 hP hPd hd2 (by omega) ht9 hS0 hL
  have hpos : 0 < |Lam d a t P| := abs_pos.mpr hL
  rw [← Real.exp_log hpos]
  apply Real.exp_lt_exp.mpr
  unfold Lc; linarith

/-- **Step of the induction**: the first nonzero digit after a small cutoff lies before `nxt`. -/
theorem step (t : ℕ) {P S0 p : ℕ} {δ : ℝ} (hdig : ∀ j, a j ≤ 9) (h0 : 1 ≤ a 0) (hP : 1 ≤ P)
    (hPd : P ≤ d) (hd2 : 2 ≤ d) (htd : 2 * d ≤ t) (ht9 : t < 9 * d) (hS0 : ∑ j ∈ range d, a j ≤ S0)
    (hsmall : S0 * 2 ^ P < 5 ^ (d - P)) (hΛ : |Lam d a t d| ≤ 2 * δ)
    (hδ : 2 * δ ≤ Real.exp (-(Lc d * A3 P S0)) / 2)
    (hPp : P ≤ p) (hpd : p < d) (hz : ∀ j, P ≤ j → j < p → a j = 0) :
    p < nxt d S0 P := by
  have hb := lam_big d a t hdig h0 hP hPd hd2 htd ht9 hS0 hsmall
  have hdiff := lam_diff d a t hdig h0 hP hPp hpd.le hz
  set x := Lc d * A3 P S0
  have h1 : Real.exp (-x) < 28 * (1 / 2) ^ p + 2 * δ := by
    have := abs_sub_abs_le_abs_sub (Lam d a t P) (Lam d a t d)
    linarith
  have h2 : Real.exp (-x) / 2 < 28 * (1 / 2) ^ p := by linarith
  have h3 : (2 : ℝ) ^ p < 56 * Real.exp x := by
    rw [Real.exp_neg] at h2
    have hx : 0 < Real.exp x := Real.exp_pos x
    have hp2 : (0 : ℝ) < 2 ^ p := by positivity
    rw [one_div, inv_pow] at h2
    have := mul_lt_mul_of_pos_right h2 (mul_pos hx hp2)
    field_simp at this; linarith
  have h4 : (p : ℝ) * Real.log 2 < Real.log 56 + x := by
    have := Real.log_lt_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos x).ne', Real.log_exp] at this
    exact this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : (p : ℝ) < (Real.log 56 + x) / Real.log 2 := by rw [lt_div_iff₀ hl2]; linarith
  have h6 : p < ⌈(Real.log 56 + x) / Real.log 2⌉₊ := Nat.lt_ceil.mpr h5
  show p < max (P + 1) (⌈(Real.log 56 + x) / Real.log 2⌉₊ + 1)
  omega

/-- **Final contradiction** once the tail after a small cutoff is zero. -/
theorem final (t : ℕ) {P S0 : ℕ} {δ : ℝ} (hdig : ∀ j, a j ≤ 9) (h0 : 1 ≤ a 0) (hP : 1 ≤ P)
    (hPd : P ≤ d) (hd2 : 2 ≤ d) (htd : 2 * d ≤ t) (ht9 : t < 9 * d) (hS0 : ∑ j ∈ range d, a j ≤ S0)
    (hsmall : S0 * 2 ^ P < 5 ^ (d - P)) (hΛ : |Lam d a t d| ≤ 2 * δ)
    (hfin : 28 * (1 / 2) ^ d + 2 * δ ≤ Real.exp (-(Lc d * A3 P S0)) / 2)
    (hz : ∀ j, P ≤ j → j < d → a j = 0) : False := by
  have hb := lam_big d a t hdig h0 hP hPd hd2 htd ht9 hS0 hsmall
  have hdiff := lam_diff d a t hdig h0 hP hPd le_rfl hz
  have := abs_sub_abs_le_abs_sub (Lam d a t P) (Lam d a t d)
  have hpos := Real.exp_pos (-(Lc d * A3 P S0))
  linarith

/-- number of nonzero digits below `P` -/
def cnt (P : ℕ) : ℕ := ((range P).filter (fun j => a j ≠ 0)).card

/-- **The induction of Section 4.3** and the conclusion. -/
theorem no_sparse (t k S0 : ℕ) {δ : ℝ} (hdig : ∀ j, a j ≤ 9) (h0 : 1 ≤ a 0) (hd2 : 2 ≤ d)
    (htd : 2 * d ≤ t) (ht9 : t < 9 * d) (hS0 : ∑ j ∈ range d, a j ≤ S0)
    (hsparse : cnt a d ≤ k) (hΛ : |Lam d a t d| ≤ 2 * δ)
    (hcutd : cut d S0 k ≤ d) (hsmall : S0 * 2 ^ (cut d S0 k) < 5 ^ (d - cut d S0 k))
    (hfin : 28 * (1 / 2) ^ d + 2 * δ ≤ Real.exp (-(Lc d * A3 (cut d S0 k) S0)) / 2) : False := by
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at ht9
    · exact h
  have hcut1 : ∀ i, 1 ≤ cut d S0 i := fun i => (cut_mono d S0 (Nat.zero_le i)).trans' (by simp [cut])
  have hδ0 : 0 ≤ 2 * δ := (abs_nonneg _).trans hΛ
  -- conditions for every i ≤ k
  have cond : ∀ i, i ≤ k → cut d S0 i ≤ d ∧ S0 * 2 ^ (cut d S0 i) < 5 ^ (d - cut d S0 i) ∧
      2 * δ ≤ Real.exp (-(Lc d * A3 (cut d S0 i) S0)) / 2 := by
    intro i hi
    have hm := cut_mono d S0 hi
    refine ⟨hm.trans hcutd, small_mono hm hsmall, ?_⟩
    have hA := A3_mono (S0 := S0) hm
    have hLn := Lc_nonneg hd
    have : Real.exp (-(Lc d * A3 (cut d S0 k) S0)) ≤ Real.exp (-(Lc d * A3 (cut d S0 i) S0)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have : (0 : ℝ) ≤ 28 * (1 / 2) ^ d := by positivity
    linarith
  have inv : ∀ i, i ≤ k → (∀ j, cut d S0 i ≤ j → j < d → a j = 0) ∨ i + 1 ≤ cnt a (cut d S0 i) := by
    intro i
    induction i with
    | zero =>
      intro _; right
      simp only [cnt, cut]
      have : (range 1).filter (fun j => a j ≠ 0) = {0} := by
        ext j; simp; intro h; subst h; omega
      rw [this]; simp
    | succ i ih =>
      intro hi
      obtain ⟨c1, c2, c3⟩ := cond i (by omega)
      by_cases htail : ∀ j, cut d S0 (i + 1) ≤ j → j < d → a j = 0
      · left; exact htail
      · right
        push_neg at htail
        obtain ⟨j0, hj0a, hj0b, hj0c⟩ := htail
        have hle : cut d S0 i ≤ cut d S0 (i + 1) := cut_mono d S0 (Nat.le_succ i)
        have hex : ∃ j, cut d S0 i ≤ j ∧ j < d ∧ a j ≠ 0 := ⟨j0, hle.trans hj0a, hj0b, hj0c⟩
        rcases ih (by omega) with hz | hc
        · exact absurd (hz j0 (hle.trans hj0a) hj0b) hj0c
        · classical
          let p := Nat.find hex
          have hp := Nat.find_spec hex
          have hmin : ∀ j, cut d S0 i ≤ j → j < p → a j = 0 := by
            intro j h1 h2
            by_contra hne
            exact Nat.find_min hex h2 ⟨h1, by omega, hne⟩
          have hlt := step d a t hdig h0 (hcut1 i) c1 hd2 htd ht9 hS0 c2 hΛ c3 hp.1 hp.2.1 hmin
          have hsub : (range (cut d S0 i)).filter (fun j => a j ≠ 0) ⊂
              (range (cut d S0 (i + 1))).filter (fun j => a j ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨p, ?_, ?_⟩
              · simp only [mem_filter, mem_range]; exact ⟨hlt, hp.2.2⟩
              · simp only [mem_filter, mem_range, not_and]; intro h; omega
            · intro x; simp only [mem_filter, mem_range]; intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          have := Finset.card_lt_card hsub
          unfold cnt at hc ⊢
          omega
  obtain ⟨c1, c2, c3⟩ := cond k le_rfl
  rcases inv k le_rfl with hz | hc
  · exact final d a t hdig h0 (hcut1 k) c1 hd2 htd ht9 hS0 c2 hΛ hfin hz
  · have : cnt a (cut d S0 k) ≤ cnt a d := by
      unfold cnt; apply card_le_card; intro x; simp only [mem_filter, mem_range]
      intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    omega

end SparseKeith
