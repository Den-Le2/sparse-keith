import Mathlib
import MainTerm
namespace SparseKeith

section isum_lemmas
variable (f g : ℕ → ℤ)
theorem isum_add : ∀ n, isum (fun i => f i + g i) n = isum f n + isum g n
  | 0 => by simp [isum]
  | n + 1 => by simp only [isum]; rw [isum_add n]; ring
theorem isum_sub : ∀ n, isum (fun i => f i - g i) n = isum f n - isum g n
  | 0 => by simp [isum]
  | n + 1 => by simp only [isum]; rw [isum_sub n]; ring
theorem isum_mul_const (c : ℤ) : ∀ n, isum (fun i => f i * c) n = isum f n * c
  | 0 => by simp [isum]
  | n + 1 => by simp only [isum]; rw [isum_mul_const c n]; ring
theorem isum_abs : ∀ n, |isum f n| ≤ isum (fun i => |f i|) n
  | 0 => by simp [isum]
  | n + 1 => by simp only [isum]; exact (abs_add_le _ _).trans (by linarith [isum_abs n])
theorem isum_le : ∀ n, (∀ i, i < n → f i ≤ g i) → isum f n ≤ isum g n
  | 0, _ => le_rfl
  | n + 1, h => by
    simp only [isum]; linarith [isum_le n (fun i hi => h i (by omega)), h n (by omega)]
theorem isum_nonneg : ∀ n, (∀ i, i < n → 0 ≤ f i) → 0 ≤ isum f n
  | 0, _ => le_rfl
  | n + 1, h => by
    simp only [isum]; linarith [isum_nonneg n (fun i hi => h i (by omega)), h n (by omega)]
end isum_lemmas

variable (d : ℕ) (a : ℕ → ℕ)

theorem isum_prev : ∀ m, isum (prev a) (m + 1) = isum (fun j => (a j : ℤ)) m
  | 0 => by simp [isum, prev]
  | m + 1 => by
    rw [isum, isum_prev m, isum]; simp [prev]

theorem S_nonneg : 0 ≤ S d a := isum_nonneg _ _ (fun i _ => by positivity)

theorem sum_absQ (hd : 1 ≤ d) : isum (fun q => |Q d a q|) (d + 1) ≤ 4 * S d a := by
  have hSd : S d a = isum (fun j => (a j : ℤ)) (d - 1) + a (d - 1) := by
    unfold S; conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rfl
  have hpart : isum (fun j => (a j : ℤ)) (d - 1) ≥ 0 := isum_nonneg _ _ (fun i _ => by positivity)
  have h1 : isum (fun q => |Q d a q|) d ≤ isum (fun q => (a q : ℤ) + 2 * prev a q) d := by
    apply isum_le; intro q hq
    simp only [Q, hq, if_true]
    have : 0 ≤ prev a q := by unfold prev; split_ifs <;> positivity
    rw [abs_le]; constructor <;> linarith [show (0 : ℤ) ≤ a q by positivity]
  have h2 : isum (fun q => (a q : ℤ) + 2 * prev a q) d = S d a + 2 * isum (fun j => (a j : ℤ)) (d - 1) := by
    rw [isum_add]
    have := isum_prev a (d - 1)
    rw [show d - 1 + 1 = d by omega] at this
    have hm := isum_mul_const (prev a) 2 d
    unfold S
    rw [show isum (fun i => 2 * prev a i) d = isum (fun i => prev a i * 2) d from
      isum_congr (fun i _ => by ring), hm, this]; ring
  have h3 : |Q d a d| ≤ S d a := by
    simp only [Q, lt_irrefl, if_false, if_true]
    rw [abs_le]; constructor <;> linarith [show (0 : ℤ) ≤ a (d - 1) by positivity]
  rw [isum]; linarith

/-- **Proposition 3.3 (integer form, 0-indexed).** For `t ≥ 2d+1`:
`4^d · |K(t) − (S·2^(t−d) − W')| ≤ 5·S·t²·2^t`. -/
theorem prop33 (e : ℕ) (t : ℕ) (ht : 2 * (e + 1) + 1 ≤ t) :
    2 ^ (2 * (e + 1)) * |(keith (e + 1) a t : ℤ) - (S (e + 1) a * 2 ^ (t - (e + 1)) - Wp (e + 1) a t)|
      ≤ 5 * S (e + 1) a * (t : ℤ) ^ 2 * 2 ^ t := by
  set d := e + 1 with hdef
  have hd : 1 ≤ d := by omega
  rw [keith_exact a e t]
  -- R t splits into main terms and an error
  have hsplit : R d a t = isum (fun q => Q d a q * 2 ^ (t - q)) (d + 1)
      - isum (fun q => Q d a q * (((t : ℤ) - q - d) * 2 ^ (t - q - d - 1))) (d + 1)
      + isum (fun q => Q d a q * (cc d (t - q) - mt d (t - q))) (d + 1) := by
    unfold R
    rw [← isum_sub, ← isum_add]
    apply isum_congr; intro q hq
    rw [if_pos (by omega)]
    unfold mt
    rw [if_pos (by omega)]
    push_cast [show ((t - q - d : ℕ) : ℤ) = (t : ℤ) - q - d by omega]
    ring
  rw [hsplit, sumA d a hd t (by omega), sumB d a hd t ht]
  set E := isum (fun q => Q d a q * (cc d (t - q) - mt d (t - q))) (d + 1)
  have hE : 2 ^ (2 * d) * |E| ≤ 4 * S d a * (t : ℤ) ^ 2 * 2 ^ t := by
    have h1 := isum_abs (fun q => Q d a q * (cc d (t - q) - mt d (t - q))) (d + 1)
    have h2 : isum (fun q => |Q d a q * (cc d (t - q) - mt d (t - q))|) (d + 1) * 2 ^ (2 * d)
        ≤ isum (fun q => |Q d a q|) (d + 1) * ((t : ℤ) ^ 2 * 2 ^ t) := by
      rw [← isum_mul_const, ← isum_mul_const]
      apply isum_le; intro q hq
      obtain ⟨h0, hb⟩ := cc_second_order d (t - q)
      have hq2 : ((t - q : ℕ) : ℤ) ^ 2 * 2 ^ (t - q) ≤ (t : ℤ) ^ 2 * 2 ^ t := by
        have : ((t - q : ℕ) : ℤ) ≤ t := by omega
        have hp : (2 : ℤ) ^ (t - q) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
        have h0' : (0 : ℤ) ≤ ((t - q : ℕ) : ℤ) := by positivity
        have hsq : ((t - q : ℕ) : ℤ) ^ 2 ≤ (t : ℤ) ^ 2 := pow_le_pow_left₀ h0' this 2
        exact mul_le_mul hsq hp (by positivity) (by positivity)
      rw [abs_mul, abs_of_nonneg h0]
      have hQ : 0 ≤ |Q d a q| := abs_nonneg _
      calc |Q d a q| * (cc d (t - q) - mt d (t - q)) * 2 ^ (2 * d)
          = |Q d a q| * (2 ^ (2 * d) * (cc d (t - q) - mt d (t - q))) := by ring
        _ ≤ |Q d a q| * ((t : ℤ) ^ 2 * 2 ^ t) := mul_le_mul_of_nonneg_left (hb.trans hq2) hQ
    have h3 := sum_absQ d a hd
    have hp : (0 : ℤ) ≤ (t : ℤ) ^ 2 * 2 ^ t := by positivity
    have hp2 : (0 : ℤ) < 2 ^ (2 * d) := by positivity
    calc 2 ^ (2 * d) * |E| ≤ 2 ^ (2 * d) * isum (fun q => |Q d a q * (cc d (t - q) - mt d (t - q))|) (d + 1) :=
          mul_le_mul_of_nonneg_left h1 hp2.le
      _ ≤ isum (fun q => |Q d a q|) (d + 1) * ((t : ℤ) ^ 2 * 2 ^ t) := by linarith
      _ ≤ 4 * S d a * ((t : ℤ) ^ 2 * 2 ^ t) := mul_le_mul_of_nonneg_right h3 hp
      _ = 4 * S d a * (t : ℤ) ^ 2 * 2 ^ t := by ring
  have hmid : 2 ^ (2 * d) * (((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1)) ≤ S d a * (t : ℤ) ^ 2 * 2 ^ t := by
    have e1 : (2 : ℤ) ^ (2 * d) * 2 ^ (t - 2 * d - 1) * 2 = 2 ^ t := by
      rw [← pow_add, ← pow_succ, show 2 * d + (t - 2 * d - 1) + 1 = t by omega]
    have hS := S_nonneg d a
    have h0 : (0 : ℤ) ≤ (t : ℤ) - 2 * d := by omega
    have htt : (t : ℤ) - 2 * d ≤ (t : ℤ) ^ 2 * 2 := by nlinarith
    have hpow : (0 : ℤ) < 2 ^ (t - 2 * d - 1) := by positivity
    calc 2 ^ (2 * d) * (((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1))
        = ((t : ℤ) - 2 * d) * S d a * (2 ^ (2 * d) * 2 ^ (t - 2 * d - 1)) := by ring
      _ ≤ ((t : ℤ) ^ 2 * 2) * S d a * (2 ^ (2 * d) * 2 ^ (t - 2 * d - 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right htt hS
      _ = S d a * (t : ℤ) ^ 2 * 2 ^ t := by rw [← e1]; ring
  have key : (S d a * 2 ^ (t - d) - (Wp d a t + ((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1)) + E)
      - (S d a * 2 ^ (t - d) - Wp d a t) = E - ((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1) := by ring
  rw [key]
  have hp2 : (0 : ℤ) < 2 ^ (2 * d) := by positivity
  have hmid0 : 0 ≤ ((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1) := by
    have hS := S_nonneg d a
    have h0 : (0 : ℤ) ≤ (t : ℤ) - 2 * d := by omega
    have hp : (0 : ℤ) < 2 ^ (t - 2 * d - 1) := by positivity
    exact mul_nonneg (mul_nonneg h0 hS) hp.le
  calc 2 ^ (2 * d) * |E - ((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1)|
      ≤ 2 ^ (2 * d) * (|E| + ((t : ℤ) - 2 * d) * S d a * 2 ^ (t - 2 * d - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hp2.le
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hmid0])
    _ ≤ 5 * S d a * (t : ℤ) ^ 2 * 2 ^ t := by nlinarith

end SparseKeith
