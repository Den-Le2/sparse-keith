/-
  Sparse Keith numbers — the part that compiles with core Lean 4 alone
  (no Mathlib). Companion to "Finiteness of Keith numbers with few nonzero digits".

  Verified here:
  * the Keith sequence and its unfolding as a sum,
  * Lemma 2.1:  K(t+1) + K(t-d) = 2·K(t)  for t ≥ d   (0-indexed),
  * the divisibility core of Lemma 4.2:  10^e·A = 2^f·B → 5^e ∣ B.
-/

namespace SparseKeith

/-- `rsum f n = f 0 + … + f (n-1)`. -/
def rsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem rsum_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) →
    rsum f n = rsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rsum]
    rw [rsum_congr (fun i hi => h i (by omega)), h n (by omega)]

/-- Shift: `f 0 + … + f n = (f 1 + … + f n) + f 0`. -/
theorem rsum_succ' (f : Nat → Nat) : ∀ n, rsum f (n + 1) = rsum (fun i => f (i + 1)) n + f 0
  | 0 => by simp [rsum]
  | n + 1 => by
    rw [rsum, rsum_succ' f n, rsum]
    omega

/-- Sum of `f j` over `j < k`, where `f` may use the proof `j < k`
(needed so that the recursive definition of `keith` terminates). -/
def sumFin : (k : Nat) → ((j : Nat) → j < k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun j hj => f j (Nat.lt_succ_of_lt hj)) + f k (Nat.lt_succ_self k)

theorem sumFin_eq_rsum (g : Nat → Nat) : ∀ k, sumFin k (fun j _ => g j) = rsum g k
  | 0 => rfl
  | k + 1 => by simp only [sumFin, rsum, sumFin_eq_rsum g k]

/-- The Keith sequence, 0-indexed: `a 0, …, a (d-1)`, then each term is the
sum of the previous `d` terms. -/
def keith (d : Nat) (a : Nat → Nat) (n : Nat) : Nat :=
  if h : n < d then a n
  else sumFin d (fun j _ => keith d a (n - d + j))
decreasing_by omega

theorem keith_of_lt (d : Nat) (a : Nat → Nat) {n : Nat} (h : n < d) :
    keith d a n = a n := by
  rw [keith, dif_pos h]

theorem keith_eq_sum (d : Nat) (a : Nat → Nat) {n : Nat} (h : d ≤ n) :
    keith d a n = rsum (fun j => keith d a (n - d + j)) d := by
  rw [keith, dif_neg (by omega)]
  exact sumFin_eq_rsum (fun j => keith d a (n - d + j)) d

/-- **Lemma 2.1** (0-indexed): for `t ≥ d`, `K(t+1) + K(t-d) = 2·K(t)`. -/
theorem keith_rec (d : Nat) (a : Nat → Nat) {t : Nat} (ht : d ≤ t) :
    keith d a (t + 1) + keith d a (t - d) = 2 * keith d a t := by
  have h1 : keith d a (t + 1) = rsum (fun i => keith d a (t - d + (i + 1))) d := by
    rw [keith_eq_sum d a (show d ≤ t + 1 by omega)]
    exact rsum_congr (fun i _ => by congr 1; omega)
  have h2 : keith d a t = rsum (fun i => keith d a (t - d + i)) d :=
    keith_eq_sum d a ht
  have h3 := rsum_succ' (fun i => keith d a (t - d + i)) d
  have h4 : rsum (fun i => keith d a (t - d + i)) (d + 1)
      = rsum (fun i => keith d a (t - d + i)) d + keith d a (t - d + d) := rfl
  have e : t - d + d = t := Nat.sub_add_cancel ht
  rw [e] at h4
  simp only [Nat.add_zero] at h3
  omega

/-- **Divisibility core of Lemma 4.2**: if `10^e·A = 2^f·B` then `5^e ∣ B`. -/
theorem five_pow_dvd {e f A B : Nat} (h : 5 ^ e * 2 ^ e * A = 2 ^ f * B) :
    5 ^ e ∣ B := by
  have hcop : Nat.Coprime (5 ^ e) (2 ^ f) := Nat.Coprime.pow e f (by decide)
  have hdvd : 5 ^ e ∣ 2 ^ f * B := ⟨2 ^ e * A, by rw [← h, Nat.mul_assoc]⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- With `B > 0`, Lemma 4.2's contradiction: `5^e ≤ B`. -/
theorem five_pow_le {e f A B : Nat} (hB : 0 < B) (h : 5 ^ e * 2 ^ e * A = 2 ^ f * B) :
    5 ^ e ≤ B :=
  Nat.le_of_dvd hB (five_pow_dvd h)

/-! Sanity check: 197 → 1, 9, 7, 17, 33, 57, 107, 197. -/
#eval (List.range 8).map (keith 3 (fun i => [1, 9, 7].getD i 0))

end SparseKeith
