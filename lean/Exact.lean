import CoreKeith
namespace SparseKeith

/-- Integer sums `f 0 + … + f (n-1)`. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isum f n + f n

theorem isum_congr {f g : Nat → Int} : ∀ {n}, (∀ i, i < n → f i = g i) → isum f n = isum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [isum]; rw [isum_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem isum_lin (f g : Nat → Int) : ∀ n,
    isum (fun i => 2 * f i - g i) n = 2 * isum f n - isum g n
  | 0 => by simp [isum]
  | n + 1 => by simp only [isum]; rw [isum_lin f g n]; omega

theorem isum_smul2 (f : Nat → Int) : ∀ n, isum (fun i => 2 * f i) n = 2 * isum f n
  | 0 => by simp [isum]
  | n + 1 => by simp only [isum]; rw [isum_smul2 f n]; omega

theorem isum_tail_zero (F : Nat → Int) (m : Nat) :
    ∀ n, m < n → (∀ q, m < q → q < n → F q = 0) → isum F n = isum F (m + 1)
  | 0, h, _ => by omega
  | n + 1, h, hz => by
    by_cases hm : m < n
    · show isum F n + F n = isum F (m + 1)
      rw [isum_tail_zero F m n hm (fun q h1 h2 => hz q h1 (by omega)), hz n hm (by omega)]
      omega
    · have : n = m := by omega
      subst this; rfl

theorem rsum_cast (f : Nat → Nat) : ∀ n, ((rsum f n : Nat) : Int) = isum (fun i => (f i : Int)) n
  | 0 => rfl
  | n + 1 => by simp only [rsum, isum]; rw [Int.natCast_add, rsum_cast f n]

/-- The coefficients `c_n` of `1/(1 - 2x + x^(d+1))`, by their recurrence. -/
def cc (d : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => 2 * cc d n - (if d ≤ n then cc d (n - d) else 0)
decreasing_by all_goals omega

theorem cc_zero (d : Nat) : cc d 0 = 1 := by rw [cc]
theorem cc_succ (d n : Nat) :
    cc d (n + 1) = 2 * cc d n - (if d ≤ n then cc d (n - d) else 0) := by rw [cc]

variable (d : Nat) (a : Nat → Nat)

/-- digit sum -/
def S : Int := isum (fun j => (a j : Int)) d
/-- previous digit, `a (q-1)`, with `a (-1) = 0` -/
def prev (q : Nat) : Int := if q = 0 then 0 else (a (q - 1) : Int)
/-- coefficients of `P(x) = (1 - 2x + x^(d+1)) K(x)` (0-indexed) -/
def Q (q : Nat) : Int :=
  if q < d then (a q : Int) - 2 * prev a q
  else if q = d then S d a - 2 * (a (d - 1) : Int) else 0

/-- right-hand side of Proposition 2.3 (0-indexed) -/
def R (m : Nat) : Int := isum (fun q => Q d a q * (if q ≤ m then cc d (m - q) else 0)) (d + 1)

/-- partial convolution used for the base cases -/
def T (m : Nat) : Int := isum (fun q => Q d a q * cc d (m - q)) (m + 1)

theorem T_lt : ∀ m, m < d → T d a m = a m
  | 0, h => by
    simp [T, isum, Q, h, prev, cc_zero]
  | m + 1, h => by
    have ih := T_lt m (by omega)
    unfold T at ih ⊢
    have step : isum (fun q => Q d a q * cc d (m + 1 - q)) (m + 1)
        = 2 * isum (fun q => Q d a q * cc d (m - q)) (m + 1) := by
      rw [← isum_smul2]
      apply isum_congr
      intro q hq
      have e : m + 1 - q = (m - q) + 1 := by omega
      rw [e, cc_succ, if_neg (by omega), Int.sub_zero, Int.mul_left_comm]
    show isum _ (m + 1) + Q d a (m + 1) * cc d (m + 1 - (m + 1)) = _
    rw [step, ih]
    simp [Q, h, prev, cc_zero]
    omega


theorem T_d (e : Nat) : T (e + 1) a (e + 1) = S (e + 1) a := by
  have ih := T_lt (e + 1) a e (by omega)
  unfold T at ih ⊢
  have step : isum (fun q => Q (e + 1) a q * cc (e + 1) (e + 1 - q)) (e + 1)
      = 2 * isum (fun q => Q (e + 1) a q * cc (e + 1) (e - q)) (e + 1) := by
    rw [← isum_smul2]
    apply isum_congr
    intro q hq
    have h' : e + 1 - q = (e - q) + 1 := by omega
    rw [h', cc_succ, if_neg (by omega), Int.sub_zero, Int.mul_left_comm]
  show isum _ (e + 1) + Q (e + 1) a (e + 1) * cc (e + 1) (e + 1 - (e + 1)) = _
  rw [step, ih]
  simp [Q, cc_zero]
  omega

theorem R_eq_T (m : Nat) (hm : m ≤ d) : R d a m = T d a m := by
  unfold R T
  rw [isum_tail_zero _ m (d + 1) (by omega) (fun q h1 _ => by simp [show ¬ q ≤ m by omega])]
  apply isum_congr
  intro q hq
  simp [show q ≤ m by omega]

theorem R_rec (m : Nat) (hm : d ≤ m) : R d a (m + 1) = 2 * R d a m - R d a (m - d) := by
  unfold R
  rw [← isum_lin]
  apply isum_congr
  intro q hq
  have h1 : q ≤ m + 1 := by omega
  have h2 : q ≤ m := by omega
  have e : m + 1 - q = (m - q) + 1 := by omega
  rw [if_pos h1, if_pos h2, e, cc_succ]
  by_cases h3 : q ≤ m - d
  · rw [if_pos (show d ≤ m - q by omega), if_pos h3, show m - q - d = m - d - q by omega,
      Int.mul_sub, Int.mul_left_comm]
  · rw [if_neg (show ¬ d ≤ m - q by omega), if_neg h3]
    simp [Int.mul_left_comm]

/-- **Proposition 2.3** (0-indexed): `K(m) = Σ_q Q_q · c_(m-q)` for every `m`. -/
theorem keith_exact (e : Nat) : ∀ m, (keith (e + 1) a m : Int) = R (e + 1) a m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m < e + 1
    · rw [keith_of_lt _ _ h1, R_eq_T _ _ _ (by omega), T_lt _ _ _ h1]
    · by_cases h2 : m = e + 1
      · subst h2
        rw [R_eq_T _ _ _ (Nat.le_refl _), T_d, keith_eq_sum _ _ (Nat.le_refl _), rsum_cast]
        unfold S
        apply isum_congr
        intro j hj
        rw [show e + 1 - (e + 1) + j = j by omega, keith_of_lt _ _ hj]
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        have hn : e + 1 ≤ n := by omega
        have hr := keith_rec (e + 1) a hn
        have hr' : ((keith (e + 1) a (n + 1) : Nat) : Int)
            = 2 * (keith (e + 1) a n : Int) - (keith (e + 1) a (n - (e + 1)) : Int) := by
          omega
        rw [hr', ih n (by omega), ih (n - (e + 1)) (by omega), R_rec _ _ _ hn]

end SparseKeith
