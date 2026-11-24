import GeneralMerger

/-
Forward descent read from the parity prefix, with a step window that grows
with the start.  Independent of ReverseRunTransitions and PairDescent.
-/
namespace IndependentMerger
open DivergenceVerification (step iterate oddCount affine_shift)
open GeneralMerger (SmallerMeeting Target endpoint target_iff_residual)

theorem step_pos {n : Nat} (h : 0 < n) : 0 < step n := by
  unfold step; split <;> omega

theorem iterate_pos {n : Nat} (h : 0 < n) (k : Nat) : 0 < iterate k n := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_pos ih

/-- A value below the start at time k forces 3^(odd steps) < 2^k. -/
theorem descent_contracts {k n : Nat} (h : iterate k n < n) :
    3^(oddCount k n) < 2^k := by
  have e := (endpoint k n).1
  have a : 2^k*(iterate k n+1) ≤ 2^k*n := Nat.mul_le_mul_left _ h
  have b : 2^k*n < 2^k*(n+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (Nat.two_pow_pos k)
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans e a) b)

/-- While no earlier value is below the start, each odd step multiplies by
at most (3n+1)/(2n). -/
theorem ratio_bound {n : Nat} (k : Nat) (above : ∀ i, i < k → n ≤ iterate i n) :
    2^k * n^(oddCount k n) * iterate k n ≤ n * (3*n+1)^(oddCount k n) := by
  induction k with
  | zero => simp [iterate, oddCount]
  | succ k ih =>
    have ih := ih (fun i hi => above i (by omega))
    have hx := above k (by omega)
    by_cases h : iterate k n % 2 = 0
    · have he : 2*step (iterate k n) = iterate k n := by
        simp only [step, ite_eq_left h]; omega
      simp only [oddCount, ite_eq_left h, Nat.add_zero, iterate]
      rw [show 2^(k+1) * n^(oddCount k n) * step (iterate k n) =
          2^k * n^(oddCount k n) * (2*step (iterate k n)) by
        rw [Nat.pow_succ]; ac_rfl, he]
      exact ih
    · have he : 2*step (iterate k n) = 3*iterate k n+1 := by
        simp only [step, ite_eq_right h]; omega
      simp only [oddCount, ite_eq_right h, iterate]
      rw [show 2^(k+1) * n^(oddCount k n+1) * step (iterate k n) =
          2^k * n^(oddCount k n) * (n*(2*step (iterate k n))) by
        rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl, he]
      have cross : n*(3*iterate k n+1) ≤ iterate k n*(3*n+1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
          show n*(3*iterate k n) = 3*(n*iterate k n) by ac_rfl,
          show iterate k n*(3*n) = 3*(n*iterate k n) by ac_rfl]
        omega
      calc 2^k * n^(oddCount k n) * (n*(3*iterate k n+1))
          ≤ 2^k * n^(oddCount k n) * (iterate k n*(3*n+1)) :=
            Nat.mul_le_mul_left _ cross
        _ = (2^k * n^(oddCount k n) * iterate k n) * (3*n+1) := by ac_rfl
        _ ≤ (n * (3*n+1)^(oddCount k n)) * (3*n+1) := Nat.mul_le_mul_right _ ih
        _ = n * (3*n+1)^(oddCount k n+1) := by rw [Nat.pow_succ]; ac_rfl

/-- Cross-multiplied form of (1+1/a)^m ≤ a/(a-m), which reads this way for
m < a.  At m = a the statement is 0 ≤ a^(a+1). -/
theorem power_gap (a m : Nat) (h : m ≤ a) : (a+1)^m * (a-m) ≤ a^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    obtain ⟨d, hd⟩ : ∃ d, a = d + (m+1) := ⟨a-(m+1), by omega⟩
    have e1 : a-(m+1) = d := by omega
    have e2 : a-m = d+1 := by omega
    rw [e2] at ih
    rw [e1]
    have small : (a+1)*d ≤ (d+1)*a := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm d a]
      omega
    calc (a+1)^(m+1) * d = (a+1)^m * ((a+1)*d) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (a+1)^m * ((d+1)*a) := Nat.mul_le_mul_left _ small
      _ = ((a+1)^m * (d+1)) * a := by ac_rfl
      _ ≤ a^(m+1) * a := Nat.mul_le_mul_right _ ih
      _ = a^(m+1+1) := by rw [Nat.pow_succ a (m+1)]

/-- Margin test at time k: with m odd steps among the first k,
3^m/2^k < 1 - m/(3n). -/
def Margin (n k : Nat) : Prop :=
  2^k * oddCount k n + 3*n * 3^(oddCount k n) < 3*n * 2^k

instance (n k : Nat) : Decidable (Margin n k) := by unfold Margin; infer_instance

/-- A margin at time k puts some value among the first k below the start. -/
theorem margin_descends {k n : Nat} (hn : 0 < n) (margin : Margin n k) :
    ∃ j, j ≤ k ∧ iterate j n < n := by
  by_cases early : ∃ i, i < k ∧ iterate i n < n
  · obtain ⟨i, hi, lt⟩ := early
    exact ⟨i, by omega, lt⟩
  refine ⟨k, Nat.le_refl k, ?_⟩
  apply Nat.lt_of_not_le
  intro stays
  have above : ∀ i, i < k → n ≤ iterate i n := fun i hi =>
    Nat.le_of_not_lt (fun lt => early ⟨i, hi, lt⟩)
  have r := ratio_bound k above
  unfold Margin at margin
  generalize oddCount k n = m at r margin
  have p2 := Nat.two_pow_pos k
  have pn : 0 < n^m := Nat.pow_pos hn
  have s1 : n * (2^k * n^m) ≤ n * (3*n+1)^m := by
    calc n * (2^k * n^m) = 2^k * n^m * n := by ac_rfl
      _ ≤ 2^k * n^m * iterate k n := Nat.mul_le_mul_left _ stays
      _ ≤ n * (3*n+1)^m := r
  have s2 : 2^k * n^m ≤ (3*n+1)^m := Nat.le_of_mul_le_mul_left s1 hn
  have ml : m ≤ 3*n := by
    apply Nat.le_of_not_lt
    intro big
    have : 3*n * 2^k ≤ 2^k * m := by
      rw [Nat.mul_comm (2^k) m]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt big)
    omega
  have g := power_gap (3*n) m ml
  have s3 : n^m * (2^k * (3*n-m)) ≤ n^m * (3^m * (3*n)) := by
    calc n^m * (2^k * (3*n-m)) = 2^k * n^m * (3*n-m) := by ac_rfl
      _ ≤ (3*n+1)^m * (3*n-m) := Nat.mul_le_mul_right _ s2
      _ ≤ (3*n)^(m+1) := g
      _ = n^m * (3^m * (3*n)) := by rw [Nat.pow_succ, Nat.mul_pow]; ac_rfl
  have s4 : 2^k * (3*n-m) ≤ 3^m * (3*n) := Nat.le_of_mul_le_mul_left s3 pn
  obtain ⟨d, hd⟩ : ∃ d, 3*n = d + m := ⟨3*n-m, by omega⟩
  rw [hd, Nat.add_sub_cancel] at s4
  rw [hd] at margin
  have e1 : 3^m * (d+m) = (d+m) * 3^m := Nat.mul_comm _ _
  have e2 : (d+m) * 2^k = 2^k*d + 2^k*m := by
    rw [Nat.mul_comm, Nat.mul_add]
  rw [e1] at s4
  rw [e2] at margin
  omega

/-- The weaker test with a fixed gap of one: a contracting prefix of
length k with 2^k * (odd steps) < 3n. -/
theorem window_gives_margin {k n : Nat}
    (contracts : 3^(oddCount k n) < 2^k)
    (window : 2^k * oddCount k n < 3*n) : Margin n k := by
  unfold Margin
  generalize oddCount k n = m at contracts window
  have p2 := Nat.two_pow_pos k
  obtain ⟨E, hE⟩ : ∃ E, 2^k = E+1 := ⟨2^k-1, by omega⟩
  rw [hE] at contracts window ⊢
  have s : 3*n * 3^m ≤ 3*n * E := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add (3*n) E 1, Nat.mul_one]
  omega

/-- A margin depends on the start only through its first k parities and
its size, so it passes from r to every r + q*2^k.  Nothing passes downward:
27 + 2^59 has a margin at time 59 and 27 has none there. -/
theorem margin_lift {r k : Nat} (h : Margin r k) (q : Nat) :
    Margin (q*2^k+r) k := by
  unfold Margin at h ⊢
  rw [(affine_shift k q r).2]
  generalize oddCount k r = m at h
  have c : 3^m ≤ 2^k := by
    apply Nat.le_of_not_lt
    intro big
    have := Nat.mul_le_mul_left (3*r) (Nat.le_of_lt big)
    omega
  have s : 3*(q*2^k) * 3^m ≤ 3*(q*2^k) * 2^k := Nat.mul_le_mul_left _ c
  have e : ∀ X, 3*(q*2^k+r) * X = 3*(q*2^k) * X + 3*r * X := by
    intro X; rw [Nat.mul_add, Nat.add_mul]
  rw [e, e]
  omega

/-- The class of 3 modulo 16, as an instance: 3 has a margin at time 4. -/
theorem class3 (q : Nat) : Margin (q*2^4+3) 4 := margin_lift (by decide) q

/-- Induction through residues stops at 27: for every j with 2^j ≤ 27, the
residue of 27 modulo 2^j has no margin within its first j steps, so
`margin_lift` supplies nothing from smaller starts. -/
theorem no_seed_27 : ∀ j : Fin 5, ∀ k : Fin 5, k.val ≤ j.val →
    ¬Margin (27 % 2^j.val) k.val := by decide

/-- At 27 the first value below the start is at time 59 and the first
margin is at time 65. -/
theorem first_margin_27 : (iterate 59 27 < 27 ∧ ∀ k : Fin 59, 27 ≤ iterate k.val 27) ∧
    Margin 27 65 ∧ ∀ k : Fin 65, ¬Margin 27 k.val :=
  ⟨⟨by decide_cbv, by decide_cbv⟩, by decide_cbv, by decide_cbv⟩

/-- No time has a margin. -/
def Residual (n : Nat) : Prop := ∀ k, ¬Margin n k

theorem smaller_of_not_residual {n : Nat} (hn : 0 < n) (h : ¬Residual n) :
    SmallerMeeting n := by
  have ⟨k, margin⟩ : ∃ k, Margin n k :=
    Classical.byContradiction fun no => h fun k m => no ⟨k, m⟩
  obtain ⟨j, _, lt⟩ := margin_descends hn margin
  exact ⟨iterate j n, j, 0, iterate_pos hn j, lt, rfl⟩

/-- Exact remaining proposition after the margin descent and the earlier
residue classes. -/
theorem target_iff_residual_margin : Target ↔
    ∀ n : Nat, 1 < n → n % 4 = 3 → n % 3 ≠ 2 → n % 9 ≠ 4 →
      n % 4374 ≠ 111 → Residual n → SmallerMeeting n := by
  constructor
  · intro full n hn h4 _ _ _ _; exact full n hn (by omega)
  · intro rest
    apply target_iff_residual.mpr
    intro n hn h4 h3 h9 h4374
    by_cases e : Residual n
    · exact rest n hn h4 h3 h9 h4374 e
    · exact smaller_of_not_residual (by omega) e

/-- Without a margin at time k the orbit value there is at least
(n+1)(1 - m/(3n)) - 1. -/
theorem residual_floor {n k : Nat} (h : ¬Margin n k) :
    (3*n - oddCount k n) * (n+1) ≤ 3*n * (iterate k n + 1) := by
  have e := (endpoint k n).1
  unfold Margin at h
  generalize oddCount k n = m at e h
  generalize iterate k n = t at e
  by_cases ml : m ≤ 3*n
  · obtain ⟨d, hd⟩ : ∃ d, 3*n = d + m := ⟨3*n-m, by omega⟩
    have h' : 2^k * d ≤ 3*n * 3^m := by
      have e2 : 3*n * 2^k = 2^k*d + 2^k*m := by
        rw [hd, Nat.mul_comm, Nat.mul_add]
      omega
    rw [show 3*n - m = d by omega]
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    calc 2^k * (d * (n+1)) = (2^k * d) * (n+1) := by ac_rfl
      _ ≤ (3*n * 3^m) * (n+1) := Nat.mul_le_mul_right _ h'
      _ = 3*n * (3^m * (n+1)) := by ac_rfl
      _ ≤ 3*n * (2^k * (t+1)) := Nat.mul_le_mul_left _ e
      _ = 2^k * (3*n * (t+1)) := by ac_rfl
  · rw [show 3*n - m = 0 by omega]; simp

/-- A value below the start at a time without a margin is a near miss:
0 < 2^k - 3^m and 3n(2^k - 3^m) ≤ 2^k m. -/
theorem near_miss {n k : Nat} (h : ¬Margin n k) (lt : iterate k n < n) :
    3^(oddCount k n) < 2^k ∧
    3*n * 2^k ≤ 2^k * oddCount k n + 3*n * 3^(oddCount k n) :=
  ⟨descent_contracts lt, Nat.le_of_not_lt h⟩

/-- The first k steps from 2^k*a-1 are all odd. -/
theorem run_count (k a : Nat) (ha : 0 < a) (j : Nat) (hj : j ≤ k) :
    oddCount j (2^k*a-1) = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨d, hd⟩ : ∃ d, k = j + (d+1) := ⟨k-j-1, by omega⟩
    have split : 2^k*a = 2^j*(2*(2^d*a)) := by
      rw [hd, Nat.pow_add, Nat.pow_succ]; ac_rfl
    have pos : 0 < 2^d*a := Nat.mul_pos (Nat.two_pow_pos d) ha
    have run := MersenneMerger.initial_run j (2*(2^d*a)) (by omega)
    rw [← split] at run
    have odd : iterate j (2^k*a-1) % 2 = 1 := by
      rw [run, show 3^j*(2*(2^d*a)) = 2*(3^j*(2^d*a)) by ac_rfl]
      have : 0 < 3^j*(2^d*a) := Nat.mul_pos (Nat.pow_pos (by decide)) pos
      omega
    simp only [oddCount, ih, odd]
    simp

/-- No fixed time works: for every K some odd start has no margin, and no
value below itself, at any time up to K. -/
theorem margin_time_unbounded (K : Nat) :
    ∃ n : Nat, 1 < n ∧ n % 2 = 1 ∧
      ∀ k, k ≤ K → ¬Margin n k ∧ n ≤ iterate k n := by
  have p : 4 ≤ 2^(K+2) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ K+2 by omega)
    simpa using this
  have even : 2^(K+2) = 2*2^(K+1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨2^(K+2)-1, by omega, by omega, ?_⟩
  intro k hk
  have one : 2^(K+2)-1 = 2^(K+2)*1-1 := by rw [Nat.mul_one]
  have c : oddCount k (2^(K+2)-1) = k := by
    rw [one]; exact run_count (K+2) 1 (by decide) k (by omega)
  have grow : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  have nm : ¬Margin (2^(K+2)-1) k := by
    unfold Margin
    rw [c]
    have := Nat.mul_le_mul_left (3*(2^(K+2)-1)) grow
    omega
  refine ⟨nm, Nat.le_of_not_lt fun lt => ?_⟩
  have := descent_contracts lt
  rw [c] at this
  omega

#print axioms margin_descends
#print axioms descent_contracts
#print axioms window_gives_margin
#print axioms margin_lift
#print axioms no_seed_27
#print axioms first_margin_27
#print axioms residual_floor
#print axioms near_miss
#print axioms target_iff_residual_margin
#print axioms margin_time_unbounded

end IndependentMerger
