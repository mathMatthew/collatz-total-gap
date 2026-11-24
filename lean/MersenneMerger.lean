import Verified

namespace MersenneMerger
open DivergenceVerification (iterate step)

private theorem iterate_add (a b n : Nat) :
    iterate (a+b) n = iterate b (iterate a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

/-- The first k steps of a positive multiple of 2^k minus one. -/
theorem initial_run (k a : Nat) (ha : 0 < a) :
    iterate k (2^k * a - 1) = 3^k * a - 1 := by
  induction k generalizing a with
  | zero => simp [iterate]
  | succ k ih =>
    have hp : 0 < 3^k * a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    rw [Nat.pow_succ 2, Nat.mul_assoc, iterate, ih (2*a) (by omega),
      Nat.pow_succ 3]
    rw [show 3^k * (2*a) = 2*(3^k*a) by ac_rfl,
      show 3^k * 3 * a = 3*(3^k*a) by ac_rfl]
    simp only [step]
    split <;> omega

private theorem residue (k : Nat) : 3^(2*k+1) % 4 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.pow_add]
    omega

private theorem final_steps (v : Nat) (hv : v % 4 = 3) :
    iterate 2 (v*3-1) = (v*3-1)/4 ∧ iterate 2 (v-1) = (v*3-1)/4 := by
  have large₁ : step (v*3-1) = (v*3-1)/2 := by simp [step, show (v*3-1)%2 = 0 by omega]
  have large₂ : step ((v*3-1)/2) = (v*3-1)/4 := by
    simp only [step, ite_eq_left (show (v*3-1)/2%2 = 0 by omega)]
    omega
  have small₁ : step (v-1) = (v-1)/2 := by simp [step, show (v-1)%2 = 0 by omega]
  have small₂ : step ((v-1)/2) = (v*3-1)/4 := by
    simp only [step, ite_eq_right (show ¬ (v-1)/2%2 = 0 by omega)]
    omega
  exact ⟨(congrArg step large₁).trans large₂, (congrArg step small₁).trans small₂⟩

/-- If the state after the odd run is divisible by four, the start
    and its half rounded down meet after two further steps on each path. -/
theorem two_halvings_meeting (k u : Nat) (hu : 0 < u)
    (h : (3^(k+1)*u)%4 = 1) :
    iterate ((k+1)+2) (2^(k+1)*u-1) = iterate (k+2) (2^k*u-1) := by
  have hp : 3^(k+1)*u = (3^k*u)*3 := by rw [Nat.pow_succ]; ac_rfl
  rw [hp] at h
  obtain ⟨hl, hs⟩ := final_steps (3^k*u) (by omega)
  rw [iterate_add (k+1) 2, iterate_add k 2, initial_run _ _ hu, initial_run _ _ hu, hp]
  exact hl.trans hs.symm

private theorem run (k : Nat) : iterate k (2^k-1) = 3^k-1 := by
  simpa only [Nat.mul_one] using initial_run k 1 (by decide)

/-- The larger and smaller starts reach the stated value one step apart. -/
theorem meeting (m : Nat) (hm : 0 < m) :
    iterate (2*m+2) (4^m-1) = (9^m-1)/4 ∧
    iterate (2*m+1) (2^(2*m-1)-1) = (9^m-1)/4 := by
  let e := 2*m-1
  have hex : 2*m = e+1 := by dsimp [e]; omega
  have hr : 3^e % 4 = 3 := by
    rw [show e = 2*(m-1)+1 by dsimp [e]; omega]
    exact residue _
  have hp₂ : 4^m = 2^(2*m) := (Nat.pow_mul 2 2 m).symm
  have hp₃ : 9^m = 3^(2*m) := (Nat.pow_mul 3 2 m).symm
  obtain ⟨hl, hs⟩ := final_steps (3^e) hr
  constructor
  · rw [hp₂, hp₃, iterate_add (2*m) 2, run, hex, Nat.pow_succ]
    exact hl
  · change iterate (2*m+1) (2^e-1) = _
    rw [hp₃, show 2*m+1 = e+2 by omega, iterate_add e 2, run, hex, Nat.pow_succ]
    exact hs

def ReachesOne (n : Nat) : Prop := ∃ t, iterate t n = 1

private theorem cycle (k : Nat) : iterate (2*k) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, iterate_add, ih]
    decide

private theorem reaches_of_meeting {a b i j : Nat} (meet : iterate i a = iterate j b)
    (hb : ReachesOne b) : ReachesOne a := by
  obtain ⟨t, ht⟩ := hb
  refine ⟨i+(t+j), ?_⟩
  rw [iterate_add i, meet, ← iterate_add, show j+(t+j) = t+2*j by omega,
    iterate_add t, ht, cycle]

/-- Any positive m gives a strictly smaller positive witness with the same tail. -/
theorem no_least_counterexample (m : Nat) (hm : 0 < m) :
    ¬ (¬ ReachesOne (4^m-1) ∧ ∀ b, 0 < b → b < 4^m-1 → ReachesOne b) := by
  intro ⟨hbad, hmin⟩
  obtain ⟨hl, hs⟩ := meeting m hm
  apply hbad
  apply reaches_of_meeting (hl.trans hs.symm)
  apply hmin
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < 2*m-1 by omega)
    change 1 < 2^(2*m-1) at this
    omega
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2*m-1 < 2*m by omega)
    change 2^(2*m-1)-1 < (2^2)^m-1
    rw [← Nat.pow_mul]
    have := Nat.two_pow_pos (2*m-1)
    omega

/-- A candidate whose odd steps lead to 2*b, one halving before b. -/
def inverseStart (b r : Nat) : Nat := 2^r * ((2*b+1)/3^r) - 1

private theorem two_pow_gap (r : Nat) (hr : 2 ≤ r) : 2*2^r < 3^r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ 3]
    omega

/-- Divisibility ensures that the candidate is positive, strictly smaller,
    and reaches b after r odd steps and one even step. -/
theorem inverse_meeting (b r : Nat) (hr : 2 ≤ r) (hd : 3^r ∣ 2*b+1) :
    0 < inverseStart b r ∧ inverseStart b r < b ∧
    iterate (r+1) (inverseStart b r) = b := by
  obtain ⟨u, hu⟩ := hd
  have pos : 0 < u := by
    cases u with
    | zero => simp at hu
    | succ => omega
  have h₃ := Nat.pow_pos (by decide : 0 < 3) (n := r)
  have quot : (2*b+1)/3^r = u := by rw [hu]; simp [h₃]
  have h₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < r by omega)
  have small := Nat.mul_lt_mul_of_pos_right (two_pow_gap r hr) pos
  rw [Nat.mul_assoc] at small
  have big := Nat.mul_le_mul_left (2^r) (show 1 ≤ u by omega)
  simp only [Nat.mul_one] at big
  simp only [inverseStart, quot]
  refine ⟨by omega, by omega, ?_⟩
  rw [iterate, initial_run r u pos, ← hu]
  simp [step]

private theorem four_power_factor (s t : Nat) :
    ∃ u : Nat, 4^(3^s*t) = 3*3^s*u+1 := by
  induction s with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ t ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨4*u+1, by rw [Nat.pow_succ, hu]; omega⟩
  | succ s ih =>
    obtain ⟨u, hu⟩ := ih
    let c := 3^s*u
    refine ⟨u*(1+3*c+3*c*c), ?_⟩
    rw [show 3^(s+1)*t = (3^s*t)*3 by rw [Nat.pow_succ]; ac_rfl,
      Nat.pow_mul, hu, Nat.pow_succ 3 s]
    dsimp [c]
    grind

/-- For m divisible by 3^s with s positive, the smaller Mersenne start
    itself has a smaller predecessor reaching it in s+2 steps. -/
theorem companion_predecessor (m s : Nat) (hm : 0 < m) (hs : 0 < s) (hd : 3^s ∣ m) :
    let b := 2^(2*m-1)-1
    0 < inverseStart b (s+1) ∧ inverseStart b (s+1) < b ∧
      iterate (s+2) (inverseStart b (s+1)) = b := by
  apply inverse_meeting _ (s+1) (by omega)
  obtain ⟨t, ht⟩ := hd
  obtain ⟨u, hu⟩ := four_power_factor s t
  rw [← ht, ← show 2^(2*m) = 4^m from Nat.pow_mul 2 2 m] at hu
  have he : 2*m = (2*m-1)+1 := by omega
  rw [he, Nat.pow_succ] at hu
  refine ⟨u, ?_⟩
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (2*m-1)
  rw [Nat.mul_comm 3 (3^s)] at hu
  omega

theorem companion_no_least_counterexample (m : Nat) (hm : 0 < m) (hd : 3 ∣ m) :
    let b := 2^(2*m-1)-1
    ¬ (¬ ReachesOne b ∧ ∀ x, 0 < x → x < b → ReachesOne x) := by
  dsimp only
  intro ⟨hbad, hmin⟩
  obtain ⟨pos, small, meet⟩ := companion_predecessor m 1 hm (by decide) hd
  apply hbad
  exact reaches_of_meeting (i := 0) (j := 3) meet.symm (hmin _ pos small)

#print axioms inverse_meeting
#print axioms companion_predecessor
#print axioms companion_no_least_counterexample

#print axioms meeting
#print axioms no_least_counterexample
end MersenneMerger
