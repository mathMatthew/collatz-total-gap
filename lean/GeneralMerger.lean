import MersenneMerger

namespace GeneralMerger
open DivergenceVerification (step iterate oddCount affine_shift residue_bound)

def SmallerMeeting (n : Nat) : Prop :=
  ∃ b i j : Nat, 0 < b ∧ b < n ∧ iterate i n = iterate j b

def Target : Prop := ∀ n : Nat, 1 < n → n % 2 = 1 → SmallerMeeting n

private theorem append_steps (a b n : Nat) :
    iterate (a+b) n = iterate b (iterate a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

/-- A two-halving meeting later on the orbit still gives a smaller start
    if the odd run begins at a value between 1 (exclusive) and 2*n. -/
theorem two_halvings_on_orbit (n a k u : Nat) (hu : 0 < u)
    (start : iterate a n = 2^(k+1)*u-1)
    (lower : 1 < iterate a n) (upper : iterate a n ≤ 2*n)
    (halvings : (3^(k+1)*u)%4 = 1) : SmallerMeeting n := by
  have split : 2^(k+1)*u = 2*(2^k*u) := by rw [Nat.pow_succ]; ac_rfl
  rw [start, split] at lower upper
  refine ⟨2^k*u-1, a+((k+1)+2), k+2, by omega, by omega, ?_⟩
  rw [append_steps, start]
  exact MersenneMerger.two_halvings_meeting k u hu halvings

#print axioms two_halvings_on_orbit

/-- Bounds on the additive term of a parity word, in coordinates x+1. -/
theorem endpoint (i x : Nat) :
    3^(oddCount i x) * (x+1) ≤ 2^i * (iterate i x+1) ∧
    2^i * (iterate i x+1) ≤ 3^(oddCount i x) * x + 3^i := by
  induction i with
  | zero => simp [iterate, oddCount]
  | succ i ih =>
    have hp : 2^i ≤ 3^i := Nat.pow_le_pow_left (by decide) i
    have hp2 := Nat.two_pow_pos i
    by_cases h : iterate i x % 2 = 0
    · have he : 2*(step (iterate i x)+1) = (iterate i x+1)+1 := by
        simp only [step, ite_eq_left h]; omega
      simp only [oddCount, ite_eq_left h, Nat.add_zero, iterate, Nat.pow_succ 2,
        Nat.mul_assoc, he, Nat.pow_succ 3 i]
      rw [Nat.mul_add (2^i) (iterate i x+1), Nat.mul_one]
      omega
    · have he : 2*(step (iterate i x)+1) = 3*(iterate i x+1) := by
        simp only [step, ite_eq_right h]; omega
      simp only [oddCount, ite_eq_right h, iterate, Nat.pow_succ, Nat.mul_assoc, he]
      rw [show 2^i*(3*(iterate i x+1)) = (2^i*(iterate i x+1))*3 by ac_rfl,
        show 3^(oddCount i x)*(3*(x+1)) = (3^(oddCount i x)*(x+1))*3 by ac_rfl,
        show 3^(oddCount i x)*(3*x) = (3^(oddCount i x)*x)*3 by ac_rfl]
      omega

private theorem count_le (i x : Nat) : oddCount i x ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih => unfold oddCount; split <;> omega

/-- If the last i steps from c match an all-odd run from n, c lies in
    the interval [H*n, H*(n+1)), where H is the missing power of three. -/
theorem equal_length_window {i a c : Nat} (ha : 0 < a)
    (meet : iterate i (2^i*a-1) = iterate i c) :
    let n := 2^i*a-1
    let H := 3^(i-oddCount i c)
    H*n ≤ c ∧ c+1 ≤ H*(n+1) := by
  dsimp only
  have p := Nat.mul_pos (Nat.two_pow_pos i) ha
  have p' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n := i)) ha
  have eqn : 2^i*(iterate i c+1) = 3^i*((2^i*a-1)+1) := by
    rw [← meet, MersenneMerger.initial_run i a ha,
      Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    ac_rfl
  have h := endpoint i c
  rw [eqn] at h
  have hf : 3^i = 3^(oddCount i c)*3^(i-oddCount i c) := by
    rw [← Nat.pow_add]; congr 1; have := count_le i c; omega
  have hs := Nat.pow_pos (by decide : 0 < 3) (n := oddCount i c)
  constructor
  · have upper := h.2
    rw [Nat.mul_add, Nat.mul_one] at upper
    have hu : 3^i*(2^i*a-1) ≤ 3^(oddCount i c)*c := by omega
    rw [hf, Nat.mul_assoc] at hu
    exact Nat.le_of_mul_le_mul_left hu hs
  · have lower := h.1
    rw [hf, Nat.mul_assoc] at lower
    exact Nat.le_of_mul_le_mul_left lower hs

/-- A competing start takes d steps and then meets the all-odd run after
    another i steps. Divisibility of n by 3^d forces that start to be ≥ n. -/
theorem no_short_lead {i a b d : Nat} (ha : 0 < a)
    (div : 3^d ∣ 2^i*a-1)
    (meet : iterate i (2^i*a-1) = iterate (d+i) b) :
    2^i*a-1 ≤ b := by
  let n := 2^i*a-1
  let c := iterate d b
  let H := 3^(i-oddCount i c)
  let r := b % 2^d
  let q := b / 2^d
  let B := 3^(oddCount d r)
  let A := 2^d*H
  rw [append_steps] at meet
  obtain ⟨(lo : H*n ≤ c), (hi : c+1 ≤ H*(n+1))⟩ := equal_length_window ha meet
  have bsplit : q*2^d+r = b := Nat.div_add_mod' b (2^d)
  obtain ⟨e, w⟩ := affine_shift d q r
  rw [bsplit] at e w
  have cs : c = q*B + iterate d r := e
  have small : iterate d r < B := residue_bound d r (Nat.mod_lt _ (Nat.two_pow_pos _))
  have divisor : B ∣ n :=
    Nat.dvd_trans (Nat.pow_dvd_pow 3 (count_le d r)) div
  obtain ⟨m, em⟩ := divisor
  have qm : H*m ≤ q := by
    apply Classical.byContradiction
    intro bad
    have less := Nat.mul_le_mul_right B (show q+1 ≤ H*m by omega)
    rw [Nat.add_mul, Nat.one_mul] at less
    rw [em, show H*(B*m) = H*m*B by ac_rfl, cs] at lo
    omega
  have floor : A*m ≤ b := calc
    A*m = (H*m)*2^d := by dsimp [A]; ac_rfl
    _ ≤ q*2^d := Nat.mul_le_mul_right _ qm
    _ ≤ b := by omega
  have cap : B*(b+1) ≤ A*(n+1) := calc
    B*(b+1) = 3^(oddCount d b)*(b+1) := by rw [w]
    _ ≤ 2^d*(c+1) := (endpoint d b).1
    _ ≤ 2^d*(H*(n+1)) := Nat.mul_le_mul_left _ hi
    _ = A*(n+1) := by dsimp [A]; ac_rfl
  have hscale : B ≤ A := by
    have lhs := Nat.mul_le_mul_left B (Nat.add_le_add_right floor 1)
    have both := Nat.le_trans lhs cap
    rw [em, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
      show B*(A*m) = A*(B*m) by ac_rfl] at both
    omega
  change n ≤ b
  rw [em]
  exact Nat.le_trans (Nat.mul_le_mul_right m hscale) floor

/-- During the first k odd steps, a smaller start needs more than d extra
    steps when 3^d divides n. -/
theorem excludes_rectangle {k d n i j b : Nat} (binary : 2^k ∣ n+1)
    (ternary : 3^d ∣ n) (hi : i ≤ k) (hj : j ≤ i+d)
    (meet : iterate i n = iterate j b) : n ≤ b := by
  obtain ⟨a, ea⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 hi) binary
  have ha : 0 < a := by cases a <;> simp_all
  have en : n = 2^i*a-1 := by omega
  by_cases ji : i ≤ j
  · have div := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show j-i ≤ d by omega)) ternary
    rw [en] at div meet ⊢
    rw [show j = (j-i)+i by omega] at meet
    exact no_short_lead ha div meet
  · let t := i-j
    have et : i = t+j := by dsimp [t]; omega
    let a' := 3^t*a
    have ha' : 0 < a' := Nat.mul_pos (Nat.pow_pos (by decide)) ha
    have binary_split : 2^i*a = 2^t*(2^j*a) := by rw [et, Nat.pow_add, Nat.mul_assoc]
    have after : iterate t n = 2^j*a'-1 := by
      rw [en, binary_split, MersenneMerger.initial_run _ _ (Nat.mul_pos (Nat.two_pow_pos _) ha)]
      dsimp [a']; congr 1; ac_rfl
    rw [et, append_steps, after] at meet
    have mid : 2^j*a'-1 ≤ b := no_short_lead (d := 0) ha' (by simp) (by simpa using meet)
    have growth := Nat.mul_le_mul_right (2^j*a) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t)
    rw [show 3^t*(2^j*a) = 2^j*a' by dsimp [a']; ac_rfl] at growth
    omega

/-- Explicit compatible divisibilities. Cubing n+1 raises the power of
    three dividing n and preserves an extra factor of two in n+1. -/
private theorem hard_starts (k : Nat) :
    ∃ n, 1 < n ∧ 2^(k+1) ∣ n+1 ∧ 3^(k+1) ∣ n ∧ (∃ m, 0 < m ∧ n+1 = 4^m) := by
  induction k with
  | zero => exact ⟨3, by decide, by decide, by decide, 1, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, ⟨a, ea⟩, ⟨b, eb⟩, u, hu, eu⟩ := ih
    let z := 3^k*b
    have hz : n = 3*z := by rw [eb, Nat.pow_succ]; dsimp [z]; ac_rfl
    let v := z*n+n+1
    let m := n*3*v
    have cube : m+1 = (n+1)*(n+1)*(n+1) := by
      dsimp [m, v]; rw [hz]; grind
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · have := Nat.mul_le_mul_left (n*3) (show 1 ≤ v by dsimp [v]; omega)
      dsimp [m]; omega
    · refine ⟨a*(2^k*a)*(n+1), ?_⟩
      rw [cube, ea, Nat.pow_succ 2 (k+1), Nat.pow_succ 2 k]; ac_rfl
    · refine ⟨b*v, ?_⟩
      dsimp [m]; rw [eb, Nat.pow_succ 3 (k+1)]; ac_rfl
    · exact ⟨u+u+u, by omega, by rw [cube, eu, Nat.pow_add, Nat.pow_add]⟩

/-- No fixed bound on the two witness times works for every odd start. -/
theorem no_uniform_bound (K : Nat) :
    ∃ n : Nat, 1 < n ∧ n % 2 = 1 ∧ SmallerMeeting n ∧
      ∀ b i j : Nat, b < n → i ≤ K → j ≤ i+K → iterate i n ≠ iterate j b := by
  obtain ⟨n, hn, binary, ternary, m, hm, em⟩ := hard_starts K
  have two : 2 ∣ n+1 := Nat.dvd_trans (show 2 ∣ 2^(K+1) by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) binary
  refine ⟨n, hn, by omega, ?_, ?_⟩
  · obtain ⟨hl, hs⟩ := MersenneMerger.meeting m hm
    have eqn : n = 4^m-1 := by omega
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2*m-1 < 2*m by omega)
    have hpos := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < 2*m-1 by omega)
    rw [Nat.pow_mul] at hpow
    change 2^(2*m-1) < 4^m at hpow
    rw [eqn]
    exact ⟨_, _, _, by omega, by omega, hl.trans hs.symm⟩
  · intro b i j hb hi hj meet
    have := excludes_rectangle binary ternary (by omega : i ≤ K+1) (by omega : j ≤ i+(K+1)) meet
    omega

private theorem halves (s y : Nat) : iterate s (2^s*y) = y := by
  induction s generalizing y with
  | zero => simp [iterate]
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, iterate, ih]; simp [step]

/-- The smaller orbit runs through h odd steps and then s halvings to
    meet the i-th iterate of n. The factor q specifies the odd run. -/
theorem reverse_run {n i h s q : Nat} (hq : 0 < q)
    (he : 3^h*q = 2^s*iterate i n+1)
    (size : 1 < 2^h*q ∧ 2^h*q ≤ n) : SmallerMeeting n := by
  refine ⟨2^h*q-1, i, h+s, by omega, by omega, ?_⟩
  rw [append_steps, MersenneMerger.initial_run _ _ hq, he, Nat.add_sub_cancel, halves]

private theorem easy_classes {n : Nat} (hn : 1 < n)
    (easy : n % 4 = 1 ∨ n % 3 = 2 ∨ n % 9 = 4) : SmallerMeeting n := by
  rcases easy with e|e|e
  · refine ⟨(3*n+1)/4, 2, 0, by omega, by omega, ?_⟩
    change step (step n) = (3*n+1)/4
    simp only [step, ite_eq_right (show n%2 ≠ 0 by omega),
      ite_eq_left (show (3*n+1)/2%2 = 0 by omega)]
    omega
  · apply reverse_run (i := 0) (h := 1) (s := 0) (q := (n+1)/3) <;>
      (try simp only [iterate, Nat.pow_one, Nat.pow_zero, Nat.one_mul]) <;> omega
  · apply reverse_run (i := 0) (h := 2) (s := 1) (q := (2*n+1)/9) <;>
      (try simp only [iterate, Nat.pow_one]) <;> omega

/-- Lift a meeting to two progressions by matching the increments of the
    two endpoints. The width inequality keeps the second start smaller. -/
theorem lift_meeting {r b i j u v : Nat} (positive : 0 < b) (smaller : b < r)
    (meet : iterate i r = iterate j b)
    (scale : u*3^(oddCount i r) = v*3^(oddCount j b))
    (width : v*2^j ≤ u*2^i) (q : Nat) : SmallerMeeting (q*(u*2^i)+r) := by
  refine ⟨q*(v*2^j)+b, i, j, by omega, ?_, ?_⟩
  · have := Nat.mul_le_mul_left q width; omega
  · rw [← Nat.mul_assoc q u, ← Nat.mul_assoc q v,
      (affine_shift i (q*u) r).1, (affine_shift j (q*v) b).1,
      Nat.mul_assoc, Nat.mul_assoc, scale, meet]

/-- These starts are divisible by 3. The larger start takes one step,
    and the smaller one follows a mixed-parity path of twelve steps. -/
theorem class111 (q : Nat) : SmallerMeeting (q*4374+111) :=
  lift_meeting (r := 111) (b := 103) (i := 1) (j := 12) (u := 2187) (v := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) q

/-- Exact remaining proposition after the three witness constructions. -/
theorem target_iff_residual : Target ↔
    ∀ n : Nat, 1 < n → n % 4 = 3 → n % 3 ≠ 2 → n % 9 ≠ 4 →
      n % 4374 ≠ 111 → SmallerMeeting n := by
  constructor
  · intro full n hn h4 _ _ _; exact full n hn (by omega)
  · intro rest n hn ho
    by_cases e : n%4=1 ∨ n%3=2 ∨ n%9=4
    · exact easy_classes hn e
    · by_cases h : n%4374 = 111
      · have split : n = (n/4374)*4374+111 := by omega
        exact split ▸ class111 (n/4374)
      · exact rest n hn (by omega) (by omega) (by omega) h

/-- A finite set, closed under step, containing every start below 27. -/
private abbrev below27Region (x : Nat) : Prop :=
  x < 27 ∨ x = 29 ∨ x = 32 ∨ x = 35 ∨ x = 38 ∨ x = 40 ∨ x = 44 ∨ x = 53 ∨ x = 80

private theorem below27_iterates {b : Nat} (hb : b < 27) (j : Nat) :
    below27Region (iterate j b) := by
  have closed : ∀ x : Fin 81, below27Region x.val → below27Region (step x.val) := by decide
  induction j with
  | zero => exact Or.inl hb
  | succ j ih =>
    have bounded : iterate j b < 81 := by unfold below27Region at ih; omega
    exact closed ⟨_, bounded⟩ ih

/-- The earliest meeting on the orbit of 27 is at step 59, allowing
    arbitrary time on every smaller positive orbit. -/
theorem first_meeting_27 :
    iterate 59 27 = iterate 0 23 ∧
    ∀ b i j : Nat, b < 27 → i < 59 → iterate i 27 ≠ iterate j b := by
  have outside : ∀ i : Fin 59, ¬below27Region (iterate i.val 27) := by decide_cbv
  refine ⟨by decide_cbv, ?_⟩
  intro b i j hb hi meet
  exact outside ⟨i, hi⟩ (meet ▸ below27_iterates hb j)

private theorem ones_cycle (t : Nat) : iterate (2*t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, append_steps, ih]; decide

/-- Strong induction transfers a smaller positive meeting to convergence. -/
theorem target_iff_convergence : Target ↔ ∀ n : Nat, 0 < n → ∃ t, iterate t n = 1 := by
  constructor
  · intro full n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases one : n = 1
      · exact ⟨0, one⟩
      by_cases even : n%2 = 0
      · obtain ⟨t, ht⟩ := ih (n/2) (by omega) (by omega)
        exact ⟨1+t, by simpa [append_steps 1 t, iterate, step, even] using ht⟩
      · obtain ⟨b, i, j, hb, hbn, meet⟩ := full n (by omega) (by omega)
        obtain ⟨t, ht⟩ := ih b hbn hb
        refine ⟨i+(t+j), ?_⟩
        rw [append_steps i, meet, ← append_steps, show j+(t+j) = t+2*j by omega,
          append_steps t, ht, ones_cycle]
  · intro allOne n hn _
    obtain ⟨t, ht⟩ := allOne n (by omega)
    exact ⟨1, t, 0, by decide, hn, ht⟩

#print axioms endpoint
#print axioms equal_length_window
#print axioms no_short_lead
#print axioms excludes_rectangle
#print axioms no_uniform_bound
#print axioms lift_meeting
#print axioms class111
#print axioms first_meeting_27
#print axioms reverse_run
#print axioms target_iff_residual
#print axioms target_iff_convergence
end GeneralMerger
