import Verified

/-
Arithmetic behind the combined-constraints measurement of 2026-11-21
(`scripts/combined/two_sided_windows.py`, record in
collatz-research-docs/SINGLE_PROBLEM.md).

Checked here, for the shortcut map T(x) = x/2 or (3x+1)/2 on Nat:

* `product_identity`, `cycle_identity`: on a cycle of p steps,
  2^p * (product of the odd beads c) = product of (3c + 1).
* `window_test`: replacing each odd bead by any lower bound L gives the
  necessary condition 2^p * prod L ≤ prod (3L + 1), the integer form of the
  test the script applies.
* `forward_residue`: the next j parities fix a value mod 2^j.
* `backward_residue`: the preceding m parities, h of them odd, fix a value
  mod 3^h.
* `two_sided_residue`: both together fix it mod 2^j * 3^h.
* `least_above_spec`, `least_above_le`: the least member of a residue class
  at or above a floor, and that it is a lower bound for any member at or
  above that floor.

Not checked here: the script's own code for computing the residues, the
measured pass counts, the continued-fraction records, and the lower bound
for p ln 2 − k ln 3 quoted from Rhin.
-/
namespace CombinedWindows

open DivergenceVerification

theorem ifp {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ifn {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ### Products over the odd beads of the first k steps -/

/-- Product of the odd values among the first k inputs. -/
def oddProd : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => oddProd k n * if iterate k n % 2 = 0 then 1 else iterate k n

/-- Product of 3c + 1 over the odd values c among the first k inputs. -/
def succProd : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => succProd k n * if iterate k n % 2 = 0 then 1 else 3 * iterate k n + 1

/-- Product of L i over the positions i < k that hold an odd value. -/
def boundProd (L : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => boundProd L k n * if iterate k n % 2 = 0 then 1 else L k

/-- Product of 3 * L i + 1 over the positions i < k that hold an odd value. -/
def boundSucc (L : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => boundSucc L k n * if iterate k n % 2 = 0 then 1 else 3 * L k + 1

theorem two_mul_step_even (x : Nat) (h : x % 2 = 0) : 2 * step x = x := by
  unfold step; rw [ifp h]; omega

theorem two_mul_step_odd (x : Nat) (h : ¬ x % 2 = 0) : 2 * step x = 3 * x + 1 := by
  unfold step; rw [ifn h]; omega

/-- 2^k * T^k(n) * (product of odd beads) = n * (product of 3c + 1). -/
theorem product_identity (k n : Nat) :
    2 ^ k * iterate k n * oddProd k n = n * succProd k n := by
  induction k with
  | zero => simp [iterate, oddProd, succProd]
  | succ k ih =>
    simp only [iterate, oddProd, succProd]
    by_cases hp : iterate k n % 2 = 0
    · have h2 := two_mul_step_even _ hp
      rw [ifp hp, ifp hp, Nat.mul_one, Nat.mul_one, ← ih, Nat.pow_succ,
        Nat.mul_assoc (2 ^ k) 2, h2]
    · have h2 := two_mul_step_odd _ hp
      rw [ifn hp, ifn hp, Nat.pow_succ, Nat.mul_assoc (2 ^ k) 2, h2,
        ← Nat.mul_assoc n, ← ih]
      simp only [Nat.mul_assoc, Nat.mul_comm]

theorem oddProd_pos (k n : Nat) : 0 < oddProd k n := by
  induction k with
  | zero => simp [oddProd]
  | succ k ih =>
    simp only [oddProd]
    by_cases hp : iterate k n % 2 = 0
    · rw [ifp hp]; omega
    · rw [ifn hp]; exact Nat.mul_pos ih (by omega)

/-- On a cycle of k steps through n > 0:
2^k * (product of odd beads) = product of (3c + 1). -/
theorem cycle_identity (k n : Nat) (hn : 0 < n) (hc : iterate k n = n) :
    2 ^ k * oddProd k n = succProd k n := by
  have h := product_identity k n
  rw [hc] at h
  have h' : n * (2 ^ k * oddProd k n) = n * succProd k n := by
    rw [← h]; simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.eq_of_mul_eq_mul_left hn h'

/-- Lower bounds on the odd beads move the ratio prod(3c+1)/prod(c) up. -/
theorem bound_compare (L : Nat → Nat) (k n : Nat)
    (hL : ∀ i, i < k → ¬ iterate i n % 2 = 0 → L i ≤ iterate i n) :
    succProd k n * boundProd L k n ≤ boundSucc L k n * oddProd k n := by
  induction k with
  | zero => simp [oddProd, succProd, boundProd, boundSucc]
  | succ k ih =>
    have ih' := ih (fun i hi => hL i (by omega))
    simp only [oddProd, succProd, boundProd, boundSucc]
    by_cases hp : iterate k n % 2 = 0
    · simpa [ifp hp] using ih'
    · rw [ifn hp, ifn hp, ifn hp, ifn hp]
      have hl := hL k (by omega) hp
      have hstep : (3 * iterate k n + 1) * L k ≤ (3 * L k + 1) * iterate k n := by
        have e1 : (3 * iterate k n + 1) * L k = 3 * (iterate k n * L k) + L k := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
        have e2 : (3 * L k + 1) * iterate k n = 3 * (iterate k n * L k) + iterate k n := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.mul_comm (L k)]
        omega
      have := Nat.mul_le_mul ih' hstep
      calc succProd k n * (3 * iterate k n + 1) * (boundProd L k n * L k)
          = succProd k n * boundProd L k n * ((3 * iterate k n + 1) * L k) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ boundSucc L k n * oddProd k n * ((3 * L k + 1) * iterate k n) := this
        _ = boundSucc L k n * (3 * L k + 1) * (oddProd k n * iterate k n) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The window test is a necessary condition for a cycle: if L i is at most
the odd bead at position i, then 2^k * prod L ≤ prod (3L + 1). -/
theorem window_test (L : Nat → Nat) (k n : Nat) (hn : 0 < n) (hc : iterate k n = n)
    (hL : ∀ i, i < k → ¬ iterate i n % 2 = 0 → L i ≤ iterate i n) :
    2 ^ k * boundProd L k n ≤ boundSucc L k n := by
  have h1 := bound_compare L k n hL
  rw [← cycle_identity k n hn hc] at h1
  have h2 : oddProd k n * (2 ^ k * boundProd L k n) ≤ oddProd k n * boundSucc L k n := by
    calc oddProd k n * (2 ^ k * boundProd L k n)
        = 2 ^ k * oddProd k n * boundProd L k n := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ boundSucc L k n * oddProd k n := h1
      _ = oddProd k n * boundSucc L k n := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h2 (oddProd_pos k n)

/-! ### Congruence helpers (no Mathlib, so stated with `%`) -/

theorem mod_eq_of_dvd_sub (M a b : Nat) (hba : b ≤ a) (h : M ∣ a - b) :
    a % M = b % M := by
  obtain ⟨t, ht⟩ := h
  have : a = b + M * t := by omega
  rw [this, Nat.add_mul_mod_self_left]

theorem dvd_sub_of_mod_eq (M a b : Nat) (h : a % M = b % M) : M ∣ a - b :=
  Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)

theorem cancel_le (M c d a b : Nat) (hM : Nat.Coprime M c) (hba : b ≤ a)
    (h : (c * a + d) % M = (c * b + d) % M) : a % M = b % M := by
  have h1 := dvd_sub_of_mod_eq M _ _ h
  have h2 : c * a + d - (c * b + d) = c * (a - b) := by
    rw [Nat.mul_sub]; omega
  rw [h2] at h1
  exact mod_eq_of_dvd_sub M a b hba (hM.dvd_of_dvd_mul_left h1)

/-- If c is coprime to M, then c*a + d ≡ c*b + d (mod M) gives a ≡ b. -/
theorem cancel (M c d a b : Nat) (hM : Nat.Coprime M c)
    (h : (c * a + d) % M = (c * b + d) % M) : a % M = b % M := by
  rcases Nat.le_total b a with hba | hab
  · exact cancel_le M c d a b hM hba h
  · exact (cancel_le M c d b a hM hab h.symm).symm

/-- Chinese remainder, uniqueness half. -/
theorem crt_join (M N a b : Nat) (hMN : Nat.Coprime M N)
    (hM : a % M = b % M) (hN : a % N = b % N) : a % (M * N) = b % (M * N) := by
  rcases Nat.le_total b a with hba | hab
  · exact mod_eq_of_dvd_sub _ a b hba
      (hMN.mul_dvd_of_dvd_of_dvd (dvd_sub_of_mod_eq M a b hM) (dvd_sub_of_mod_eq N a b hN))
  · exact (mod_eq_of_dvd_sub _ b a hab
      (hMN.mul_dvd_of_dvd_of_dvd (dvd_sub_of_mod_eq M b a hM.symm)
        (dvd_sub_of_mod_eq N b a hN.symm))).symm

theorem coprime_two_pow_three (j : Nat) : Nat.Coprime (2 ^ j) 3 :=
  Nat.Coprime.pow_left j (by decide)

theorem coprime_three_pow_two_pow (h m : Nat) : Nat.Coprime (3 ^ h) (2 ^ m) :=
  Nat.Coprime.pow h m (by decide)

/-! ### Forward: the next j parities fix the value mod 2^j -/

theorem iterate_succ_step (i n : Nat) : iterate (i + 1) n = iterate i (step n) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iterate] at ih ⊢; rw [ih]

/-- Two values whose next j parities agree are congruent mod 2^j. Together
with `DivergenceVerification.parities_shift` this is an equivalence. -/
theorem forward_residue (j a b : Nat)
    (h : ∀ i, i < j → iterate i a % 2 = iterate i b % 2) :
    a % 2 ^ j = b % 2 ^ j := by
  induction j generalizing a b with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have h0 : a % 2 = b % 2 := h 0 (by omega)
    have hs : step a % 2 ^ j = step b % 2 ^ j := by
      apply ih
      intro i hi
      rw [← iterate_succ_step, ← iterate_succ_step]
      exact h (i + 1) (by omega)
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdouble : (2 * step a) % 2 ^ (j + 1) = (2 * step b) % 2 ^ (j + 1) := by
      rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hs]
    by_cases hp : a % 2 = 0
    · have hq : b % 2 = 0 := by omega
      rwa [two_mul_step_even a hp, two_mul_step_even b hq] at hdouble
    · have hq : ¬ b % 2 = 0 := by omega
      rw [two_mul_step_odd a hp, two_mul_step_odd b hq] at hdouble
      exact cancel _ 3 1 a b (coprime_two_pow_three (j + 1)) hdouble

/-! ### Backward: the preceding parities fix the value mod 3^h -/

theorem oddCount_congr (m a b : Nat)
    (h : ∀ i, i < m → iterate i a % 2 = iterate i b % 2) :
    oddCount m a = oddCount m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [oddCount]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

/-- Along a common parity sequence of m steps with h odd steps,
2^m * (difference of end values) = 3^h * (difference of start values). -/
theorem backward_equation (m a b : Nat)
    (h : ∀ i, i < m → iterate i a % 2 = iterate i b % 2) :
    2 ^ m * iterate m a + 3 ^ oddCount m a * b =
      2 ^ m * iterate m b + 3 ^ oddCount m a * a := by
  induction m with
  | zero => simp [iterate, oddCount, Nat.add_comm]
  | succ m ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    simp only [iterate, oddCount]
    have e (x : Nat) : 2 ^ (m + 1) * step x = 2 ^ m * (2 * step x) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e, e]
    by_cases hp : iterate m a % 2 = 0
    · have hq : iterate m b % 2 = 0 := by omega
      rw [two_mul_step_even _ hp, two_mul_step_even _ hq, ifp hp, Nat.add_zero]
      exact ih'
    · have hq : ¬ iterate m b % 2 = 0 := by omega
      rw [two_mul_step_odd _ hp, two_mul_step_odd _ hq, ifn hp, Nat.pow_succ]
      have l (x y : Nat) : 2 ^ m * (3 * x + 1) + 3 ^ oddCount m a * 3 * y =
          3 * (2 ^ m * x + 3 ^ oddCount m a * y) + 2 ^ m := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm]
      rw [l, l, ih']

/-- Two values reached along the same m parities, h of them odd, are
congruent mod 3^h. -/
theorem backward_residue (m a b : Nat)
    (h : ∀ i, i < m → iterate i a % 2 = iterate i b % 2) :
    iterate m a % 3 ^ oddCount m a = iterate m b % 3 ^ oddCount m a := by
  have e := backward_equation m a b h
  have e' : (2 ^ m * iterate m a + 0) % 3 ^ oddCount m a =
      (2 ^ m * iterate m b + 0) % 3 ^ oddCount m a := by
    have := congrArg (· % 3 ^ oddCount m a) e
    simpa [Nat.add_mul_mod_self_left] using this
  exact cancel _ _ 0 _ _ (coprime_three_pow_two_pow _ m) e'

/-! ### Both sides -/

theorem iterate_add (m i n : Nat) : iterate (m + i) n = iterate i (iterate m n) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc]; simp only [iterate]; rw [ih]

/-- A value with m known parities behind it (h of them odd) and j known
parities ahead is fixed mod 2^j * 3^h. -/
theorem two_sided_residue (m j a b : Nat)
    (h : ∀ i, i < m + j → iterate i a % 2 = iterate i b % 2) :
    iterate m a % (2 ^ j * 3 ^ oddCount m a) =
      iterate m b % (2 ^ j * 3 ^ oddCount m a) := by
  apply crt_join _ _ _ _ (Nat.Coprime.pow j _ (by decide))
  · apply forward_residue
    intro i hi
    rw [← iterate_add, ← iterate_add]
    exact h (m + i) (by omega)
  · exact backward_residue m a b (fun i hi => h i (by omega))

/-! ### A residue and a floor give a lower bound -/

/-- Least member of the class r mod M that is at least F (for r < M, 0 < M). -/
def leastAbove (r M F : Nat) : Nat := r + M * ((F + M - 1 - r) / M)

theorem least_above_spec (r M F : Nat) (hr : r < M) :
    F ≤ leastAbove r M F ∧ leastAbove r M F % M = r := by
  unfold leastAbove
  constructor
  · have h1 := Nat.div_add_mod (F + M - 1 - r) M
    have h2 : (F + M - 1 - r) % M < M := Nat.mod_lt _ (by omega)
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem least_above_le (r M F x : Nat) (hM : 0 < M) (hx : x % M = r) (hF : F ≤ x) :
    leastAbove r M F ≤ x := by
  unfold leastAbove
  have hr : r < M := hx ▸ Nat.mod_lt x hM
  have hd : M * (x / M) + r = x := hx ▸ Nat.div_add_mod x M
  have hq : (F + M - 1 - r) / M ≤ x / M := by
    have h1 : M * ((F + M - 1 - r) / M) ≤ F + M - 1 - r := Nat.mul_div_le _ _
    have h2 : M * (x / M + 1) = M * (x / M) + M := by rw [Nat.mul_add, Nat.mul_one]
    have h3 : M * ((F + M - 1 - r) / M) < M * (x / M + 1) := by omega
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  have := Nat.mul_le_mul_left M hq
  omega

/-! ### Controls -/

/-- The trivial cycle 1 → 2 → 1 satisfies the identity: 2^2 * 1 = 3*1 + 1. -/
example : iterate 2 1 = 1 ∧ 2 ^ 2 * oddProd 2 1 = succProd 2 1 := by decide

/-- A non-cycle fails the identity: 7 → 11 → 17 → 26. -/
example : ¬ (2 ^ 3 * oddProd 3 7 = succProd 3 7) := by decide

#print axioms cycle_identity
#print axioms window_test
#print axioms forward_residue
#print axioms backward_residue
#print axioms two_sided_residue
#print axioms least_above_spec
#print axioms least_above_le

end CombinedWindows
