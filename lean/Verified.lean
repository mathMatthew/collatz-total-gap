import Std

/-
Core arithmetic for the shortcut Collatz map on Nat.
No external project dependencies; every theorem below is checked by Lean.
-/
namespace DivergenceVerification

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => step (iterate k n)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCount k n + if iterate k n % 2 = 0 then 0 else 1

theorem parity_even_shift (a n : Nat) : (2 * a + n) % 2 = n % 2 := by
  omega

theorem step_even_shift (a n : Nat) :
    step (2 * a + n) =
      (if n % 2 = 0 then a else 3 * a) + step n := by
  unfold step
  rw [parity_even_shift]
  split <;> omega

/-- Affine shift and identical odd counts. No bound on r is needed. -/
theorem affine_shift (k q r : Nat) :
    iterate k (q * 2 ^ k + r) = q * 3 ^ oddCount k r + iterate k r ∧
    oddCount k (q * 2 ^ k + r) = oddCount k r := by
  induction k generalizing q with
  | zero => simp [iterate, oddCount]
  | succ k ih =>
    have heq : q * 2 ^ (k + 1) + r = (2 * q) * 2 ^ k + r := by
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
    have h := ih (2 * q)
    rw [heq]
    simp only [iterate, oddCount]
    rw [h.1, h.2]
    have heven : (2 * q) * 3 ^ oddCount k r + iterate k r =
        2 * (q * 3 ^ oddCount k r) + iterate k r := by
      simp [Nat.mul_assoc]
    rw [heven, parity_even_shift, step_even_shift]
    by_cases hp : iterate k r % 2 = 0
    · simp [hp]
    · simp [hp, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

/-- Every individual parity among the first k inputs agrees after a 2^k shift. -/
theorem parities_shift (k q r j : Nat) (hj : j < k) :
    iterate j (q * 2 ^ k + r) % 2 = iterate j r % 2 := by
  have hk : k = j + (k - j) := by omega
  have hd : 0 < k - j := by omega
  obtain ⟨d, hkd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
  have heq : q * 2 ^ k + r = (2 * (q * 2 ^ d)) * 2 ^ j + r := by
    rw [hk, hkd, Nat.pow_add, Nat.pow_succ]
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [heq, (affine_shift j (2 * (q * 2 ^ d)) r).1]
  have hm : (2 * (q * 2 ^ d)) * 3 ^ oddCount j r =
      2 * ((q * 2 ^ d) * 3 ^ oddCount j r) := by simp [Nat.mul_assoc]
  rw [hm, parity_even_shift]

/-- The terminal value of a least nonnegative residue is below 3^s. -/
theorem residue_bound (k r : Nat) (hr : r < 2 ^ k) :
    iterate k r < 3 ^ oddCount k r := by
  induction k generalizing r with
  | zero => simp_all [iterate, oddCount]
  | succ k ih =>
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hb : r % 2 ^ k < 2 ^ k := Nat.mod_lt r hpos
    have hlow := ih (r % 2 ^ k) hb
    have hdecomp : r / 2 ^ k * 2 ^ k + r % 2 ^ k = r := Nat.div_add_mod' r (2 ^ k)
    have ha := affine_shift k (r / 2 ^ k) (r % 2 ^ k)
    rw [hdecomp] at ha
    have hq : r / 2 ^ k ≤ 1 := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by
        simp [Nat.pow_succ, Nat.mul_comm]
      rw [hp] at hr
      have hdiv : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).2 hr
      omega
    have hupper : iterate k r < 2 * 3 ^ oddCount k r := by
      rw [ha.1, ha.2]
      have hmul := Nat.mul_le_mul_right (3 ^ oddCount k (r % 2 ^ k)) hq
      omega
    simp only [iterate, oddCount]
    unfold step
    split
    · simp only [Nat.add_zero]
      omega
    · simp only [Nat.pow_succ]
      omega

#print axioms affine_shift
#print axioms parities_shift
#print axioms residue_bound

end DivergenceVerification
