import Verified

/-
Converse finite parity coding for the shortcut Collatz map on Nat.
Verified.lean is an unchanged local dependency, compiled separately.
-/
namespace DivergenceVerification

/-- Equality of the first k input parities. The terminal parity is excluded. -/
def SameParityPrefix (k n m : Nat) : Prop :=
  ∀ j, j < k → iterate j n % 2 = iterate j m % 2

theorem pow_three_mod_two (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => simp
  | succ s ih => simp [Nat.pow_succ, Nat.mul_mod, ih]

theorem add_odd_multiple_parity (q s r : Nat) :
    (q * 3 ^ s + r) % 2 = (q + r) % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, pow_three_mod_two, Nat.mul_one, Nat.mod_mod]
  exact (Nat.add_mod q r 2).symm

/-- Equal parity prefixes determine the same residue modulo 2^k. -/
theorem sameParityPrefix_mod (k n m : Nat) (h : SameParityPrefix k n m) :
    n % 2 ^ k = m % 2 ^ k := by
  induction k generalizing n m with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hfirst : SameParityPrefix k n m := by
      intro j hj
      exact h j (by omega)
    have hr : n % 2 ^ k = m % 2 ^ k := ih n m hfirst
    have hn := affine_shift k (n / 2 ^ k) (n % 2 ^ k)
    have hm := affine_shift k (m / 2 ^ k) (m % 2 ^ k)
    rw [Nat.div_add_mod'] at hn hm
    have hlast := h k (by omega)
    rw [hn.1, hm.1, ← hr] at hlast
    rw [add_odd_multiple_parity, add_odd_multiple_parity] at hlast
    have hquot : n / 2 ^ k % 2 = m / 2 ^ k % 2 := by omega
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, hr, hquot]

/-- The forward implication of finite parity coding, expressed for arbitrary inputs. -/
theorem mod_sameParityPrefix (k n m : Nat)
    (hr : n % 2 ^ k = m % 2 ^ k) : SameParityPrefix k n m := by
  intro j hj
  have hn := parities_shift k (n / 2 ^ k) (n % 2 ^ k) j hj
  have hm := parities_shift k (m / 2 ^ k) (m % 2 ^ k) j hj
  rw [Nat.div_add_mod'] at hn hm
  rw [← hr] at hm
  exact hn.trans hm.symm

theorem sameParityPrefix_iff_mod (k n m : Nat) :
    SameParityPrefix k n m ↔ n % 2 ^ k = m % 2 ^ k :=
  ⟨sameParityPrefix_mod k n m, mod_sameParityPrefix k n m⟩

/-- Congruent inputs in one interval of length 2^k must coincide. -/
theorem sameParityPrefix_eq_of_interval (k a n m : Nat)
    (hnlo : a ≤ n) (hnhi : n < a + 2 ^ k)
    (hmlo : a ≤ m) (hmhi : m < a + 2 ^ k)
    (h : SameParityPrefix k n m) : n = m := by
  have hr := sameParityPrefix_mod k n m h
  have hnm : (n - m) % 2 ^ k = 0 := Nat.sub_mod_eq_zero_of_mod_eq hr
  have hmn : (m - n) % 2 ^ k = 0 := Nat.sub_mod_eq_zero_of_mod_eq hr.symm
  rw [Nat.mod_eq_of_lt (by omega : n - m < 2 ^ k)] at hnm
  rw [Nat.mod_eq_of_lt (by omega : m - n < 2 ^ k)] at hmn
  omega

def parityWindow (k n : Nat) : Fin k → Nat :=
  fun j => iterate j.val n % 2

/-- The k-input parity window is injective on every translated interval of length 2^k. -/
theorem parityWindow_eq_of_interval (k a n m : Nat)
    (hnlo : a ≤ n) (hnhi : n < a + 2 ^ k)
    (hmlo : a ≤ m) (hmhi : m < a + 2 ^ k)
    (h : parityWindow k n = parityWindow k m) : n = m := by
  apply sameParityPrefix_eq_of_interval k a n m hnlo hnhi hmlo hmhi
  intro j hj
  exact congrFun h ⟨j, hj⟩

theorem distinct_interval_windows (k a n m : Nat)
    (hnlo : a ≤ n) (hnhi : n < a + 2 ^ k)
    (hmlo : a ≤ m) (hmhi : m < a + 2 ^ k)
    (hne : n ≠ m) : parityWindow k n ≠ parityWindow k m := by
  intro h
  exact hne (parityWindow_eq_of_interval k a n m hnlo hnhi hmlo hmhi h)

/-- A closed interval whose endpoint difference is below 2^k has distinct windows. -/
theorem distinct_short_interval_windows (k a b n m : Nat)
    (hwidth : b - a < 2 ^ k)
    (hnlo : a ≤ n) (hnhi : n ≤ b)
    (hmlo : a ≤ m) (hmhi : m ≤ b)
    (hne : n ≠ m) : parityWindow k n ≠ parityWindow k m := by
  exact distinct_interval_windows k a n m hnlo (by omega) hmlo (by omega) hne

/-- The pointwise version of interval window injectivity. -/
theorem interval_parities_differ (k a n m : Nat)
    (hnlo : a ≤ n) (hnhi : n < a + 2 ^ k)
    (hmlo : a ≤ m) (hmhi : m < a + 2 ^ k)
    (hne : n ≠ m) :
    ∃ j, j < k ∧ iterate j n % 2 ≠ iterate j m % 2 := by
  apply Classical.byContradiction
  intro hnone
  apply hne
  apply sameParityPrefix_eq_of_interval k a n m hnlo hnhi hmlo hmhi
  intro j hj
  apply Classical.byContradiction
  intro hdiff
  exact hnone ⟨j, hj, hdiff⟩

theorem iterate_add (s t n : Nat) : iterate (s + t) n = iterate t (iterate s n) := by
  induction t with
  | zero => simp [iterate]
  | succ t ih => simp [iterate, ih]

def orbitWindow (k t n : Nat) : Fin k → Nat :=
  fun j => iterate (t + j.val) n % 2

/-- Distinct visits of a nonrepeating orbit to a short interval have distinct windows. -/
theorem distinct_orbit_windows (k a n t u : Nat)
    (hinj : Function.Injective (fun v => iterate v n))
    (htlo : a ≤ iterate t n) (hthi : iterate t n < a + 2 ^ k)
    (hulo : a ≤ iterate u n) (huhi : iterate u n < a + 2 ^ k)
    (htu : t ≠ u) : orbitWindow k t n ≠ orbitWindow k u n := by
  intro heq
  have hw : parityWindow k (iterate t n) = parityWindow k (iterate u n) := by
    funext j
    have h := congrFun heq j
    change iterate (t + j.val) n % 2 = iterate (u + j.val) n % 2 at h
    rw [iterate_add, iterate_add] at h
    exact h
  have hs := parityWindow_eq_of_interval k a (iterate t n) (iterate u n)
    htlo hthi hulo huhi hw
  exact htu (hinj hs)

/-- Every finite binary word has a least-residue realization. -/
theorem parityPrefix_exists (k : Nat) (word : Nat → Nat)
    (hbinary : ∀ j, j < k → word j < 2) :
    ∃ r, r < 2 ^ k ∧ ∀ j, j < k → iterate j r % 2 = word j := by
  induction k generalizing word with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro j hj
    omega
  | succ k ih =>
    obtain ⟨r, hr, hw⟩ := ih word (by
      intro j hj
      exact hbinary j (by omega))
    let q := (word k + iterate k r % 2) % 2
    have hq : q < 2 := Nat.mod_lt _ (by decide)
    have hqle : q ≤ 1 := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ k) hqle
    have hlast := hbinary k (by omega)
    have hpar : iterate k r % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨q * 2 ^ k + r, ?_, ?_⟩
    · simp only [Nat.pow_succ]
      omega
    · intro j hj
      by_cases hjk : j < k
      · rw [parities_shift k q r j hjk]
        exact hw j hjk
      · have hjeq : j = k := by omega
        subst j
        rw [(affine_shift k q r).1, add_odd_multiple_parity]
        dsimp [q]
        omega

/-- The least-residue realization of a word is unique. -/
theorem parityPrefix_unique_residue (k r s : Nat) (word : Nat → Nat)
    (hr : r < 2 ^ k) (hs : s < 2 ^ k)
    (hwr : ∀ j, j < k → iterate j r % 2 = word j)
    (hws : ∀ j, j < k → iterate j s % 2 = word j) : r = s := by
  have hprefix : SameParityPrefix k r s := by
    intro j hj
    exact (hwr j hj).trans (hws j hj).symm
  have hmod := sameParityPrefix_mod k r s hprefix
  simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using hmod

#print axioms sameParityPrefix_mod
#print axioms mod_sameParityPrefix
#print axioms sameParityPrefix_iff_mod
#print axioms sameParityPrefix_eq_of_interval
#print axioms parityWindow_eq_of_interval
#print axioms distinct_interval_windows
#print axioms distinct_short_interval_windows
#print axioms interval_parities_differ
#print axioms distinct_orbit_windows
#print axioms parityPrefix_exists
#print axioms parityPrefix_unique_residue

end DivergenceVerification
