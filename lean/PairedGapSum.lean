import GapSum
import PairedRecurrenceSound

/-! The total logarithmic gap with the finer grid, no endpoint debit, and the
pairing of a start `a` whose parity word begins with at least four odd steps and
two halvings with `b = (3a - 1)/4`.

The paths of `a` and `b` join, so `b` is not in the union of the cycles. A dropped
`a` is paid for by `b`, with the tests of `b` stopped two steps early. -/
open Finset Real
open DivergenceVerification (step iterate iterate_add oddCount SameParityPrefix)

namespace CollatzGapSum

set_option exponentiation.threshold 600

open SkeletonA.CycleEscape.LongLap (VerifiedBelowTwoPow71)

/-! ### Ratios and prefix weights along a word -/

theorem ratio_pos (t x : ℕ) : 0 < ratio t x := by unfold ratio; positivity

theorem ratio_succ (t x : ℕ) :
    ratio (t+1) x = ratio t x * (if iterate t x % 2 = 1 then (2/3 : ℝ) else 2) := by
  unfold ratio
  rw [oddCount]
  by_cases h : iterate t x % 2 = 1
  · have h0 : ¬ iterate t x % 2 = 0 := by omega
    rw [ite_eq_right h0, ite_eq_left h, pow_succ, pow_succ]
    field_simp
  · have h0 : iterate t x % 2 = 0 := by omega
    rw [ite_eq_left h0, ite_eq_right h, pow_succ, Nat.add_zero]
    field_simp

theorem prefixWeight_succ (t x : ℕ) :
    prefixWeight (t+1) x = prefixWeight t x + if iterate t x % 2 = 1 then ratio t x else 0 := by
  unfold prefixWeight
  rw [sum_range_succ]

theorem ratio_add (s i x : ℕ) : ratio (s+i) x = ratio s x * ratio i (iterate s x) := by
  unfold ratio
  rw [oddCount_add, pow_add, pow_add, mul_div_mul_comm]

theorem prefixWeight_add (s i x : ℕ) :
    prefixWeight (s+i) x = prefixWeight s x + ratio s x * prefixWeight i (iterate s x) := by
  unfold prefixWeight
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [iterate_add, ratio_add, mul_ite, mul_zero]

/-- The quantity a layer edge is tested against after `t` steps. -/
noncomputable def term (t x : ℕ) : ℝ :=
  12 + prefixWeight t x - (1 - slack) * potentialWeight (iterate t x) * ratio t x

theorem term_add (s i x : ℕ) :
    term (s+i) x = 12 + prefixWeight s x + ratio s x *
      (prefixWeight i (iterate s x) -
        (1 - slack) * potentialWeight (iterate i (iterate s x)) * ratio i (iterate s x)) := by
  unfold term
  rw [prefixWeight_add, ratio_add, iterate_add]
  ring

/-- The layer test applied to the first `w` steps only. -/
def viableTo (w x j : ℕ) : Prop :=
  ∀ t, 0 < t → t ≤ w →
    (1 - slack) * potentialWeight (iterate t x) ≤
      (12 - layerEdge j + prefixWeight t x) / ratio t x

theorem viable_iff (x j : ℕ) : viable x j ↔ viableTo (shellLength x) x j := Iff.rfl

theorem viableTo_of_term {w x j : ℕ} (h : ∀ t, 0 < t → t ≤ w → layerEdge j ≤ term t x) :
    viableTo w x j := by
  intro t ht htw
  have hh := h t ht htw
  unfold term at hh
  exact (le_div_iff₀ (ratio_pos t x)).2 (by linarith)

theorem slack_bounds : 0 ≤ slack ∧ slack ≤ 1 := by
  constructor <;> norm_num [slack, floorValue]

theorem potentialWeight_bounds (x : ℕ) : 0 ≤ potentialWeight x ∧ potentialWeight x ≤ 12 := by
  unfold potentialWeight
  split <;> constructor <;> norm_num

theorem run_values {t x : ℕ} (h : ∀ i < t, iterate i x % 2 = 1) :
    ratio t x = (2/3 : ℝ)^t ∧ prefixWeight t x = 3 * (1 - (2/3 : ℝ)^t) := by
  induction t with
  | zero => simp [ratio, oddCount, prefixWeight]
  | succ t ih =>
    obtain ⟨hr, hp⟩ := ih (fun i hi => h i (by omega))
    have ho := h t (by omega)
    constructor
    · rw [ratio_succ, hr, ite_eq_left ho, pow_succ]
    · rw [prefixWeight_succ, hp, ite_eq_left ho, hr, pow_succ]
      ring

/-! ### The pairing on integers -/

/-- While `a` keeps taking odd steps, the partner follows with `4b + 1 = 3a`. -/
theorem pair_run {a b k : ℕ} (hab : 4*b + 1 = 3*a)
    (hrun : ∀ i < k+2, iterate i a % 2 = 1) :
    ∀ i ≤ k, 4 * iterate i b + 1 = 3 * iterate i a := by
  intro i hi
  induction i with
  | zero => simpa [iterate] using hab
  | succ i ih =>
    have h := ih (by omega)
    have h0 := hrun i (by omega)
    have h1 := hrun (i+1) (by omega)
    have h2 := hrun (i+2) (by omega)
    have e0 := CombinedWindows.two_mul_step_odd (iterate i a) (by omega)
    have e1 := CombinedWindows.two_mul_step_odd (iterate (i+1) a) (by omega)
    change 2 * iterate (i+1) a = _ at e0
    change 2 * iterate (i+2) a = _ at e1
    have hb : iterate i b % 2 = 1 := by omega
    have e2 := CombinedWindows.two_mul_step_odd (iterate i b) (by omega)
    change 2 * iterate (i+1) b = _ at e2
    omega

theorem pair_run_odd {a b k : ℕ} (hab : 4*b + 1 = 3*a)
    (hrun : ∀ i < k+2, iterate i a % 2 = 1) :
    ∀ i < k, iterate i b % 2 = 1 := by
  intro i hi
  have h := pair_run hab hrun i (by omega)
  have h1 := hrun (i+1) (by omega)
  have h2 := hrun (i+2) (by omega)
  have e0 := CombinedWindows.two_mul_step_odd (iterate i a) (by have := hrun i (by omega); omega)
  have e1 := CombinedWindows.two_mul_step_odd (iterate (i+1) a) (by omega)
  change 2 * iterate (i+1) a = _ at e0
  change 2 * iterate (i+2) a = _ at e1
  omega

private theorem join_arith {a1 a2 a3 a4 a5 b1 : ℕ} (e0 : 2*a2 = 3*a1+1)
    (e1 : 2*a3 = 3*a2+1) (e2 : 2*a4 = a3) (e3 : 2*a5 = a4) (h : 4*b1+1 = 3*a1) :
    a2 = 2*b1+1 ∧ 4*a5 = 3*b1+2 := by
  have h3 : a3 = 4*a5 := by omega
  have h2 : a2 = 2*b1+1 := by omega
  exact ⟨h2, by omega⟩

private theorem join_arith_half {a0 a1 a5 b1 y : ℕ} (ep : 2*a1 = 3*a0+1)
    (h4 : 4*a5 = 3*b1+2) (h : 4*b1+1 = 3*a1) (f0 : 2*y = b1) :
    y % 2 = 1 ∧ 16*y = 9*a0+1 ∧ 2*a5 = 3*y+1 := by
  have h5 : 2*a5 = 3*y+1 := by omega
  have h6 : 8*y + 1 = 3*a1 := by omega
  refine ⟨by omega, by omega, h5⟩

private theorem mod_nine_of {y q : ℕ} (h : 16*y = 9*q+1) : y % 9 = 4 := by
  have hv : y % 9 < 9 := Nat.mod_lt _ (by decide)
  have hy := Nat.div_add_mod y 9
  generalize y % 9 = v at hv hy ⊢
  generalize y / 9 = u at hy
  subst hy
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by omega
  all_goals omega

/-- After the run: the partner halves once, takes one odd step, and the paths join.
The partner's state before the join is 4 modulo 9. -/
theorem pair_join {a b k : ℕ} (hk : 1 ≤ k) (hab : 4*b + 1 = 3*a)
    (hrun : ∀ i < k+2, iterate i a % 2 = 1)
    (he0 : iterate (k+2) a % 2 = 0) (he1 : iterate (k+3) a % 2 = 0) :
    iterate k b % 2 = 0 ∧ iterate (k+1) b % 2 = 1 ∧ iterate (k+1) b % 9 = 4 ∧
      iterate (k+2) b = iterate (k+4) a := by
  have h := pair_run hab hrun k le_rfl
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  replace h : 4 * iterate (p+1) b + 1 = 3 * iterate (p+1) a := h
  replace he0 : iterate (p+3) a % 2 = 0 := he0
  replace he1 : iterate (p+4) a % 2 = 0 := he1
  have ep : 2 * iterate (p+1) a = 3 * iterate p a + 1 :=
    CombinedWindows.two_mul_step_odd (iterate p a) (by have := hrun p (by omega); omega)
  have e0 : 2 * iterate (p+2) a = 3 * iterate (p+1) a + 1 :=
    CombinedWindows.two_mul_step_odd (iterate (p+1) a) (by have := hrun (p+1) (by omega); omega)
  have e1 : 2 * iterate (p+3) a = 3 * iterate (p+2) a + 1 :=
    CombinedWindows.two_mul_step_odd (iterate (p+2) a) (by have := hrun (p+2) (by omega); omega)
  have e2 : 2 * iterate (p+4) a = iterate (p+3) a :=
    CombinedWindows.two_mul_step_even (iterate (p+3) a) he0
  have e3 : 2 * iterate (p+5) a = iterate (p+4) a :=
    CombinedWindows.two_mul_step_even (iterate (p+4) a) he1
  obtain ⟨_, h4⟩ := join_arith e0 e1 e2 e3 h
  have hbe : iterate (p+1) b % 2 = 0 := by omega
  have f0 : 2 * iterate (p+2) b = iterate (p+1) b :=
    CombinedWindows.two_mul_step_even (iterate (p+1) b) hbe
  obtain ⟨hbo, h16, hj⟩ := join_arith_half ep h4 h f0
  have f1 : 2 * iterate (p+3) b = 3 * iterate (p+2) b + 1 :=
    CombinedWindows.two_mul_step_odd (iterate (p+2) b) (by omega)
  refine ⟨hbe, hbo, mod_nine_of h16, ?_⟩
  change iterate (p+3) b = iterate (p+5) a
  omega

/-- The partner's tests before the join pass every layer edge below 5. -/
theorem partner_early_term {b k t : ℕ} (hk : 2 ≤ k)
    (hrun : ∀ i < k, iterate i b % 2 = 1) (he : iterate k b % 2 = 0)
    (h9 : iterate (k+1) b % 9 = 4) (ht : 0 < t) (htk : t ≤ k+1) :
    5 ≤ term t b := by
  obtain ⟨hs0, hs1⟩ := slack_bounds
  by_cases hle : t ≤ k
  · obtain ⟨hr, hp⟩ := run_values (fun i hi => hrun i (by omega) : ∀ i < t, iterate i b % 2 = 1)
    obtain ⟨hw0, hw1⟩ := potentialWeight_bounds (iterate t b)
    have hu : (2/3 : ℝ)^t ≤ 2/3 := by
      have := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) ht.ne'
      simpa using this
    have hu0 : (0:ℝ) < (2/3 : ℝ)^t := by positivity
    unfold term
    rw [hr, hp]
    have hprod : (1 - slack) * potentialWeight (iterate t b) * (2/3 : ℝ)^t ≤ 12 * (2/3 : ℝ)^t := by
      apply mul_le_mul_of_nonneg_right _ hu0.le
      nlinarith
    linarith
  · have htk' : t = k+1 := by omega
    subst htk'
    obtain ⟨hr, hp⟩ := run_values hrun
    have hne : ¬ iterate k b % 2 = 1 := by omega
    have hw : potentialWeight (iterate (k+1) b) = 447/64 := by
      unfold potentialWeight
      rw [ite_eq_right (by omega)]
    have hu : (2/3 : ℝ)^k ≤ 4/9 := by
      have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hk
      norm_num at this
      exact this
    have hu0 : (0:ℝ) < (2/3 : ℝ)^k := by positivity
    unfold term
    rw [ratio_succ, prefixWeight_succ, hr, hp, hw, ite_eq_right hne, ite_eq_right hne]
    nlinarith

/-- After the join each test of the partner is three quarters of the matching
test of `a`, plus 15/4. -/
theorem partner_late_term {a b k : ℕ} (i : ℕ)
    (hrunA : ∀ i < k+2, iterate i a % 2 = 1)
    (he0 : iterate (k+2) a % 2 = 0) (he1 : iterate (k+3) a % 2 = 0)
    (hrunB : ∀ i < k, iterate i b % 2 = 1) (heB : iterate k b % 2 = 0)
    (hoB : iterate (k+1) b % 2 = 1) (hjoin : iterate (k+2) b = iterate (k+4) a) :
    term (k+2+i) b = (3/4) * term (k+4+i) a + 15/4 := by
  obtain ⟨hrA, hpA⟩ := run_values hrunA
  obtain ⟨hrB, hpB⟩ := run_values hrunB
  have n0 : ¬ iterate (k+2) a % 2 = 1 := by omega
  have n1 : ¬ iterate (k+3) a % 2 = 1 := by omega
  have nB : ¬ iterate k b % 2 = 1 := by omega
  have rA : ratio (k+4) a = (16/9) * (2/3 : ℝ)^k := by
    rw [show k+4 = (k+2)+1+1 by omega, ratio_succ, ratio_succ, hrA,
      show k+2+1 = k+3 by omega, ite_eq_right n0, ite_eq_right n1, pow_succ, pow_succ]
    ring
  have pA : prefixWeight (k+4) a = 3 - (4/3) * (2/3 : ℝ)^k := by
    rw [show k+4 = (k+2)+1+1 by omega, prefixWeight_succ, prefixWeight_succ, hpA,
      show k+2+1 = k+3 by omega, ite_eq_right n0, ite_eq_right n1, pow_succ, pow_succ]
    ring
  have rB : ratio (k+2) b = (4/3) * (2/3 : ℝ)^k := by
    rw [show k+2 = k+1+1 by omega, ratio_succ, ratio_succ, hrB, ite_eq_right nB, ite_eq_left hoB]
    ring
  have pB : prefixWeight (k+2) b = 3 - (2/3 : ℝ)^k := by
    rw [show k+2 = k+1+1 by omega, prefixWeight_succ, prefixWeight_succ, ratio_succ, hpB, hrB,
      ite_eq_right nB, ite_eq_right nB, ite_eq_left hoB]
    ring
  rw [term_add (k+2) i b, term_add (k+4) i a, hjoin, rA, pA, rB, pB]
  ring

/-! ### Tags of parity words -/

/-- The tag of the first `m` parity bits of `x`. -/
def wordTag : ℕ → ℕ → Paired.Tag
  | 0, _ => 0
  | m+1, x => Paired.tagAfter m (wordTag m x) (decide (iterate m x % 2 = 1))

theorem wordTag_succ (m x : ℕ) (b : Bool) (hb : iterate m x % 2 = b.toNat) :
    wordTag (m+1) x = Paired.tagAfter m (wordTag m x) b := by
  rw [wordTag]
  congr 1
  cases b <;> simp_all

theorem tagAfter_val (m : ℕ) (t : Paired.Tag) (odd : Bool) :
    (Paired.tagAfter m t odd).val =
      if t.val = 0 then (if m + 1 < 40 then (if odd then 0 else 1) else 4)
      else if t.val = 1 then (if odd then (if 3 ≤ m then 3 else 4) else (if 5 ≤ m then 2 else 4))
      else t.val := by
  unfold Paired.tagAfter
  split_ifs <;> rfl

/-- What the first three tags say about the word. -/
theorem wordTag_shape (x : ℕ) : ∀ m,
    ((wordTag m x).val = 0 → m < 40 ∧ ∀ i < m, iterate i x % 2 = 1) ∧
    ((wordTag m x).val = 1 → m < 40 ∧ 1 ≤ m ∧ (∀ i < m - 1, iterate i x % 2 = 1) ∧
      iterate (m - 1) x % 2 = 0) ∧
    ((wordTag m x).val = 2 → ∃ n, 4 ≤ n ∧ n ≤ 38 ∧ n + 2 ≤ m ∧
      (∀ i < n, iterate i x % 2 = 1) ∧ iterate n x % 2 = 0 ∧ iterate (n+1) x % 2 = 0) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun _ => ⟨by omega, fun i hi => by omega⟩, fun h => ?_, fun h => ?_⟩ <;>
      simp [wordTag] at h
  | succ m ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    by_cases hp : iterate m x % 2 = 1
    · have hval := tagAfter_val m (wordTag m x) true
      rw [← wordTag_succ m x true (by simpa using hp)] at hval
      simp only [ite_true] at hval
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [hval] at h
        split_ifs at h with h0 hm h1 h3
        · obtain ⟨_, hrun⟩ := ih0 h0
          refine ⟨hm, fun i hi => ?_⟩
          by_cases hi' : i < m
          · exact hrun i hi'
          · rw [show i = m by omega]
            exact hp
        all_goals omega
      · rw [hval] at h
        split_ifs at h with h0 hm h1 h3 <;> omega
      · rw [hval] at h
        split_ifs at h with h0 hm h1 h3
        all_goals try omega
        obtain ⟨n, h4, h38, hn, hrun, e0, e1⟩ := ih2 h
        exact ⟨n, h4, h38, by omega, hrun, e0, e1⟩
    · have hp0 : iterate m x % 2 = 0 := by omega
      have hval := tagAfter_val m (wordTag m x) false
      rw [← wordTag_succ m x false (by simpa using hp0)] at hval
      simp only [Bool.false_eq_true, ite_false] at hval
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [hval] at h
        split_ifs at h with h0 hm h1 h5
        all_goals omega
      · rw [hval] at h
        split_ifs at h with h0 hm h1 h5
        · obtain ⟨_, hrun⟩ := ih0 h0
          exact ⟨hm, by omega, fun i hi => hrun i (by omega), by simpa using hp0⟩
        all_goals omega
      · rw [hval] at h
        split_ifs at h with h0 hm h1 h5
        all_goals try omega
        · obtain ⟨_, hm1, hrun, he⟩ := ih1 h1
          refine ⟨m - 1, by omega, by omega, by omega, hrun, he, ?_⟩
          rw [show m - 1 + 1 = m by omega]
          exact hp0
        · obtain ⟨n, h4, h38, hn, hrun, e0, e1⟩ := ih2 h
          exact ⟨n, h4, h38, by omega, hrun, e0, e1⟩

theorem wordTag_lt (m x : ℕ) (h : (wordTag m x).val < 2) : m < 40 := by
  obtain ⟨h0, h1, _⟩ := wordTag_shape x m
  by_cases hz : (wordTag m x).val = 0
  · exact (h0 hz).1
  · exact (h1 (by omega)).1

/-- A word that begins with `k` odd steps, a halving and an odd step. -/
def PartnerWord (x : ℕ) : Prop :=
  ∃ k, 2 ≤ k ∧ k ≤ 36 ∧ (∀ i < k, iterate i x % 2 = 1) ∧ iterate k x % 2 = 0 ∧
    iterate (k+1) x % 2 = 1

theorem partner_tag {x : ℕ} (h : PartnerWord x) (m : ℕ) :
    (wordTag m x).val = 0 ∨ (wordTag m x).val = 1 ∨ (wordTag m x).val = 3 := by
  obtain ⟨k, hk2, hk36, hrun, he, ho⟩ := h
  have hzero : ∀ i ≤ k, (wordTag i x).val = 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hval := tagAfter_val i (wordTag i x) true
      rw [← wordTag_succ i x true (by simpa using hrun i (by omega))] at hval
      rw [hval, ite_eq_left (ih (by omega)), ite_eq_left (by omega)]
      rfl
  have hone : (wordTag (k+1) x).val = 1 := by
    have hval := tagAfter_val k (wordTag k x) false
    rw [← wordTag_succ k x false (by simpa using he)] at hval
    rw [hval, ite_eq_left (hzero k le_rfl), ite_eq_left (by omega)]
    rfl
  have hthree : ∀ i, (wordTag (k+2+i) x).val = 3 := by
    intro i
    induction i with
    | zero =>
      have hval := tagAfter_val (k+1) (wordTag (k+1) x) true
      rw [← wordTag_succ (k+1) x true (by simpa using ho)] at hval
      rw [hval, ite_eq_right (by omega), ite_eq_left hone]
      simp only [ite_true]
      rw [ite_eq_left (by omega)]
    | succ i ih =>
      by_cases hp : iterate (k+2+i) x % 2 = 1
      · have hval := tagAfter_val (k+2+i) (wordTag (k+2+i) x) true
        rw [← wordTag_succ (k+2+i) x true (by simpa using hp)] at hval
        rw [show k+2+(i+1) = k+2+i+1 by omega, hval, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ih
      · have hval := tagAfter_val (k+2+i) (wordTag (k+2+i) x) false
        rw [← wordTag_succ (k+2+i) x false (by simpa using (show iterate (k+2+i) x % 2 = 0 by omega))]
          at hval
        rw [show k+2+(i+1) = k+2+i+1 by omega, hval, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ih
  rcases Nat.lt_or_ge m (k+1) with hm | hm
  · exact Or.inl (hzero m (by omega))
  · rcases Nat.eq_or_lt_of_le hm with hm | hm
    · exact Or.inr (Or.inl (hm ▸ hone))
    · have := hthree (m - (k+2))
      rw [show k+2+(m-(k+2)) = m by omega] at this
      exact Or.inr (Or.inr this)

theorem partner_tag_late {x m : ℕ} (h : PartnerWord x) (hm : 40 ≤ m) : (wordTag m x).val = 3 := by
  rcases partner_tag h m with h0 | h1 | h3
  · have := wordTag_lt m x (by omega); omega
  · have := wordTag_lt m x (by omega); omega
  · exact h3

/-! ### Starts, and the capacity of one parity word -/

abbrev RecTag := Paired.Tag
abbrev PGrid := Paired.GridIndex

/-- What the recurrence needs of a start, whether it lies on a cycle or is a partner. -/
def StartOK (x : ℕ) : Prop :=
  shellLength x ≤ 525 ∧ x % 2 = 1 ∧ (x % 9 = 2 ∨ x % 9 = 8) ∧ floorValue ≤ x ∧
  (Recurrence.floor : ℚ) * (3/2) < x ∧ (Recurrence.floor : ℚ) * Recurrence.gain6 x ≤ x ∧
  AncestorsAboveFloor (endpoint x)

theorem startOK_of_eligible {x : ℕ} (h : EligibleStart x) : StartOK x :=
  ⟨h.1, h.2.1, h.2.2.1, eligible_floor h, Recurrence.active_floor (eligible_active h) h.2.2.2.1,
    Recurrence.start_gain (by have := h.2.1; omega) h.2.2.2.1, h.2.2.2.2⟩

/-- Starts of one shell with a common parity word: the leading digits fit the shell weight. -/
theorem shell_capacity_sum {S : Finset ℕ} {m : ℕ} {r : RecResidue} {c : RecColumn}
    (hS : ∀ x ∈ S, StartOK x ∧ shellLength x = m ∧ iterate m x % 9 = Recurrence.residue r ∧
      Recurrence.ColumnCovers m c (oddCount m x))
    (hpre : ∀ x ∈ S, ∀ y ∈ S, SameParityPrefix m x y) :
    (∑ x ∈ S, recip x) ≤
      ((Recurrence.weights Recurrence.weightTable (Recurrence.phase m)
        (if c.val = 57 then 27 else
          Recurrence.leastDigit (Recurrence.represented (Recurrence.ref m) c) r) : ℚ) : ℝ) / 2^m := by
  let b := if c.val = 57 then 27 else
    Recurrence.leastDigit (Recurrence.represented (Recurrence.ref m) c) r
  let W := Recurrence.weights Recurrence.weightTable (Recurrence.phase m) b
  change _ ≤ (W:ℝ) / 2^m
  have hb : 27 ≤ b := by
    unfold b
    split
    · exact le_rfl
    · exact le_max_left ..
  have p_pow : (0:ℝ) < 2^m := by positivity
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    have hW : 0 ≤ W := by
      unfold W
      rw [Recurrence.weights_eq _ _ (Recurrence.phase_lt m) hb]
      exact Recurrence.shellWeight_nonneg _ _
    have hW' : (0:ℝ) ≤ W := by exact_mod_cast hW
    positivity
  obtain ⟨z, hz⟩ := hne
  let a := z % 2^m
  let digit (x : ℕ) := x / 2^m
  have main (x : ℕ) (hx : x ∈ S) :
      27 ≤ digit x ∧ digit x < 54 ∧ b ≤ digit x ∧ Recurrence.active x ∧
      x = digit x * 2^m + a ∧
      (Recurrence.floor : ℚ)*(3/2) < ((digit x:ℚ)+1)*2^m ∧
      (Recurrence.floor : ℚ)*Recurrence.gain6 x < ((digit x:ℚ)+1)*2^m := by
    obtain ⟨hok, hmx, hr, hc⟩ := hS x hx
    obtain ⟨_, hodd, hact, hfl, hf32, hgain, hend⟩ := hok
    have ha : Recurrence.active x := by simpa [Recurrence.active] using hact
    have hpos : 0 < x := by omega
    have hbm : 27 ≤ digit x ∧ digit x < 54 := by
      simpa only [hmx] using leading_digit ((by decide : 27 ≤ floorValue).trans hfl)
    have hmod : x % 2^m = a := DivergenceVerification.sameParityPrefix_mod _ _ _ (hpre x hx z hz)
    have hxEq : x = digit x * 2^m + a := by
      dsimp only [digit]
      rw [← hmod, Nat.div_add_mod']
    have hxUpper : (x:ℚ) < ((digit x:ℚ)+1) * 2^m := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity)).mp
        (show x / 2^m < digit x+1 from Nat.lt_succ_self _)
    refine ⟨hbm.1, hbm.2, ?_, ha, hxEq, hf32.trans hxUpper, hgain.trans_lt hxUpper⟩
    by_cases htop : c.val = 57
    · simpa only [b, htop, ite_true] using hbm.1
    · have hp : oddCount m x ≤ Recurrence.represented (Recurrence.ref m) c :=
        Recurrence.represented_ge hc htop
      have hy : 0 < iterate m x := IndependentMerger.iterate_pos hpos _
      have heA : Recurrence.AncestorsAtFloor (iterate m x) := by
        change AncestorsAboveFloor (iterate m x)
        simpa only [endpoint, hmx] using hend
      have hyDiv : iterate m x / 3^oddCount m x = digit x := (endpoint_quotient m x).symm
      have hyUpper : (iterate m x : ℚ) < ((digit x:ℚ)+1)*3^oddCount m x := by
        have hlt : iterate m x / 3^oddCount m x < digit x+1 := by rw [hyDiv]; omega
        exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity)).mp hlt
      have hyGain := (Recurrence.end_gain hy heA).trans_lt hyUpper
      have he : Recurrence.gain2 (iterate m x) = Recurrence.gain2 (Recurrence.residue r) := by
        unfold Recurrence.gain2
        apply congrArg Recurrence.gains2.get
        apply Fin.ext
        exact hr.trans (Nat.mod_eq_of_lt (Recurrence.residue_lt r)).symm
      rw [he] at hyGain
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) hp)
        (show 0 ≤ (digit x:ℚ)+1 by positivity)
      simpa only [b, htop, ite_false] using Recurrence.leastDigit_le hbm.1 (hyGain.trans_le hh)
  have hinj : Set.InjOn digit S := by
    intro x hx y hy eq
    rw [(main x hx).2.2.2.2.1, (main y hy).2.2.2.2.1, eq]
  have hweight : (∑ x ∈ S, 1/(digit x:ℝ)) ≤ (W:ℝ) := by
    have h : (∑ b' ∈ S.image digit, 1/(b':ℚ)) ≤ W := by
      apply Recurrence.shell_capacity _ _ _ _ hb
      intro b' h'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
      obtain ⟨h₁,h₂,h₃,ha,hx',h₄,h₅⟩ := main x hx
      rw [← hx']
      exact ⟨h₁,h₂,h₃,ha,h₄,h₅⟩
    rw [sum_image hinj] at h
    have h' := Rat.cast_le (K := ℝ) |>.mpr h
    push_cast at h'
    exact h'
  calc
    (∑ x ∈ S, recip x) ≤ ∑ x ∈ S, (1 / (digit x:ℝ))/2^m := by
      apply sum_le_sum
      intro x hx
      have he := main x hx
      unfold recip
      rw [div_div]
      have hle : (digit x:ℝ)*2^m ≤ x := by
        exact_mod_cast (show digit x * 2^m ≤ x by omega)
      exact one_div_le_one_div_of_le
        (mul_pos (by exact_mod_cast (show 0 < digit x by omega)) p_pow) hle
    _ = (∑ x ∈ S, 1/(digit x:ℝ)) / 2^m := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hweight p_pow.le

/-- The partners of one shell with a common parity word fit the partnered weight. -/
theorem partner_capacity_sum {S : Finset ℕ} {s : ℕ}
    (hS : ∀ x ∈ S, 27 ≤ x ∧ shellLength x = s ∧ (x % 27 = 8 ∨ x % 27 = 26))
    (hpre : ∀ x ∈ S, ∀ y ∈ S, SameParityPrefix s x y) :
    (∑ x ∈ S, recip x) ≤ ((Paired.partnered s : ℚ) : ℝ) / 2^s := by
  have p_pow : (0:ℝ) < 2^s := by positivity
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    have hP : (0:ℝ) ≤ (Paired.partnered s : ℚ) := by exact_mod_cast Paired.partnered_nonneg s
    positivity
  obtain ⟨z, hz⟩ := hne
  let a := z % 2^s
  let digit (x : ℕ) := x / 2^s
  have main (x : ℕ) (hx : x ∈ S) :
      27 ≤ digit x ∧ digit x < 54 ∧ x = digit x * 2^s + a ∧
      ((digit x * 2^s + a) % 27 = 8 ∨ (digit x * 2^s + a) % 27 = 26) := by
    obtain ⟨h27, hsx, hmod27⟩ := hS x hx
    have hbm : 27 ≤ digit x ∧ digit x < 54 := by
      simpa only [hsx] using leading_digit h27
    have hmod : x % 2^s = a := DivergenceVerification.sameParityPrefix_mod _ _ _ (hpre x hx z hz)
    have hxEq : x = digit x * 2^s + a := by
      dsimp only [digit]
      rw [← hmod, Nat.div_add_mod']
    refine ⟨hbm.1, hbm.2, hxEq, ?_⟩
    rw [← hxEq]
    exact hmod27
  have hinj : Set.InjOn digit S := by
    intro x hx y hy eq
    rw [(main x hx).2.2.1, (main y hy).2.2.1, eq]
  have hweight : (∑ x ∈ S, 1/(digit x:ℝ)) ≤ ((Paired.partnered s : ℚ) : ℝ) := by
    have h : (∑ d ∈ S.image digit, 1/(d:ℚ)) ≤ Paired.partnered s := by
      apply Paired.partnered_capacity s a
      intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨h1, h2, _, h4⟩ := main x hx
      exact ⟨h1, h2, h4⟩
    rw [sum_image hinj] at h
    have h' := Rat.cast_le (K := ℝ) |>.mpr h
    push_cast at h'
    exact h'
  calc
    (∑ x ∈ S, recip x) ≤ ∑ x ∈ S, (1 / (digit x:ℝ))/2^s := by
      apply sum_le_sum
      intro x hx
      have he := main x hx
      unfold recip
      rw [div_div]
      have hle : (digit x:ℝ)*2^s ≤ x := by
        exact_mod_cast (show digit x * 2^s ≤ x by omega)
      exact one_div_le_one_div_of_le
        (mul_pos (by exact_mod_cast (show 0 < digit x by omega)) p_pow) hle
    _ = (∑ x ∈ S, 1/(digit x:ℝ)) / 2^s := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hweight p_pow.le

/-! ### Groups of starts with a common parity prefix -/

/-- A start dropped by the pairing: its tag at its own shell is 2 and the shell is at least 72. -/
def Dropped (x : ℕ) : Prop := (wordTag (shellLength x) x).val = 2 ∧ 72 ≤ shellLength x

def NormalStart (j x : ℕ) : Prop :=
  StartOK x ∧ viableTo (shellLength x) x j ∧ ¬ Dropped x

/-- A partner, tested only up to two steps before its shell length. -/
def PartnerStart (j x : ℕ) : Prop :=
  StartOK x ∧ 71 ≤ shellLength x ∧ (x % 27 = 8 ∨ x % 27 = 26) ∧ PartnerWord x ∧
    viableTo (shellLength x - 2) x j

structure Group (UN UB : Finset ℕ) (j m : ℕ) (t : RecTag) (r : RecResidue) (c : RecColumn)
    (g : PGrid) : Prop where
  normal : ∀ x ∈ UN, NormalStart j x ∧ m ≤ shellLength x ∧
    Paired.GridCovers g (unrounded j m x)
  partner : ∀ x ∈ UB, PartnerStart j x ∧ m ≤ shellLength x ∧
    (m + 2 ≤ shellLength x → Paired.GridCovers g (unrounded j m x))
  common : ∀ x ∈ UN ∪ UB, StartOK x ∧ iterate m x % 9 = Recurrence.residue r ∧
    Recurrence.ColumnCovers m c (oddCount m x) ∧ wordTag m x = t
  pre : ∀ x ∈ UN ∪ UB, ∀ y ∈ UN ∪ UB, SameParityPrefix m x y
  disj : Disjoint UN UB

theorem viableTo_threshold {w x j m : ℕ} (hv : viableTo w x j) (hm : 0 < m)
    (hb : m ≤ w) {r : RecResidue} (hr : iterate m x % 9 = Recurrence.residue r) :
    ((Recurrence.potential r * (1-Recurrence.slack) : ℚ) : ℝ) ≤ unrounded j m x := by
  have h := hv m hm hb
  rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, recurrence_slack_cast, potential_cast hr, mul_comm]
  exact h

theorem group_child {UN UB : Finset ℕ} {j m : ℕ} {t : RecTag} {r : RecResidue} {c : RecColumn}
    {g : PGrid} (hG : Group UN UB j m t r c g) (b : Bool) :
    Group (UN.filter fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat)
      (UB.filter fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat) j (m+1)
      (Paired.tagAfter m t b) (Recurrence.residueAfter r b)
      (Recurrence.columnAfter (Recurrence.ref (m+1) - Recurrence.ref m) c b)
      (Paired.gridAfter r b g) := by
  have hres (x : ℕ) (hx : x ∈ UN ∪ UB) (hb : iterate m x % 2 = b.toNat) :
      iterate (m+1) x % 9 = Recurrence.residue (Recurrence.residueAfter r b) :=
    Recurrence.step_residue (hG.common x hx).2.1 b hb
  have hmem (x : ℕ)
      (hx : x ∈ (UN.filter fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat) ∪
        (UB.filter fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat)) :
      x ∈ UN ∪ UB ∧ iterate m x % 2 = b.toNat := by
    rw [← filter_union] at hx
    exact ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩
  constructor
  · intro x hx
    obtain ⟨hxU, hm, hb⟩ := mem_filter.mp hx
    obtain ⟨hns, _, hg⟩ := hG.normal x hxU
    exact ⟨hns, hm, Paired.grid_next b hg (unrounded_step j m x b hb)
      (viableTo_threshold hns.2.1 (by omega) hm (hres x (mem_union_left _ hxU) hb))⟩
  · intro x hx
    obtain ⟨hxU, hm, hb⟩ := mem_filter.mp hx
    obtain ⟨hps, _, hg⟩ := hG.partner x hxU
    exact ⟨hps, hm, fun h3 => Paired.grid_next b (hg (by omega)) (unrounded_step j m x b hb)
      (viableTo_threshold hps.2.2.2.2 (by omega) (by omega)
        (hres x (mem_union_right _ hxU) hb))⟩
  · intro x hx
    obtain ⟨hxU, hb⟩ := hmem x hx
    obtain ⟨hok, hr, hc, ht⟩ := hG.common x hxU
    refine ⟨hok, hres x hxU hb, ?_, ?_⟩
    · rw [oddCount_step m x b hb]
      exact Recurrence.column_next hc b
    · rw [wordTag_succ m x b hb, ht]
  · intro x hx y hy i hi
    obtain ⟨hxU, hxb⟩ := hmem x hx
    obtain ⟨hyU, hyb⟩ := hmem y hy
    by_cases h : i < m
    · exact hG.pre x hxU y hyU i h
    · rw [show i = m by omega, hxb, hyb]
  · exact disjoint_filter_filter hG.disj

/-! ### Payments -/

noncomputable def widthR : ℝ := maxCharge / 24

theorem width_cast : ((Paired.width : ℚ) : ℝ) = widthR := by
  norm_num [Paired.width, Recurrence.layerCount, widthR, maxCharge]

theorem widthR_pos : 0 < widthR := by norm_num [widthR, maxCharge]

noncomputable def part (m : ℕ) : ℝ := ((Paired.partnered m : ℚ) : ℝ)

theorem part_nonneg (m : ℕ) : 0 ≤ part m := by
  unfold part
  exact_mod_cast Paired.partnered_nonneg m

/-- The partnered weight of shell `m`, when that shell is prepaid. -/
noncomputable def gate (m : ℕ) : ℝ := if 71 ≤ m ∧ m ≤ 525 then part m else 0

theorem gate_nonneg (m : ℕ) : 0 ≤ gate m := by
  unfold gate
  split
  · exact part_nonneg m
  · exact le_rfl

/-- What a group with tag 3 has been paid in advance, from one and two steps above. -/
noncomputable def prepaid (t : RecTag) (m : ℕ) : ℝ :=
  if t.val = 3 then widthR * (gate m + gate (m+1)) / 2^m else 0

theorem prepaid_nonneg (t : RecTag) (m : ℕ) : 0 ≤ prepaid t m := by
  unfold prepaid
  split
  · have := gate_nonneg m
    have := gate_nonneg (m+1)
    have := widthR_pos
    positivity
  · exact le_rfl

theorem prepaid_zero {t : RecTag} {m : ℕ} (h : t.val ≠ 3 ∨ m + 1 < 71) : prepaid t m = 0 := by
  unfold prepaid
  split
  · have hm : m + 1 < 71 := by omega
    rw [gate, gate, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · rfl

theorem prepaid_children (t : RecTag) (m : ℕ) (ht : t.val < 2 → m < 40) :
    prepaid (Paired.tagAfter m t false) (m+1) + prepaid (Paired.tagAfter m t true) (m+1) =
      if t.val = 3 then widthR * (gate (m+1) + gate (m+2)) / 2^m else 0 := by
  by_cases h3 : t.val = 3
  · have hsame (b : Bool) : Paired.tagAfter m t b = t := by
      apply Fin.ext
      rw [tagAfter_val, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hsame, hsame, ite_eq_left h3, prepaid, ite_eq_left h3, pow_succ]
    field_simp
    ring
  · have hz (b : Bool) : prepaid (Paired.tagAfter m t b) (m+1) = 0 := by
      apply prepaid_zero
      rw [tagAfter_val]
      split_ifs <;> omega
    rw [hz, hz, ite_eq_right h3, add_zero]

/-- What the recurrence pays at one state covers the shell weight, less the part
prepaid for this shell, plus the prepayment for the shell two steps on. -/
theorem payment_covers (t : RecTag) (m q : ℕ) (r : RecResidue) (c : RecColumn) (hm : m ≤ 525) :
    widthR * ((if t.val = 2 ∧ 72 ≤ m then 0 else
        ((Recurrence.weights Recurrence.weightTable (Recurrence.phase m)
          (if c.val = 57 then 27 else Recurrence.leastDigit (Recurrence.represented q c) r) : ℚ) : ℝ))
        - (if t.val = 3 then gate m else 0) + (if t.val = 3 then gate (m+2) else 0)) ≤
      (Paired.payment (Recurrence.weights Recurrence.weightTable)
        (Paired.partneredAt Paired.partneredTable) t m q r c : ℝ) / (Recurrence.scale : ℝ) := by
  let F : ℚ := Recurrence.weights Recurrence.weightTable (Recurrence.phase m)
    (if c.val = 57 then 27 else Recurrence.leastDigit (Recurrence.represented q c) r)
  let onTime : ℚ :=
    if t.val = 2 ∧ 72 ≤ m then 0
    else if t.val = 3 ∧ 71 ≤ m then max (F - Paired.partneredAt Paired.partneredTable m) 0
    else F
  let early : ℕ :=
    if t.val = 3 ∧ 71 ≤ m + 2 ∧ m + 2 ≤ Recurrence.horizon then
      Recurrence.roundUp (Paired.width * Paired.partneredAt Paired.partneredTable (m + 2) *
        (Recurrence.scale : ℚ))
    else 0
  have hpay : Paired.payment (Recurrence.weights Recurrence.weightTable)
      (Paired.partneredAt Paired.partneredTable) t m q r c =
        Recurrence.roundUp (Paired.width * onTime * (Recurrence.scale : ℚ)) + early := rfl
  have hscale : (0:ℝ) < (Recurrence.scale : ℝ) := by norm_num
  have hround : widthR * (onTime : ℝ) * (Recurrence.scale : ℝ) ≤
      (Recurrence.roundUp (Paired.width * onTime * (Recurrence.scale : ℚ)) : ℝ) := by
    have h := Recurrence.le_roundUp (Paired.width * onTime * (Recurrence.scale : ℚ))
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    rw [width_cast] at h'
    exact_mod_cast h'
  have hearly : widthR * (if t.val = 3 then gate (m+2) else 0) * (Recurrence.scale : ℝ) ≤
      (early : ℝ) := by
    by_cases h3 : t.val = 3 ∧ 71 ≤ m + 2 ∧ m + 2 ≤ Recurrence.horizon
    · have he : early = Recurrence.roundUp (Paired.width *
          Paired.partneredAt Paired.partneredTable (m + 2) * (Recurrence.scale : ℚ)) := by
        simp only [early, ite_eq_left h3]
      have h := Recurrence.le_roundUp (Paired.width *
          Paired.partnered (m + 2) * (Recurrence.scale : ℚ))
      have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      rw [width_cast] at h'
      rw [he, ite_eq_left h3.1, gate, ite_eq_left ⟨h3.2.1, h3.2.2⟩, part,
        Paired.partneredAt_eq (m+2) (by omega)]
      exact_mod_cast h'
    · have hg : (if t.val = 3 then gate (m+2) else 0) = 0 := by
        by_cases ht : t.val = 3
        · have hH : Recurrence.horizon = 525 := rfl
          rw [ite_eq_left ht, gate, ite_eq_right (by omega)]
        · rw [ite_eq_right ht]
      rw [hg, mul_zero, zero_mul]
      positivity
  have hon : (if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) - (if t.val = 3 then gate m else 0) ≤
      (onTime : ℝ) := by
    by_cases h2 : t.val = 2 ∧ 72 ≤ m
    · have h3 : ¬ t.val = 3 := by omega
      simp only [onTime, ite_eq_left h2, ite_eq_right h3]
      norm_num
    · by_cases h3 : t.val = 3 ∧ 71 ≤ m
      · have hP : ((Paired.partneredAt Paired.partneredTable m : ℚ) : ℝ) = gate m := by
          rw [Paired.partneredAt_eq m (by omega), gate, ite_eq_left ⟨h3.2, hm⟩, part]
        simp only [onTime, ite_eq_right h2, ite_eq_left h3, ite_eq_left h3.1]
        push_cast
        rw [hP]
        exact le_max_left _ _
      · have hg : (if t.val = 3 then gate m else 0) = 0 := by
          by_cases ht : t.val = 3
          · rw [ite_eq_left ht, gate, ite_eq_right (by omega)]
          · rw [ite_eq_right ht]
        simp only [onTime, ite_eq_right h2, ite_eq_right h3]
        rw [hg, sub_zero]
  have hmul := mul_le_mul_of_nonneg_left hon widthR_pos.le
  have hmul' := mul_le_mul_of_nonneg_right hmul hscale.le
  have hsum : widthR * ((if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) -
      (if t.val = 3 then gate m else 0) + (if t.val = 3 then gate (m+2) else 0)) *
        (Recurrence.scale : ℝ) ≤
      (Recurrence.roundUp (Paired.width * onTime * (Recurrence.scale : ℚ)) : ℝ) + (early : ℝ) := by
    linarith [hround, hearly, hmul']
  rw [hpay, le_div_iff₀ hscale, Nat.cast_add]
  exact hsum

/-! ### The induction over the depth -/

/-- A set of starts with shell length at least `m` splits by shell `m` and the next bit. -/
theorem split_by_bit (U : Finset ℕ) (m : ℕ) (h : ∀ x ∈ U, m ≤ shellLength x) (f : ℕ → ℝ) :
    (∑ x ∈ U, f x) =
      (∑ x ∈ U.filter (fun x => m < shellLength x ∧ iterate m x % 2 = false.toNat), f x) +
      (∑ x ∈ U.filter (fun x => m < shellLength x ∧ iterate m x % 2 = true.toNat), f x) +
      (∑ x ∈ U.filter (fun x => shellLength x = m), f x) := by
  let B := U.filter (fun x => shellLength x = m)
  let child (b : Bool) := U.filter (fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat)
  have heq : U = (child false ∪ child true) ∪ B := by
    ext x
    simp only [child, B, mem_union, mem_filter, Bool.toNat_false, Bool.toNat_true]
    constructor
    · intro hx
      have hm := h x hx
      by_cases hEq : shellLength x = m
      · exact Or.inr ⟨hx, hEq⟩
      · have hlt := lt_of_le_of_ne hm (Ne.symm hEq)
        by_cases hEven : iterate m x % 2 = 0
        · exact Or.inl (Or.inl ⟨hx, hlt, hEven⟩)
        · exact Or.inl (Or.inr ⟨hx, hlt, by omega⟩)
    · tauto
  have hdis₁ : Disjoint (child false) (child true) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have he := (mem_filter.mp hx).2.2
    have ho := (mem_filter.mp hy).2.2
    change iterate m x % 2 = 0 at he
    change iterate m x % 2 = 1 at ho
    omega
  have hdis₂ : Disjoint (child false ∪ child true) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have he := (mem_filter.mp hy).2
    rcases mem_union.mp hx with h | h <;> have := (mem_filter.mp h).2.1 <;> omega
  change _ = (∑ x ∈ child false, f x) + (∑ x ∈ child true, f x) + ∑ x ∈ B, f x
  conv_lhs => rw [heq]
  rw [sum_union hdis₂, sum_union hdis₁]

/-- Partners whose own shell is `m` or `m + 1`: their tests have ended, and what
they are owed was prepaid. -/
theorem pending_bound {UN UB : Finset ℕ} {j m : ℕ} {t : RecTag} {r : RecResidue} {c : RecColumn}
    {g : PGrid} (hG : Group UN UB j m t r c g) :
    (∑ x ∈ UB.filter (fun x => shellLength x = m), recip x) ≤ gate m / 2^m ∧
    (∑ x ∈ UB.filter (fun x => shellLength x = m+1), recip x) ≤ gate (m+1) / 2^m := by
  have p_pow : (0:ℝ) < 2^m := by positivity
  have facts (x : ℕ) (hx : x ∈ UB) :
      27 ≤ x ∧ (x % 27 = 8 ∨ x % 27 = 26) ∧ 71 ≤ shellLength x ∧ shellLength x ≤ 525 := by
    obtain ⟨hps, _, _⟩ := hG.partner x hx
    exact ⟨(by decide : 27 ≤ floorValue).trans hps.1.2.2.2.1, hps.2.2.1, hps.2.1, hps.1.1⟩
  constructor
  · by_cases hne : (UB.filter (fun x => shellLength x = m)).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      have := gate_nonneg m
      positivity
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hzU, hzm⟩ := mem_filter.mp hz
    have hg : gate m = part m := by
      have := facts z hzU
      rw [gate, ite_eq_left (by omega)]
    rw [hg]
    apply partner_capacity_sum
    · intro x hx
      obtain ⟨hxU, hxm⟩ := mem_filter.mp hx
      exact ⟨(facts x hxU).1, hxm, (facts x hxU).2.1⟩
    · intro x hx y hy
      exact hG.pre x (mem_union_right _ (mem_filter.mp hx).1) y
        (mem_union_right _ (mem_filter.mp hy).1)
  · let S := UB.filter (fun x => shellLength x = m+1)
    change (∑ x ∈ S, recip x) ≤ _
    by_cases hne : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      have := gate_nonneg (m+1)
      positivity
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hzU, hzm⟩ := mem_filter.mp hz
    have hg : gate (m+1) = part (m+1) := by
      have := facts z hzU
      rw [gate, ite_eq_left (by omega)]
    have half (p : ℕ → Prop) [DecidablePred p]
        (hp : ∀ x ∈ S.filter p, ∀ y ∈ S.filter p, iterate m x % 2 = iterate m y % 2) :
        (∑ x ∈ S.filter p, recip x) ≤ part (m+1) / 2^(m+1) := by
      apply partner_capacity_sum
      · intro x hx
        obtain ⟨hxU, hxm⟩ := mem_filter.mp (mem_filter.mp hx).1
        exact ⟨(facts x hxU).1, hxm, (facts x hxU).2.1⟩
      · intro x hx y hy i hi
        by_cases h : i < m
        · exact hG.pre x (mem_union_right _ (mem_filter.mp (mem_filter.mp hx).1).1) y
            (mem_union_right _ (mem_filter.mp (mem_filter.mp hy).1).1) i h
        · rw [show i = m by omega]
          exact hp x hx y hy
    have h0 := half (fun x => iterate m x % 2 = 0) (by
      intro x hx y hy
      rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])
    have h1 := half (fun x => ¬ iterate m x % 2 = 0) (by
      intro x hx y hy
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega)
    rw [← sum_filter_add_sum_filter_not S (fun x => iterate m x % 2 = 0), hg]
    have he : part (m+1) / 2^m = part (m+1) / 2^(m+1) + part (m+1) / 2^(m+1) := by
      rw [pow_succ]
      field_simp
      ring
    rw [he]
    exact add_le_add h0 h1

/-- A group that still holds a partner past its tests has tag 3. -/
theorem pending_tag {UN UB : Finset ℕ} {j m : ℕ} {t : RecTag} {r : RecResidue} {c : RecColumn}
    {g : PGrid} (hG : Group UN UB j m t r c g) {x : ℕ} (hx : x ∈ UB)
    (hs : shellLength x < m + 2) : t.val = 3 := by
  obtain ⟨hps, _, _⟩ := hG.partner x hx
  rw [← (hG.common x (mem_union_right _ hx)).2.2.2]
  exact partner_tag_late hps.2.2.2.1 (by have := hps.2.1; omega)

noncomputable def raw (x : ℕ) : ℝ := recip x * widthR

theorem paired_prefix_bound (j : ℕ) (n : ℕ) :
    ∀ (m : ℕ) (UN UB : Finset ℕ) (t : RecTag) (r : RecResidue) (c : RecColumn) (g : PGrid),
      m+n = Recurrence.horizon+1 → Group UN UB j m t r c g →
      (∑ x ∈ UN, raw x) + (∑ x ∈ UB, raw x) ≤
        (Paired.cell n t r c g : ℝ) / ((Recurrence.scale : ℝ)*2^m) + prepaid t m := by
  have hH : Recurrence.horizon = 525 := rfl
  induction n with
  | zero =>
    intro m UN UB t r c g hmn hG
    have hN : UN = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hns, hm, _⟩ := hG.normal x hx
      have := hns.1.1
      omega
    have hB : UB = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hps, hm, _⟩ := hG.partner x hx
      have := hps.1.1
      omega
    rw [hN, hB, sum_empty, add_zero]
    have := prepaid_nonneg t m
    positivity
  | succ n ih =>
    intro m UN UB t r c g hmn hG
    have hm525 : m ≤ 525 := by omega
    have p_pow : (0:ℝ) < 2^m := by positivity
    have hscale : (0:ℝ) < (Recurrence.scale : ℝ) := by norm_num
    obtain ⟨pend0, pend1⟩ := pending_bound hG
    by_cases htr : UN = ∅ ∧ ∀ x ∈ UB, shellLength x < m + 2
    · -- No start is still being tested: only prepaid partners remain.
      obtain ⟨hUN, hlate⟩ := htr
      rw [hUN, sum_empty, zero_add]
      have hcell : (0:ℝ) ≤ (Paired.cell (n+1) t r c g : ℝ) / ((Recurrence.scale : ℝ)*2^m) := by
        positivity
      by_cases hUB : UB.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hUB, sum_empty]
        have := prepaid_nonneg t m
        linarith
      obtain ⟨z, hz⟩ := hUB
      have ht3 : t.val = 3 := pending_tag hG hz (hlate z hz)
      have hsplit : (∑ x ∈ UB, recip x) =
          (∑ x ∈ UB.filter (fun x => shellLength x = m), recip x) +
          ∑ x ∈ UB.filter (fun x => shellLength x = m+1), recip x := by
        rw [← sum_filter_add_sum_filter_not UB (fun x => shellLength x = m)]
        congr 1
        apply sum_congr _ (fun _ _ => rfl)
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨hx, hne⟩
          have := hlate x hx
          have := (hG.partner x hx).2.1
          exact ⟨hx, by omega⟩
        · rintro ⟨hx, he⟩
          exact ⟨hx, by omega⟩
      have hraw : (∑ x ∈ UB, raw x) = (∑ x ∈ UB, recip x) * widthR := by
        unfold raw
        rw [sum_mul]
      have hpre : prepaid t m = widthR * (gate m + gate (m+1)) / 2^m := by
        rw [prepaid, ite_eq_left ht3]
      have hle : (∑ x ∈ UB, recip x) * widthR ≤ widthR * (gate m + gate (m+1)) / 2^m := by
        rw [hsplit]
        have h := mul_le_mul_of_nonneg_right (add_le_add pend0 pend1) widthR_pos.le
        apply h.trans_eq
        field_simp
      rw [hraw, hpre]
      linarith
    · -- Some start is still being tested, so the state is live.
      obtain ⟨z, hzU, hzg⟩ : ∃ z ∈ UN ∪ UB, Paired.GridCovers g (unrounded j m z) := by
        by_cases hUN : UN = ∅
        · have hex : ¬ ∀ x ∈ UB, shellLength x < m + 2 := fun h => htr ⟨hUN, h⟩
          push Not at hex
          obtain ⟨x, hx, hxs⟩ := hex
          exact ⟨x, mem_union_right _ hx, (hG.partner x hx).2.2 hxs⟩
        · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hUN
          exact ⟨x, mem_union_left _ hx, (hG.normal x hx).2.2⟩
      have hgn : g.val ≠ 0 := hzg.1
      have hlen : Recurrence.horizon - n = m := by omega
      have htlt : t.val < 2 → m < 40 := by
        intro h2
        exact wordTag_lt m z (by rw [(hG.common z hzU).2.2.2]; exact h2)
      have htag : ¬ (t.val < 2 ∧ 40 ≤ Recurrence.horizon - n) := by
        rintro ⟨h2, h40⟩
        have := htlt h2
        omega
      have hh (b : Bool) := ih (m+1) _ _ _ _ _ _ (by omega) (group_child hG b)
      have e0 := hh false
      have e1 := hh true
      rw [pow_succ, ← mul_assoc] at e0 e1
      have hcs := Paired.cell_succ n t r c g htag
      simp only [] at hcs
      rw [hlen, ite_eq_right hgn] at hcs
      -- The shell-m members of the group.
      let BN := UN.filter (fun x => shellLength x = m)
      let BB := UB.filter (fun x => shellLength x = m)
      have hBdis : Disjoint BN BB := disjoint_filter_filter hG.disj
      let F : ℚ := Recurrence.weights Recurrence.weightTable (Recurrence.phase m)
        (if c.val = 57 then 27 else
          Recurrence.leastDigit (Recurrence.represented (Recurrence.ref m) c) r)
      have hcap : (∑ x ∈ BN ∪ BB, recip x) ≤ (F:ℝ) / 2^m := by
        apply shell_capacity_sum
        · intro x hx
          have hxU : x ∈ UN ∪ UB ∧ shellLength x = m := by
            rcases mem_union.mp hx with h | h
            · exact ⟨mem_union_left _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
            · exact ⟨mem_union_right _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
          obtain ⟨hok, hr, hc, _⟩ := hG.common x hxU.1
          exact ⟨hok, hxU.2, hr, hc⟩
        · intro x hx y hy
          have hmem (w : ℕ) (hw : w ∈ BN ∪ BB) : w ∈ UN ∪ UB := by
            rcases mem_union.mp hw with h | h
            · exact mem_union_left _ (mem_filter.mp h).1
            · exact mem_union_right _ (mem_filter.mp h).1
          exact hG.pre x (hmem x hx) y (hmem y hy)
      have hdrop : t.val = 2 ∧ 72 ≤ m → (∑ x ∈ BN ∪ BB, recip x) = 0 := by
        intro h2
        have hBN : BN = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxU, hxm⟩ := mem_filter.mp hx
          obtain ⟨hns, _, _⟩ := hG.normal x hxU
          apply hns.2.2
          have htx := (hG.common x (mem_union_left _ hxU)).2.2.2
          exact ⟨by rw [hxm, htx]; exact h2.1, by rw [hxm]; exact h2.2⟩
        have hBB : BB = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxU, hxm⟩ := mem_filter.mp hx
          obtain ⟨hps, _, _⟩ := hG.partner x hxU
          have htx := (hG.common x (mem_union_right _ hxU)).2.2.2
          have := partner_tag hps.2.2.2.1 m
          rw [htx] at this
          omega
        rw [hBN, hBB, union_empty, sum_empty]
      have hshell : (∑ x ∈ BN, raw x) + (∑ x ∈ BB, raw x) ≤
          widthR * (if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) / 2^m := by
        rw [← sum_union hBdis]
        have hraw : (∑ x ∈ BN ∪ BB, raw x) = (∑ x ∈ BN ∪ BB, recip x) * widthR := by
          unfold raw
          rw [sum_mul]
        rw [hraw]
        by_cases h2 : t.val = 2 ∧ 72 ≤ m
        · rw [hdrop h2, ite_eq_left h2]
          simp
        · rw [ite_eq_right h2]
          have h := mul_le_mul_of_nonneg_right hcap widthR_pos.le
          apply h.trans_eq
          field_simp
      have hpay := payment_covers t m (Recurrence.ref m) r c hm525
      have hkids := prepaid_children t m htlt
      have hpre : prepaid t m = if t.val = 3 then widthR * (gate m + gate (m+1)) / 2^m else 0 := rfl
      have hstar :
          prepaid (Paired.tagAfter m t false) (m+1) + prepaid (Paired.tagAfter m t true) (m+1) +
            ((∑ x ∈ BN, raw x) + (∑ x ∈ BB, raw x)) ≤
          (Paired.payment (Recurrence.weights Recurrence.weightTable)
            (Paired.partneredAt Paired.partneredTable) t m (Recurrence.ref m) r c : ℝ) /
              ((Recurrence.scale : ℝ) * 2^m) + prepaid t m := by
        have hdiv := div_le_div_of_nonneg_right hpay p_pow.le
        rw [div_div] at hdiv
        rw [hkids, hpre]
        by_cases h3 : t.val = 3
        · rw [ite_eq_left h3, ite_eq_left h3] at hdiv
          rw [ite_eq_left h3, ite_eq_left h3]
          have e : widthR * ((if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) - gate m + gate (m+2)) / 2^m
              = widthR * (if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) / 2^m
                - widthR * gate m / 2^m + widthR * gate (m+2) / 2^m := by ring
          have e2 : widthR * (gate (m+1) + gate (m+2)) / 2^m =
              widthR * gate (m+1) / 2^m + widthR * gate (m+2) / 2^m := by ring
          have e3 : widthR * (gate m + gate (m+1)) / 2^m =
              widthR * gate m / 2^m + widthR * gate (m+1) / 2^m := by ring
          change widthR * ((if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) - gate m + gate (m+2)) / 2^m
            ≤ _ at hdiv
          rw [e] at hdiv
          rw [e2, e3]
          linarith
        · rw [ite_eq_right h3, ite_eq_right h3] at hdiv
          rw [ite_eq_right h3, ite_eq_right h3]
          change widthR * ((if t.val = 2 ∧ 72 ≤ m then (0:ℝ) else (F:ℝ)) - 0 + 0) / 2^m ≤ _ at hdiv
          rw [sub_zero, add_zero] at hdiv
          linarith
      have hsN := split_by_bit UN m (fun x hx => (hG.normal x hx).2.1) raw
      have hsB := split_by_bit UB m (fun x hx => (hG.partner x hx).2.1) raw
      have havg := average_charge (q := (Recurrence.scale : ℝ) * 2^m) (by positivity)
        (Paired.cell n (Paired.tagAfter m t false) (Recurrence.residueAfter r false)
          (Recurrence.columnAfter (Recurrence.ref (m+1) - Recurrence.ref m) c false)
          (Paired.gridAfter r false g))
        (Paired.cell n (Paired.tagAfter m t true) (Recurrence.residueAfter r true)
          (Recurrence.columnAfter (Recurrence.ref (m+1) - Recurrence.ref m) c true)
          (Paired.gridAfter r true g))
        (Paired.payment (Recurrence.weights Recurrence.weightTable)
          (Paired.partneredAt Paired.partneredTable) t m (Recurrence.ref m) r c)
      rw [hcs, hsN, hsB]
      linarith

end CollatzGapSum
