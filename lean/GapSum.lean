import Node_LongLap
import GapSumRecurrenceSound
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The total logarithmic gap of the additional positive shortcut Collatz cycles. -/
open Finset Real
open DivergenceVerification (step iterate iterate_add oddCount affine_shift residue_bound)

namespace CollatzGapSum

set_option exponentiation.threshold 600

open SkeletonA.CycleEscape (AboveInside)
open SkeletonA.CycleEscape.LongLap (VerifiedBelowTwoPow71 gap)

private def floorValue : ℕ := 2^71

/-- A primitive cycle indexed by its minimum and its first return time. -/
structure ExtraCycle where
  minimum : ℕ
  period : ℕ
  minimum_gt_one : 1 < minimum
  period_pos : 0 < period
  inside : AboveInside period minimum
  returns : iterate period minimum = minimum

namespace ExtraCycle

def states (C : ExtraCycle) : Finset ℕ :=
  (range C.period).image (fun i => iterate i C.minimum)

theorem mem_states (C : ExtraCycle) (n : ℕ) :
    n ∈ C.states ↔ ∃ i < C.period, iterate i C.minimum = n := by
  simp [states]

private theorem reduce_iterate (C : ExtraCycle) (t : ℕ) :
    iterate t C.minimum = iterate (t % C.period) C.minimum := by
  have repeat_period (q : ℕ) : iterate (q * C.period) C.minimum = C.minimum := by
    induction q with
    | zero => simp [iterate]
    | succ q ih => rw [Nat.succ_mul, iterate_add, ih, C.returns]
  conv_lhs => rw [← Nat.div_add_mod' t C.period, iterate_add, repeat_period]

theorem forward (C : ExtraCycle) {n : ℕ} (hn : n ∈ C.states) (j : ℕ) :
    iterate j n ∈ C.states := by
  obtain ⟨i, _, rfl⟩ := (C.mem_states n).mp hn
  rw [← iterate_add, C.reduce_iterate]
  exact (C.mem_states _).mpr ⟨_, Nat.mod_lt _ C.period_pos, rfl⟩

theorem lower (C : ExtraCycle) {n : ℕ} (hn : n ∈ C.states) : C.minimum ≤ n := by
  obtain ⟨i, hi, rfl⟩ := (C.mem_states n).mp hn
  cases i with
  | zero => exact le_rfl
  | succ i => exact (C.inside _ (Nat.succ_pos _) hi).le

theorem to_minimum (C : ExtraCycle) {n : ℕ} (hn : n ∈ C.states) :
    ∃ j, iterate j n = C.minimum := by
  obtain ⟨i, hi, rfl⟩ := (C.mem_states n).mp hn
  exact ⟨C.period - i, by rw [← iterate_add, Nat.add_sub_of_le hi.le, C.returns]⟩

theorem onto (C : ExtraCycle) {n : ℕ} (hn : n ∈ C.states) :
    ∃ z ∈ C.states, step z = n := by
  obtain ⟨i, hi, rfl⟩ := (C.mem_states n).mp hn
  cases i with
  | zero =>
    refine ⟨iterate (C.period - 1) C.minimum, (C.mem_states _).mpr ⟨_, by omega, rfl⟩, ?_⟩
    change iterate (C.period - 1 + 1) C.minimum = C.minimum
    rw [Nat.sub_add_cancel C.period_pos, C.returns]
  | succ i =>
    exact ⟨iterate i C.minimum, (C.mem_states _).mpr ⟨i, by omega, rfl⟩, rfl⟩

theorem distinct_times (C : ExtraCycle) :
    Set.InjOn (fun i => iterate i C.minimum) (range C.period : Set ℕ) := by
  intro i hi j hj eq
  have hi' := mem_range.mp (Finset.mem_coe.mp hi)
  have hj' := mem_range.mp (Finset.mem_coe.mp hj)
  have impossible {a b : ℕ} (hab : a < b) (hb : b < C.period)
      (he : iterate a C.minimum = iterate b C.minimum) : False := by
    have e := congrArg (iterate (C.period - b)) he
    rw [← iterate_add, ← iterate_add, Nat.add_sub_of_le hb.le, C.returns] at e
    have h := C.inside (a + (C.period - b)) (by omega) (by omega)
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact (impossible h hj' eq).elim
  · exact h
  · exact (impossible h hi' eq.symm).elim

theorem disjoint_states {C D : ExtraCycle} (hne : C ≠ D) : Disjoint C.states D.states := by
  refine Finset.disjoint_left.mpr fun n hn hm => hne ?_
  obtain ⟨i, hi⟩ := C.to_minimum hn
  obtain ⟨j, hj⟩ := D.to_minimum hm
  have hc := D.lower (D.forward hm i)
  have hd := C.lower (C.forward hn j)
  rw [hi] at hc
  rw [hj] at hd
  have he := le_antisymm hd hc
  have hp : C.period = D.period := by
    rcases lt_trichotomy C.period D.period with h | h | h
    · have h' := D.inside _ C.period_pos h
      rw [← he, C.returns] at h'
      omega
    · exact h
    · have h' := C.inside _ D.period_pos h
      rw [he, D.returns] at h'
      omega
  cases C
  cases D
  simp_all

private theorem odd_minimum (C : ExtraCycle) : C.minimum % 2 = 1 := by
  by_contra h
  have hev : C.minimum % 2 = 0 := by omega
  have s := C.lower (C.forward ((C.mem_states _).mpr ⟨0, C.period_pos, rfl⟩) 1)
  change C.minimum ≤ step C.minimum at s
  have := CombinedWindows.two_mul_step_even C.minimum hev
  have := C.minimum_gt_one
  omega

/-- The floor applies to every positive ancestor of a cycle member. -/
theorem ancestor_floor (C : ExtraCycle) (verified : VerifiedBelowTwoPow71)
    {n z : ℕ} (hn : n ∈ C.states) (hz : 0 < z) (t : ℕ) (hz' : iterate t z = n) :
    floorValue ≤ z := by
  by_contra! hs
  obtain ⟨j, hj⟩ := verified z hz hs
  have hbase : ∀ i, iterate i 1 = 1 ∨ iterate i 1 = 2 := by
    intro i
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rcases ih with h | h
      · right
        change step (iterate i 1) = 2
        rw [h]
        decide
      · left
        change step (iterate i 1) = 1
        rw [h]
        decide
  have hf : ∀ i, 1 < iterate i n :=
    fun i => C.minimum_gt_one.trans_le (C.lower (C.forward hn i))
  have meet := calc
    iterate j n = iterate (t + j) z := by rw [iterate_add, hz']
    _ = iterate t 1 := by rw [Nat.add_comm, iterate_add, hj]
  have ht := hf j
  rcases hbase t with h | h
  · omega
  · have ht' := hf (j + 1)
    rw [show iterate (j + 1) n = step (iterate j n) from rfl, meet, h] at ht'
    change 1 < 1 at ht'
    omega

private theorem unit_step {n : ℕ} (hu : n % 3 ≠ 0) : step n % 3 ≠ 0 := by
  by_cases he : n % 2 = 0
  · have := CombinedWindows.two_mul_step_even n he
    omega
  · have := CombinedWindows.two_mul_step_odd n he
    omega

private theorem unit_after_first (C : ExtraCycle) (i : ℕ) :
    step (iterate i C.minimum) % 3 ≠ 0 := by
  induction i with
  | zero =>
    have odd := C.odd_minimum
    change step C.minimum % 3 ≠ 0
    have := CombinedWindows.two_mul_step_odd C.minimum (by omega)
    omega
  | succ i ih => exact unit_step ih

theorem unit (C : ExtraCycle) {n : ℕ} (hn : n ∈ C.states) : n % 3 ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := C.onto hn
  obtain ⟨i, _, rfl⟩ := (C.mem_states z).mp hz
  exact C.unit_after_first i

end ExtraCycle

/-- The integer quotient identity (2), including prefixes spanning any number of laps. -/
theorem endpoint_quotient (m x : ℕ) : x / 2^m = iterate m x / 3^oddCount m x := by
  have h := affine_shift m (x / 2^m) (x % 2^m)
  rw [Nat.div_add_mod'] at h
  rw [h.1, h.2, Nat.mul_comm (x / 2^m), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt (residue_bound m _ (Nat.mod_lt _ (by positivity))), add_zero]

/-- Each iterate permutes a finite forward-closed set on which the step is onto. -/
private structure StepPermutes (A : Finset ℕ) : Prop where
  maps : Set.MapsTo step A A
  onto : Set.SurjOn step A A

private theorem StepPermutes.iterate_maps {A : Finset ℕ} (h : StepPermutes A) (t : ℕ) :
    Set.MapsTo (iterate t) A A := by
  induction t with
  | zero => exact fun _ hx => hx
  | succ t ih => exact fun _ hx => h.maps (ih hx)

private theorem StepPermutes.iterate_onto {A : Finset ℕ} (h : StepPermutes A) (t : ℕ) :
    Set.SurjOn (iterate t) A A := by
  induction t with
  | zero => exact fun x hx => ⟨x, hx, rfl⟩
  | succ t ih =>
    intro x hx
    obtain ⟨y, hy, hy'⟩ := h.onto hx
    obtain ⟨z, hz, hz'⟩ := ih hy
    exact ⟨z, hz, by rw [iterate, hz', hy']⟩

private theorem StepPermutes.iterate_inj {A : Finset ℕ} (h : StepPermutes A) (t : ℕ) :
    Set.InjOn (iterate t) A :=
  Finset.injOn_of_surjOn_of_card_le _ (h.iterate_maps t) (h.iterate_onto t) le_rfl

private theorem StepPermutes.sum_iterate {A : Finset ℕ} (h : StepPermutes A) (t : ℕ)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ n ∈ A, f (iterate t n)) = ∑ n ∈ A, f n := by
  rw [← sum_image (h.iterate_inj t)]
  congr 1
  ext n
  exact mem_image.trans ⟨fun ⟨x, hx, e⟩ => e ▸ h.iterate_maps t hx, fun hn => h.iterate_onto t hn⟩

private def shellLength (x : ℕ) : ℕ := Nat.log 2 (x / 27)
private def endpoint (x : ℕ) : ℕ := iterate (shellLength x) x

private theorem leading_digit {x : ℕ} (hx : 27 ≤ x) :
    27 ≤ x / 2^shellLength x ∧ x / 2^shellLength x < 54 := by
  have hdiv : 0 < x / 27 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa using hx)
  have lo := Nat.pow_log_le_self 2 hdiv.ne'
  have hi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (x / 27)
  change 2^shellLength x ≤ x / 27 at lo
  change x / 27 < 2^(shellLength x + 1) at hi
  rw [Nat.le_div_iff_mul_le (by decide)] at lo
  rw [Nat.div_lt_iff_lt_mul (by decide), pow_succ] at hi
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity)).2
    simpa [mul_comm] using lo
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    convert hi using 1
    ring

private theorem oddCount_add (m n x : ℕ) :
    oddCount (m + n) x = oddCount m x + oddCount n (iterate m x) := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [Nat.add_succ, oddCount, oddCount, ih, iterate_add, Nat.add_assoc]

private theorem oddCount_pos_of_odd {m x : ℕ} (hm : 0 < m) (hx : x % 2 = 1) :
    0 < oddCount m x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← Nat.one_add, oddCount_add]
  simp [oddCount, iterate, hx]

private theorem endpoint_injective {A : Finset ℕ} (hA : StepPermutes A)
    (floor : ∀ n ∈ A, 54 ≤ n) : Set.InjOn endpoint (A.filter (fun x => x % 2 = 1)) := by
  intro x hx y hy eq
  have hx' := mem_filter.mp (Finset.mem_coe.mp hx)
  have hy' := mem_filter.mp (Finset.mem_coe.mp hy)
  let m := shellLength x
  let n := shellLength y
  let s := oddCount m x
  let t := oddCount n y
  have bounds (a : ℕ) (ha : 54 ≤ a) :
      27 * 3^oddCount (shellLength a) a ≤ endpoint a ∧
      endpoint a < 54 * 3^oddCount (shellLength a) a := by
    have ⟨lo, hi⟩ := leading_digit (x := a) (by omega)
    rw [endpoint_quotient] at lo hi
    exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mp lo,
      (Nat.div_lt_iff_lt_mul (by positivity)).mp hi⟩
  have bx := bounds x (floor x hx'.1)
  have byy := bounds y (floor y hy'.1)
  have disjoint (a b : ℕ) (hab : a < b) : 54 * 3^a ≤ 27 * 3^b := by
    have h := Nat.pow_le_pow_right (by decide : 3 > 0) (show a + 1 ≤ b by omega)
    rw [pow_succ] at h
    omega
  have he : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · have chain := lt_of_lt_of_le bx.2 ((disjoint s t h).trans byy.1)
      omega
    · exact h
    · have chain := lt_of_lt_of_le byy.2 ((disjoint t s h).trans bx.1)
      omega
  change iterate m x = iterate n y at eq
  have align {a b u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (ho : v % 2 = 1)
      (hab : a < b) (h : iterate a u = iterate b v) (hc : oddCount a u = oddCount b v) :
      False := by
    have decomp : b = (b - a) + a := by omega
    have hp : iterate (b - a) v = u := by
      rw [decomp, iterate_add] at h
      exact hA.iterate_inj a (hA.iterate_maps _ hv) hu h.symm
    have hc' : oddCount b v = oddCount (b - a) v + oddCount a u := by
      conv_lhs => rw [decomp, oddCount_add, hp]
    have := oddCount_pos_of_odd (show 0 < b - a by omega) ho
    omega
  rcases lt_trichotomy m n with h | h | h
  · exact (align hx'.1 hy'.1 hy'.2 h eq he).elim
  · rw [← h] at eq
    exact hA.iterate_inj m hx'.1 hy'.1 eq
  · exact (align hy'.1 hx'.1 hx'.2 h eq.symm he.symm).elim

private noncomputable def recip (n : ℕ) : ℝ := 1 / n
private noncomputable def oddRecip (n : ℕ) : ℝ := if n % 2 = 1 then recip n else 0
private noncomputable def logCorrection (n : ℕ) : ℝ :=
  if n % 2 = 1 then Real.log (1 + 1 / (3 * (n : ℝ))) else 0

private theorem logCorrection_bounds {n : ℕ} (hn : 0 < n) :
    0 ≤ logCorrection n ∧ logCorrection n ≤ oddRecip n / 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold logCorrection oddRecip
  split
  · constructor
    · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    · have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (n : ℝ)) by positivity)
      unfold recip
      linarith [show 1 / (3 * (n : ℝ)) = (1 / n) / 3 by ring]
  · simp

private theorem log_step {n : ℕ} (hn : 0 < n) :
    log (step n) - log n =
      (if n % 2 = 0 then 0 else log 3) - log 2 + logCorrection n := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases he : n % 2 = 0
  · have eq : (2 : ℝ) * step n = n := by exact_mod_cast CombinedWindows.two_mul_step_even n he
    rw [show (step n : ℝ) = n / 2 by linarith, Real.log_div hr.ne' (by norm_num)]
    rw [show logCorrection n = 0 by simp [logCorrection, he]]
    simp only [he, ite_true]
    ring
  · have eq : (2 : ℝ) * step n = 3 * n + 1 := by
      exact_mod_cast CombinedWindows.two_mul_step_odd n he
    have hre : (step n : ℝ) = 3 * n * (1 + 1 / (3 * (n : ℝ))) / 2 := by
      field_simp
      linarith
    rw [hre, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hr.ne']
    simp [logCorrection, show n % 2 = 1 by omega]
    ring

private theorem log_iterate (m x : ℕ) (hpos : ∀ i, 0 < iterate i x) :
    log (iterate m x) - log x =
      (oddCount m x : ℝ) * log 3 - (m : ℝ) * log 2 +
        ∑ i ∈ range m, logCorrection (iterate i x) := by
  induction m with
  | zero => simp [iterate, oddCount]
  | succ m ih =>
    rw [sum_range_succ, oddCount, Nat.cast_add, Nat.cast_succ]
    have inc := log_step (hpos m)
    change log (iterate (m + 1) x) - log (iterate m x) = _ at inc
    by_cases he : iterate m x % 2 = 0 <;>
      simp only [he, ite_true, ite_false, Nat.cast_zero, Nat.cast_one] at inc ⊢ <;> linarith

private noncomputable def potentialWeight (n : ℕ) : ℝ :=
  if n % 9 = 2 ∨ n % 9 = 8 then 12 else 447/64

private noncomputable def potential (n : ℕ) : ℝ := potentialWeight n * recip n
private noncomputable def charge (x : ℕ) : ℝ := oddRecip x + potential x - potential (step x)

private noncomputable def prefixReward (t x : ℕ) : ℝ :=
  ∑ i ∈ range t, oddRecip (iterate i x)

private noncomputable def prefixCharge (t x : ℕ) : ℝ :=
  prefixReward t x + potential x - potential (iterate t x)

private theorem potential_bounds (x : ℕ) : 0 ≤ potential x ∧ potential x ≤ 12 := by
  have hr : 0 ≤ recip x ∧ recip x ≤ 1 := by
    cases x with
    | zero => norm_num [recip]
    | succ x =>
      unfold recip
      exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by simp)⟩
  unfold potential potentialWeight
  split <;> constructor <;> nlinarith [hr.1, hr.2]

private theorem charge_succ (t x : ℕ) :
    prefixCharge (t + 1) x = charge x + prefixCharge t (step x) := by
  have shift (i : ℕ) : iterate (i + 1) x = iterate i (step x) := by
    rw [Nat.add_comm, iterate_add]
    rfl
  simp only [prefixCharge, prefixReward, charge, sum_range_succ', shift, iterate.eq_1]
  ring

private theorem prefixCharge_zero (x : ℕ) : prefixCharge 0 x = 0 := by
  simp [prefixCharge, prefixReward, iterate]

private theorem prefixCharge_bdd (x : ℕ) : BddBelow (Set.range (fun t => prefixCharge t x)) := by
  refine ⟨-12, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hr : 0 ≤ prefixReward t x := sum_nonneg fun i _ => by
    unfold oddRecip recip
    split <;> positivity
  unfold prefixCharge
  linarith [(potential_bounds x).1, (potential_bounds (iterate t x)).2]

private noncomputable def future (x : ℕ) : ℝ := sInf (Set.range fun t => prefixCharge t x)

private theorem future_le (x t : ℕ) : future x ≤ prefixCharge t x :=
  csInf_le (prefixCharge_bdd x) ⟨t, rfl⟩

private theorem future_eq (x : ℕ) : future x = min 0 (charge x + future (step x)) := by
  apply le_antisymm
  · apply le_min
    · simpa only [prefixCharge_zero] using future_le x 0
    · apply sub_le_iff_le_add'.mp
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨t, rfl⟩
      have h := future_le x (t + 1)
      rw [charge_succ] at h
      linarith
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    cases t with
    | zero => simpa only [prefixCharge_zero] using min_le_left 0 (charge x + future (step x))
    | succ t =>
      change min 0 (charge x + future (step x)) ≤ prefixCharge (t + 1) x
      rw [charge_succ]
      exact (min_le_right _ _).trans (add_le_add_right (future_le (step x) t) _)

/-- The nonnegative increments of the minimum of future partial charges. -/
private noncomputable def credit (x : ℕ) : ℝ :=
  charge x + future (step x) - future x

private theorem credit_nonneg (x : ℕ) : 0 ≤ credit x := by
  unfold credit
  rw [future_eq x]
  exact sub_nonneg.mpr (min_le_right _ _)

private theorem credit_prefix {x : ℕ} (hx : 0 < credit x) (t : ℕ) :
    credit x ≤ prefixCharge (t + 1) x := by
  have h : 0 ≤ charge x + future (step x) := by
    by_contra! hn
    unfold credit at hx
    rw [future_eq x, min_eq_right hn.le, sub_self] at hx
    exact (lt_irrefl 0) hx
  rw [credit, future_eq x, min_eq_left h, sub_zero, charge_succ]
  exact add_le_add_right (future_le (step x) t) _

private theorem sum_credit {A : Finset ℕ} (hA : StepPermutes A) :
    (∑ x ∈ A, credit x) = ∑ x ∈ A, oddRecip x := by
  unfold credit charge
  simp only [sum_sub_distrib, sum_add_distrib]
  change _ + (∑ x ∈ A, future (iterate 1 x)) - _ = _
  rw [hA.sum_iterate]
  have h := hA.sum_iterate 1 potential
  change (∑ x ∈ A, potential (step x)) = _ at h
  rw [h]
  ring

private theorem odd_residue_step {x : ℕ} (ho : x % 2 = 1) (hu : x % 3 ≠ 0) :
    step x % 9 = 2 ∨ step x % 9 = 8 := by
  have eq := CombinedWindows.two_mul_step_odd x (by omega)
  omega

private noncomputable def maxCharge : ℝ := 321/64
private noncomputable def debit : ℝ := 1/64
private noncomputable def slack : ℝ := 525 / (3 * (floorValue : ℝ))

private theorem credit_active {x : ℕ} (hf : floorValue ≤ x) (hu : x % 3 ≠ 0)
    (hc : 0 < credit x) :
    x % 2 = 1 ∧ (x % 9 = 2 ∨ x % 9 = 8) ∧ (x : ℝ) * credit x < maxCharge := by
  have hx : (172 : ℝ) ≤ x := by
    exact_mod_cast (show 172 ≤ x from (by decide : 172 ≤ floorValue).trans hf)
  have hxp : (0 : ℝ) < x := by linarith
  have hq := credit_prefix hc 0
  rw [charge_succ, prefixCharge_zero, add_zero] at hq
  unfold charge at hq
  have hp : 0 < (x : ℝ) * credit x := mul_pos hxp hc
  have hb := mul_le_mul_of_nonneg_left hq hxp.le
  by_cases ho : x % 2 = 1
  · have hs := odd_residue_step ho hu
    have e : (2 : ℝ) * step x = 3 * x + 1 := by
      exact_mod_cast CombinedWindows.two_mul_step_odd x (by omega)
    have e' : (step x : ℝ) = (3 * x + 1) / 2 := by linarith
    have formula :
        (x : ℝ) * (oddRecip x + potential x - potential (step x)) =
          1 + potentialWeight x - 24 * x / (3 * x + 1) := by
      unfold oddRecip potential recip
      rw [ite_eq_left ho, show potentialWeight (step x) = 12 by simp [potentialWeight, hs], e']
      field_simp
      ring
    rw [formula] at hb
    by_cases ha : x % 9 = 2 ∨ x % 9 = 8
    · refine ⟨ho, ha, ?_⟩
      rw [show potentialWeight x = 12 by simp [potentialWeight, ha]] at hb
      apply hb.trans_lt
      unfold maxCharge
      have h := (lt_div_iff₀ (show (0 : ℝ) < 3 * x + 1 by positivity)).2
        (show (13 - 321/64 : ℝ) * (3 * x + 1) < 24 * x by linarith)
      linarith
    · rw [show potentialWeight x = 447/64 by simp [potentialWeight, ha]] at hb
      have h := (le_div_iff₀ (show (0 : ℝ) < 3 * x + 1 by positivity)).2
        (show (1 + 447/64 : ℝ) * (3 * x + 1) ≤ 24 * x by linarith)
      exfalso
      linarith
  · have he : x % 2 = 0 := by omega
    have e : (2 : ℝ) * step x = x := by exact_mod_cast CombinedWindows.two_mul_step_even x he
    have e' : (step x : ℝ) = x / 2 := by linarith
    have formula :
        (x : ℝ) * (oddRecip x + potential x - potential (step x)) =
          potentialWeight x - 2 * potentialWeight (step x) := by
      unfold oddRecip potential recip
      rw [ite_eq_right ho, e']
      field_simp
      ring
    rw [formula] at hb
    unfold potentialWeight at hb
    split at hb <;> split at hb <;> linarith

private noncomputable def ratio (t x : ℕ) : ℝ := (2 : ℝ)^t / 3^oddCount t x

private theorem ratio_eq (t x : ℕ) (hpos : ∀ i, 0 < iterate i x) :
    (x : ℝ) / iterate t x =
      ratio t x * exp (-(∑ i ∈ range t, logCorrection (iterate i x))) := by
  have hx : (0 : ℝ) < x := by exact_mod_cast hpos 0
  have hy : (0 : ℝ) < iterate t x := by exact_mod_cast hpos t
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos hx hy))
    (Set.mem_Ioi.mpr (by unfold ratio; positivity))
  rw [Real.log_div hx.ne' hy.ne', Real.log_mul (by unfold ratio; positivity) (exp_pos _).ne',
    Real.log_exp, ratio, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith [log_iterate t x hpos]

private theorem recip_le_floor {x : ℕ} (h : floorValue ≤ x) :
    recip x ≤ 1 / (floorValue : ℝ) := by
  unfold recip
  exact one_div_le_one_div_of_le (by norm_num [floorValue]) (by exact_mod_cast h)

private theorem logCorrection_le_floor {x : ℕ} (h : floorValue ≤ x) :
    logCorrection x ≤ 1 / (3 * (floorValue : ℝ)) := by
  have hp : 0 < x := (by decide : 0 < floorValue).trans_le h
  have h' := (logCorrection_bounds hp).2
  have hr := recip_le_floor h
  unfold oddRecip at h'
  split at h' <;> linarith [show 1 / (3 * (floorValue : ℝ)) = (1 / floorValue) / 3 by ring,
    show 0 ≤ 1 / (floorValue : ℝ) by positivity]

private theorem ratio_bounds (t x : ℕ) (ht : t ≤ 525) (hf : ∀ i, floorValue ≤ iterate i x) :
    (1 - slack) * ratio t x ≤ (x : ℝ) / iterate t x ∧
    (x : ℝ) / iterate t x ≤ ratio t x := by
  rw [ratio_eq t x (fun i => (by decide : 0 < floorValue).trans_le (hf i))]
  have hr : 0 ≤ ratio t x := by unfold ratio; positivity
  have hsum : 0 ≤ ∑ i ∈ range t, logCorrection (iterate i x) :=
    sum_nonneg fun i _ => (logCorrection_bounds ((by decide : 0 < floorValue).trans_le (hf i))).1
  have hupper : (∑ i ∈ range t, logCorrection (iterate i x)) ≤ slack := by
    calc
      _ ≤ ∑ _ ∈ range t, 1 / (3 * (floorValue : ℝ)) :=
        sum_le_sum fun i _ => logCorrection_le_floor (hf i)
      _ = t / (3 * (floorValue : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ slack := by
        unfold slack
        exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  constructor
  · rw [mul_comm (1 - slack)]
    apply mul_le_mul_of_nonneg_left _ hr
    linarith [Real.add_one_le_exp (-(∑ i ∈ range t, logCorrection (iterate i x)))]
  · exact mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum))

private noncomputable def prefixWeight (t x : ℕ) : ℝ :=
  ∑ i ∈ range t, if iterate i x % 2 = 1 then ratio i x else 0

private noncomputable def layerEdge (j : ℕ) : ℝ := maxCharge * j / 24

private def viable (x j : ℕ) : Prop :=
  ∀ t, 0 < t → t ≤ shellLength x →
    (1 - slack) * potentialWeight (iterate t x) ≤
      (12 - layerEdge j + prefixWeight t x) / ratio t x

private noncomputable def layerPayment (x j : ℕ) : ℝ := by
  classical
  exact if viable x j then
    max 0 (layerEdge (j + 1) - max (layerEdge j) (debit * (1 - slack) * ratio (shellLength x) x))
    else 0

private def AncestorsAboveFloor (x : ℕ) : Prop :=
  ∀ z, 0 < z → ∀ t, iterate t z = x → floorValue ≤ z

private def EligibleStart (x : ℕ) : Prop :=
  shellLength x ≤ 525 ∧ x % 2 = 1 ∧ (x % 9 = 2 ∨ x % 9 = 8) ∧
    AncestorsAboveFloor x ∧ AncestorsAboveFloor (endpoint x)

private noncomputable def finiteAllowance : ℝ := 9601633043 / 137438953472

/-- Section 3's unrounded layer bound for finite sets of actual integer starts.
`finiteCertificate_of_recurrenceBound` derives it from the rounded recurrence. -/
def FiniteCertificate : Prop :=
  ∀ A : Finset ℕ, (∀ x ∈ A, EligibleStart x) →
    (∑ x ∈ A, recip x * ∑ j ∈ range 24, layerPayment x j) ≤ finiteAllowance

private abbrev RecResidue := Recurrence.Residue
private abbrev RecColumn := Recurrence.Column
private abbrev RecGrid := Recurrence.GridIndex

private noncomputable def unrounded (j t x : ℕ) : ℝ :=
  (12 - layerEdge j + prefixWeight t x) / ratio t x

private theorem oddCount_step (t x : ℕ) (b : Bool) (hb : iterate t x % 2 = b.toNat) :
    oddCount (t+1) x = oddCount t x + b.toNat := by
  rw [oddCount, hb]
  cases b <;> rfl

private theorem unrounded_step (j t x : ℕ) (b : Bool) (hb : iterate t x % 2 = b.toNat) :
    unrounded j (t+1) x =
      if b then 3*(unrounded j t x + 1)/2 else unrounded j t x/2 := by
  have hp : 0 < ratio t x := by unfold ratio; positivity
  have e₁ : ratio (t+1) x = ratio t x * (if b then (2/3 : ℝ) else 2) := by
    unfold ratio
    rw [oddCount_step t x b hb, pow_succ (2:ℝ)]
    cases b
    · simp
      ring
    · simp only [Bool.toNat_true, ite_true, pow_succ (3:ℝ)]
      ring
  have e₂ : prefixWeight (t+1) x = prefixWeight t x + if b then ratio t x else 0 := by
    unfold prefixWeight
    rw [sum_range_succ, hb]
    cases b <;> rfl
  simp only [unrounded, e₁, e₂]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] <;> field_simp
  ring

private theorem potential_cast {r : RecResidue} {y : ℕ} (hy : y % 9 = Recurrence.residue r) :
    (Recurrence.potential r : ℝ) = potentialWeight y := by
  have hr := Nat.mod_eq_of_lt (Recurrence.residue_lt r)
  by_cases h : Recurrence.residue r = 2 ∨ Recurrence.residue r = 8
  · simp [Recurrence.potential, Recurrence.active, hr, potentialWeight, hy, h]
  · simp [Recurrence.potential, Recurrence.active, hr, potentialWeight, hy, h]

private theorem recurrence_slack_cast : (Recurrence.slack : ℝ) = slack := by
  norm_num [Recurrence.slack, slack, floorValue]

private theorem viable_threshold {x j m : ℕ} (hv : viable x j) (hm : 0 < m)
    (hb : m ≤ shellLength x) {r : RecResidue} (hr : iterate m x % 9 = Recurrence.residue r) :
    ((Recurrence.potential r * (1-Recurrence.slack) : ℚ) : ℝ) ≤ unrounded j m x := by
  have h := hv m hm hb
  rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, recurrence_slack_cast, potential_cast hr, mul_comm]
  exact h

private theorem first_grid_covers {x j : ℕ} (hv : viable x j) (hm : 1 ≤ shellLength x)
    (ho : x % 2 = 1) (ha : Recurrence.active x) :
    Recurrence.GridCovers (Recurrence.firstIndex j) (unrounded j 1 x) := by
  have h := unrounded_step j 0 x true ho
  have hu : unrounded j 0 x = 12 - layerEdge j := by simp [unrounded, ratio, oddCount, prefixWeight]
  rw [hu] at h
  have he : ((Recurrence.advance true (12 - Recurrence.layerEdge j) : ℚ) : ℝ) = unrounded j 1 x := by
    rw [h]
    simp only [Recurrence.advance, ite_true, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_ofNat]
    unfold Recurrence.layerEdge layerEdge maxCharge Recurrence.layerCount
    push_cast
    ring
  have ht := viable_threshold hv (by decide : 0 < 1) hm (Recurrence.first_residue ho ha)
  rw [← he] at ht
  rw [← he]
  exact Recurrence.index_covers _ _ (by exact_mod_cast ht)

private noncomputable def exactThickness (j x : ℕ) : ℝ :=
  (Recurrence.thickness j (Recurrence.debitAt (shellLength x) (oddCount (shellLength x) x)) : ℝ)

private theorem exactThickness_nonneg (j x : ℕ) : 0 ≤ exactThickness j x := by
  unfold exactThickness
  exact Rat.cast_nonneg.mpr (le_max_left ..)

private theorem payment_eq (x j : ℕ) :
    haveI := Classical.propDecidable
    layerPayment x j = if viable x j then exactThickness j x else 0 := by
  classical
  unfold layerPayment
  split
  · unfold exactThickness Recurrence.thickness Recurrence.debitAt
    push_cast
    rw [recurrence_slack_cast]
    simp [Recurrence.layerEdge, Recurrence.layerCount, layerEdge, maxCharge, Recurrence.debit, debit, ratio]
  · rfl

private def PrefixGroup (S : Finset ℕ) (j m : ℕ) (r : RecResidue) (c : RecColumn) (g : RecGrid) : Prop :=
  (∀ x ∈ S, EligibleStart x ∧ viable x j ∧ m ≤ shellLength x ∧
    iterate m x % 9 = Recurrence.residue r ∧ Recurrence.ColumnCovers m c (oddCount m x) ∧
    Recurrence.GridCovers g (unrounded j m x)) ∧
  (∀ x ∈ S, ∀ y ∈ S, DivergenceVerification.SameParityPrefix m x y)

private theorem group_next {A : Finset ℕ} {j m : ℕ} {r : RecResidue} {c : RecColumn} {g : RecGrid}
    (hA : PrefixGroup A j m r c g) (b : Bool) :
    PrefixGroup (A.filter fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat) j (m+1)
      (Recurrence.residueAfter r b) (Recurrence.columnAfter (Recurrence.ref (m+1) - Recurrence.ref m) c b)
      (Recurrence.gridAfter r b g) := by
  constructor
  · intro x hx
    obtain ⟨hxA, hm, hb⟩ := mem_filter.mp hx
    obtain ⟨hel, hv, _, hr, hc, hg⟩ := hA.1 x hxA
    have hs := Recurrence.step_residue hr b hb
    change iterate (m+1) x % 9 = _ at hs
    refine ⟨hel, hv, hm, hs, ?_, ?_⟩
    · rw [oddCount_step m x b hb]
      exact Recurrence.column_next hc b
    · exact Recurrence.grid_next b hg (unrounded_step j m x b hb)
        (viable_threshold hv (by omega) hm hs)
  · intro x hx y hy t ht
    obtain ⟨hxA, _, hxb⟩ := mem_filter.mp hx
    obtain ⟨hyA, _, hyb⟩ := mem_filter.mp hy
    by_cases h : t < m
    · exact hA.2 x hxA y hyA t h
    · rw [show t = m by omega, hxb, hyb]

private theorem eligible_floor {x : ℕ} (h : EligibleStart x) : floorValue ≤ x :=
  h.2.2.2.1 x (by have := h.2.1; omega) 0 rfl

private theorem eligible_length_pos {x : ℕ} (h : EligibleStart x) : 1 ≤ shellLength x := by
  have hb := (leading_digit ((by decide : 27 ≤ floorValue).trans (eligible_floor h))).2
  by_contra! h'
  rw [show shellLength x = 0 by omega, pow_zero, Nat.div_one] at hb
  have := eligible_floor h
  have : 54 ≤ floorValue := by decide
  omega

private theorem eligible_active {x : ℕ} (h : EligibleStart x) : Recurrence.active x := by
  simpa [Recurrence.active] using h.2.2.1

private theorem first_group (A : Finset ℕ) (j : ℕ) (hA : ∀ x ∈ A, EligibleStart x) :
    haveI := Classical.propDecidable
    PrefixGroup (A.filter (fun x => viable x j)) j 1 Recurrence.topResidue Recurrence.firstColumn
      (Recurrence.firstIndex j) := by
  classical
  constructor
  · intro x hx
    obtain ⟨hxA, hv⟩ := mem_filter.mp hx
    have h := hA x hxA
    have hlen := eligible_length_pos h
    have ha := eligible_active h
    refine ⟨h, hv, hlen, Recurrence.first_residue h.2.1 ha, ?_, first_grid_covers hv hlen h.2.1 ha⟩
    rw [oddCount_step 0 x true h.2.1]
    exact Recurrence.first_column_covers
  · intro x hx y hy t ht
    rw [show t = 0 by omega]
    exact (hA x (mem_filter.mp hx).1).2.1.trans (hA y (mem_filter.mp hy).1).2.1.symm

private noncomputable def rawPayment (j x : ℕ) : ℝ := recip x * exactThickness j x

private theorem grouped_payment {A : Finset ℕ} {j m : ℕ} {r : RecResidue} {c : RecColumn} {g : RecGrid}
    (hA : PrefixGroup A j m r c g) :
    (∑ x ∈ A.filter (fun x => shellLength x = m), rawPayment j x) ≤
      (Recurrence.payment (Recurrence.weights Recurrence.weightTable) j m (Recurrence.ref m) r c : ℝ) /
        ((Recurrence.scale : ℝ) * 2^m) := by
  let S := A.filter (fun x => shellLength x = m)
  change (∑ x ∈ S, rawPayment j x) ≤ _
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]
    positivity
  obtain ⟨z, hz⟩ := hS
  let a := z % 2^m
  let digit (x : ℕ) := x / 2^m
  let represented := Recurrence.represented (Recurrence.ref m) c
  let b := if c.val = 57 then 27 else Recurrence.leastDigit represented r
  let d := if c.val = 57 then 0 else Recurrence.debitAt m represented
  let T := Recurrence.thickness j d
  let W := Recurrence.weights Recurrence.weightTable (Recurrence.phase m) b
  have hT : 0 ≤ T := le_max_left ..
  have main (x : ℕ) (hx : x ∈ S) :
      27 ≤ digit x ∧ digit x < 54 ∧ b ≤ digit x ∧ Recurrence.active x ∧
      x = digit x * 2^m + a ∧
      (Recurrence.floor : ℚ)*(3/2) < ((digit x:ℚ)+1)*2^m ∧
      (Recurrence.floor : ℚ)*Recurrence.gain6 x < ((digit x:ℚ)+1)*2^m ∧
      exactThickness j x ≤ (T:ℝ) := by
    obtain ⟨hxA, hmx⟩ := mem_filter.mp hx
    obtain ⟨hel, _, _, hr, hc, _⟩ := hA.1 x hxA
    have ha := eligible_active hel
    have hpos : 0 < x := by have := hel.2.1; omega
    have hbm : 27 ≤ digit x ∧ digit x < 54 := by
      simpa only [hmx] using leading_digit ((by decide : 27 ≤ floorValue).trans (eligible_floor hel))
    have hmod : x % 2^m = a := DivergenceVerification.sameParityPrefix_mod _ _ _
      (hA.2 x hxA z (mem_filter.mp hz).1)
    have hxEq : x = digit x * 2^m + a := by
      dsimp only [digit]
      rw [← hmod, Nat.div_add_mod']
    have hxUpper : (x:ℚ) < ((digit x:ℚ)+1) * 2^m := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity)).mp (show x / 2^m < digit x+1 from Nat.lt_succ_self _)
    have hfloor : (Recurrence.floor:ℚ)*(3/2) < ((digit x:ℚ)+1)*2^m :=
      (Recurrence.active_floor ha hel.2.2.2.1).trans hxUpper
    have gain := (Recurrence.start_gain hpos hel.2.2.2.1).trans_lt hxUpper
    refine ⟨hbm.1, hbm.2, ?_, ha, hxEq, hfloor, gain, ?_⟩
    · by_cases htop : c.val = 57
      · simpa only [b, htop, ite_true] using hbm.1
      · have hp : oddCount m x ≤ represented := Recurrence.represented_ge hc htop
        have hy : 0 < iterate m x := IndependentMerger.iterate_pos hpos _
        have heA : Recurrence.AncestorsAtFloor (iterate m x) := by
          change AncestorsAboveFloor (iterate m x)
          simpa only [endpoint, hmx] using hel.2.2.2.2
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
    · unfold exactThickness
      rw [hmx]
      apply Rat.cast_le.mpr
      apply Recurrence.thickness_antitone
      by_cases ht : c.val = 57
      · simpa only [d, ht, ite_true] using Recurrence.debitAt_nonneg m (oddCount m x)
      · simpa only [d, ht, ite_false] using
          Recurrence.debitAt_antitone m (Recurrence.represented_ge hc ht)
  have hinj : Set.InjOn digit S := by
    intro x hx y hy eq
    rw [(main x hx).2.2.2.2.1, (main y hy).2.2.2.2.1, eq]
  have hb : 27 ≤ b := by
    unfold b
    split
    · exact le_rfl
    · exact le_max_left ..
  have hweight : (∑ x ∈ S, 1/(digit x:ℝ)) ≤ (W:ℝ) := by
    have h : (∑ b' ∈ S.image digit, 1/(b':ℚ)) ≤ W := by
      apply Recurrence.shell_capacity _ _ _ _ hb
      intro b' h'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
      obtain ⟨h₁,h₂,h₃,ha,hx',h₄,h₅,_⟩ := main x hx
      rw [← hx']
      exact ⟨h₁,h₂,h₃,ha,h₄,h₅⟩
    rw [sum_image hinj] at h
    have h' := Rat.cast_le (K := ℝ) |>.mpr h
    push_cast at h'
    exact h'
  have hRound := Recurrence.le_roundUp (T*W*Recurrence.scale)
  have hh : (T:ℝ)*(W:ℝ)*(Recurrence.scale:ℝ) ≤
      (Recurrence.payment (Recurrence.weights Recurrence.weightTable) j m (Recurrence.ref m) r c : ℝ) := by
    exact_mod_cast hRound
  have hscale : (0:ℝ) < Recurrence.scale := by norm_num
  have p_pow : (0:ℝ) < 2^m := by positivity
  have hcastT : (0:ℝ) ≤ T := by exact_mod_cast hT
  calc
    _ ≤ ∑ x ∈ S, ((1 / (digit x:ℝ))/2^m) * (T:ℝ) := by
      apply sum_le_sum
      intro x hx
      have he := main x hx
      unfold rawPayment
      apply mul_le_mul _ he.2.2.2.2.2.2.2 (exactThickness_nonneg _ _) (by positivity)
      unfold recip
      rw [div_div]
      have hle : (digit x:ℝ)*2^m ≤ x := by
        exact_mod_cast (show digit x * 2^m ≤ x by omega)
      exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast (show 0 < digit x by omega)) p_pow) hle
    _ = ((∑ x ∈ S, 1/(digit x:ℝ)) * (T:ℝ)) / 2^m := by rw [← sum_mul, ← sum_div]; ring
    _ ≤ ((W:ℝ)*(T:ℝ))/2^m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hweight hcastT) p_pow.le
    _ ≤ _ := by
      apply (le_div_iff₀ (mul_pos hscale p_pow)).mpr
      calc
        _ = (T:ℝ)*(W:ℝ)*(Recurrence.scale:ℝ) := by field_simp
        _ ≤ _ := hh

private theorem average_charge {q : ℝ} (hq : 0 < q) (e o p : ℕ) :
    (e:ℝ)/(q*2) + (o:ℝ)/(q*2) + (p:ℝ)/q ≤
      ((((e+o+1)/2 + p : ℕ)) : ℝ)/q := by
  push_cast
  apply (le_div_iff₀ hq).mpr
  have he : ((e:ℝ)/(q*2) + (o:ℝ)/(q*2) + (p:ℝ)/q) * q = ((e:ℝ)+o)/2 + p := by
    field_simp
  rw [he]
  linarith [Recurrence.le_rounded_average e o]

private theorem prefix_bound (j : ℕ) (n : ℕ) :
    ∀ (m : ℕ) (A : Finset ℕ) (r : RecResidue) (c : RecColumn) (g : RecGrid),
      m+n = Recurrence.horizon+1 → PrefixGroup A j m r c g →
      (∑ x ∈ A, rawPayment j x) ≤ (Recurrence.cell j n r c g : ℝ) / ((Recurrence.scale : ℝ)*2^m) := by
  induction n with
  | zero =>
    intro m A r c g hmn hA
    have hEmpty : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := hA.1 x hx
      have h₁ := h.1.1
      have h₂ := h.2.2.1
      have hEq : Recurrence.horizon = 525 := rfl
      omega
    rw [hEmpty, sum_empty]
    positivity
  | succ n ih =>
    intro m A r c g hmn hA
    by_cases hne : A.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      positivity
    let B := A.filter (fun x => shellLength x = m)
    let child (b : Bool) := A.filter (fun x => m < shellLength x ∧ iterate m x % 2 = b.toNat)
    have heq : A = (child false ∪ child true) ∪ B := by
      ext x
      simp only [child, B, mem_union, mem_filter, Bool.toNat_false, Bool.toNat_true]
      constructor
      · intro hx
        have hm := (hA.1 x hx).2.2.1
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
    have hh (b : Bool) := ih (m+1) (child b) _ _ _ (by omega) (group_next hA b)
    have hB := grouped_payment hA
    have hlen : Recurrence.horizon - n = m := by omega
    have hgn : g.val ≠ 0 := by
      obtain ⟨x,hx⟩ := hne
      exact (hA.1 x hx).2.2.2.2.2.1
    rw [heq, sum_union hdis₂, sum_union hdis₁]
    apply (add_le_add (add_le_add (hh false) (hh true)) hB).trans
    rw [Recurrence.cell_succ, hlen, ite_eq_right hgn, pow_succ (2:ℝ) m, ← mul_assoc]
    simpa only [pow_succ, ← mul_assoc] using average_charge
      (q := (Recurrence.scale : ℝ) * 2^m) (by positivity) _ _ _

open Recurrence (recurrenceBound)

/-- The finite layer sum follows from one closed rational comparison. -/
theorem finiteCertificate_of_recurrenceBound
    (h : recurrenceBound ≤ (9601633043 / 137438953472 : ℚ)) : FiniteCertificate := by
  classical
  intro A hA
  have hLayer (j : ℕ) :
      (∑ x ∈ A, recip x * layerPayment x j) ≤
        (Recurrence.layerNumerator (Recurrence.tableBits false) (Recurrence.tableBits true)
          Recurrence.weightTable j : ℝ) / (2 * (Recurrence.scale : ℝ)) := by
    have hp := prefix_bound j Recurrence.horizon 1 _ _ _ _ (by decide) (first_group A j hA)
    rw [sum_filter] at hp
    have eq :
        (∑ x ∈ A, recip x * layerPayment x j) =
          ∑ x ∈ A, if viable x j then rawPayment j x else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hv : viable x j <;> simp [payment_eq, hv, rawPayment]
    rw [eq]
    simpa only [Recurrence.layerNumerator, Recurrence.cell, pow_one, mul_comm _ (2:ℝ)] using hp
  have hsum := sum_le_sum (s := range 24) fun j _ => hLayer j
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [← sum_div] at hsum
  apply hsum.trans
  have hb :
      (Recurrence.recurrenceNumerator : ℝ) ≤
        (9601633043 / 137438953472 : ℝ) * (2 * (Recurrence.scale : ℝ)) := by
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    unfold recurrenceBound at hr
    push_cast at hr
    push_cast
    exact (div_le_iff₀ (by positivity)).mp hr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * (Recurrence.scale : ℝ))).mpr
  unfold finiteAllowance
  convert hb using 1
  unfold Recurrence.recurrenceNumerator
  rw [← List.sum_toFinset _ (List.nodup_range (n := 24))]
  simp only [List.toFinset_range, Nat.cast_sum]

private theorem viable_of_credit {x j : ℕ}
    (hc : 0 < credit x) (hq : layerEdge j < (x : ℝ) * credit x)
    (ha : x % 9 = 2 ∨ x % 9 = 8)
    (hf : ∀ i, floorValue ≤ iterate i x) (hlen : shellLength x ≤ 525) :
    viable x j := by
  intro t ht htm
  have hx : (0 : ℝ) < x := by exact_mod_cast (by decide : 0 < floorValue).trans_le (hf 0)
  have hcredit : credit x ≤ prefixCharge t x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    exact credit_prefix hc k
  have hw : (0 : ℝ) ≤ potentialWeight (iterate t x) := by
    unfold potentialWeight
    split <;> norm_num
  have hr : 0 < ratio t x := by unfold ratio; positivity
  have hbound : (x : ℝ) * prefixReward t x ≤ prefixWeight t x := by
    rw [prefixReward, mul_sum, prefixWeight]
    apply sum_le_sum
    intro i hi
    by_cases ho : iterate i x % 2 = 1
    · simp only [oddRecip, ho, ite_true, recip, mul_one_div]
      exact (ratio_bounds i x ((mem_range.mp hi).le.trans (htm.trans hlen)) hf).2
    · simp [oddRecip, ho]
  have hend : (1 - slack) * potentialWeight (iterate t x) * ratio t x ≤
      (x : ℝ) * potential (iterate t x) := by
    have h := mul_le_mul_of_nonneg_right (ratio_bounds t x (htm.trans hlen) hf).1 hw
    unfold potential recip
    convert h using 1 <;> ring
  have hstart : (x : ℝ) * potential x = 12 := by
    simp only [potential, potentialWeight, ha, ite_true, recip]
    field_simp
  have hp := mul_le_mul_of_nonneg_left hcredit hx.le
  unfold prefixCharge at hp
  rw [mul_sub, mul_add, hstart] at hp
  exact (le_div_iff₀ hr).2 (by linarith)

private noncomputable def residual (x : ℕ) : ℝ := max 0 (credit x - debit * recip (endpoint x))

private theorem layer_sum_bound {q d : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ maxCharge) (hd : 0 ≤ d)
    (payment : ℕ → ℝ) (hn : ∀ j < 24, 0 ≤ payment j)
    (h : ∀ j < 24, layerEdge j < q →
      max 0 (layerEdge (j+1) - max (layerEdge j) d) ≤ payment j) :
    max 0 (q - d) ≤ ∑ j ∈ range 24, payment j := by
  let f : ℕ → ℝ := fun j => max 0 (min q (layerEdge j) - d)
  have hh : ∀ j < 24, f (j+1) - f j ≤ payment j := by
    intro j hj
    have he : layerEdge j ≤ layerEdge (j+1) := by
      unfold layerEdge maxCharge
      push_cast
      linarith
    by_cases hqj : layerEdge j < q
    · apply le_trans _ (h j hj hqj)
      dsimp [f]
      rw [min_eq_right hqj.le]
      have he' := min_le_right q (layerEdge (j+1))
      rcases le_total (layerEdge j) d with h' | h'
      · rw [max_eq_right h', max_eq_left (sub_nonpos.mpr h'), sub_zero]
        exact max_le_max le_rfl (sub_le_sub_right he' _)
      · rw [max_eq_left h', max_eq_right (sub_nonneg.mpr h'), sub_le_iff_le_add]
        apply max_le
        · exact add_nonneg (le_max_left ..) (sub_nonneg.mpr h')
        · linarith [le_max_right 0 (layerEdge (j+1) - layerEdge j)]
    · have hqj' : q ≤ layerEdge j := le_of_not_gt hqj
      dsimp [f]
      rw [min_eq_left hqj', min_eq_left (hqj'.trans he), sub_self]
      exact hn j hj
  have ht := sum_le_sum (s := range 24) (fun i hi => hh i (mem_range.mp hi))
  rw [sum_range_sub f] at ht
  simpa [f, layerEdge, min_eq_left hq, min_eq_right hq0, max_eq_left (neg_nonpos.mpr hd)] using ht

private theorem residual_le_layers {x : ℕ} (hc : 0 < credit x)
    (ha : x % 9 = 2 ∨ x % 9 = 8) (hq : (x : ℝ) * credit x ≤ maxCharge)
    (hf : ∀ i, floorValue ≤ iterate i x) (hlen : shellLength x ≤ 525) :
    residual x ≤ recip x * ∑ j ∈ range 24, layerPayment x j := by
  classical
  have hx : (0 : ℝ) < x := by exact_mod_cast (by decide : 0 < floorValue).trans_le (hf 0)
  have hd : 0 ≤ debit * (1 - slack) * ratio (shellLength x) x := by
    unfold debit ratio
    have : 0 ≤ 1 - slack := by norm_num [slack, floorValue]
    positivity
  have hn (j : ℕ) (_ : j < 24) : 0 ≤ layerPayment x j := by
    unfold layerPayment
    split
    · exact le_max_left ..
    · exact le_rfl
  have h (j : ℕ) (_ : j < 24) (h' : layerEdge j < (x : ℝ) * credit x) :
      max 0 (layerEdge (j+1) - max (layerEdge j) (debit * (1 - slack) * ratio (shellLength x) x))
        ≤ layerPayment x j := by
    unfold layerPayment
    rw [ite_eq_left (viable_of_credit hc h' ha hf hlen)]
  have bound := layer_sum_bound (mul_nonneg hx.le hc.le) hq hd _ hn h
  rw [recip, one_div_mul_eq_div]
  apply (le_div_iff₀ hx).mpr
  apply le_trans _ bound
  rw [residual, max_mul_of_nonneg _ _ hx.le, zero_mul]
  apply max_le_max le_rfl
  have hd' := mul_le_mul_of_nonneg_left (ratio_bounds (shellLength x) x hlen hf).1
    (show 0 ≤ debit by norm_num [debit])
  unfold endpoint recip
  rw [sub_mul]
  linarith [show debit * ((x : ℝ) / iterate (shellLength x) x) =
    debit * (1 / (iterate (shellLength x) x : ℝ)) * x by ring]

/-! The explicit occupation tail, using the common floor to bound the accumulated
correction in the parity-word exponential moment. -/

private theorem occupation_log_margin :
    (63/100 : ℝ) * log 3 + 1 / (3 * (floorValue : ℝ)) ≤ log 2 := by
  have hpow : (3 : ℝ)^63 * (1001/1000) ≤ 2^100 := by norm_num
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  have ha := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1/1000 by norm_num)
  norm_num [show (1 : ℝ) + 1/1000 = 1001/1000 by norm_num] at ha
  have hb : 100 / (3 * (floorValue : ℝ)) ≤ 2/2001 := by norm_num [floorValue]
  norm_num at hl
  have hc : 1 / (3 * (floorValue : ℝ)) ≤ log (1001/1000) / 100 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
    simpa only [mul_comm _ (100 : ℝ), ← mul_div_assoc, mul_one] using hb.trans ha
  linarith only [hl, hc]

private theorem sum_smallest_logs {A : Finset ℕ} (hf : ∀ x ∈ A, 0 < x)
    (B : ℕ) (hB : 0 < B) (U : Finset ℕ) (hU : U ⊆ A)
    (hc : U.card = (A.filter (fun x => x < B)).card) :
    (∑ x ∈ A.filter (fun x => x < B), log x) ≤ ∑ x ∈ U, log x := by
  let S := A.filter (fun x => x < B)
  have he := Finset.card_sdiff_comm hc
  have h₁ : (∑ x ∈ S \ U, log x) ≤ ((S \ U).card : ℝ) * log B := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have hm := mem_filter.mp (mem_sdiff.mp hx).1
    exact log_le_log (by exact_mod_cast hf x hm.1) (by exact_mod_cast hm.2.le)
  have h₂ : ((U \ S).card : ℝ) * log B ≤ ∑ x ∈ U \ S, log x := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have hm := mem_sdiff.mp hx
    have hx' : B ≤ x := le_of_not_gt (fun hn => hm.2 (mem_filter.mpr ⟨hU hm.1, hn⟩))
    exact log_le_log (by exact_mod_cast hB) (by exact_mod_cast hx')
  have lhs := sum_inter_add_sum_sdiff S U (fun x => log (x : ℝ))
  have rhs := sum_inter_add_sum_sdiff U S (fun x => log (x : ℝ))
  rw [inter_comm U S] at rhs
  change (∑ x ∈ S, log x) ≤ _
  rw [he] at h₂
  linarith

private theorem odds_mean_lower {A : Finset ℕ} (hA : StepPermutes A)
    (hf : ∀ x ∈ A, floorValue ≤ x) (L : ℕ) :
    let S := A.filter (fun x => x < 2^L)
    (63/100 : ℝ) * L * S.card ≤ ∑ x ∈ S, (oddCount L x : ℝ) := by
  dsimp only
  let S := A.filter (fun x => x < 2^L)
  have sub : S ⊆ A := filter_subset ..
  have inj : Set.InjOn (iterate L) S := fun _ hx _ hy e =>
    hA.iterate_inj L (sub hx) (sub hy) e
  have hp (x : ℕ) (hx : x ∈ A) : 0 < x := (by decide : 0 < floorValue).trans_le (hf x hx)
  have hlog := sum_smallest_logs hp (2^L) (by positivity) (S.image (iterate L))
    (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact hA.iterate_maps L (sub hz))
    (card_image_of_injOn inj)
  change (∑ x ∈ S, log x) ≤ _ at hlog
  rw [sum_image inj] at hlog
  have stepbound (x : ℕ) (hx : x ∈ S) :
      log (iterate L x) - log x ≤
        (oddCount L x : ℝ) * log 3 - (63/100 : ℝ) * L * log 3 := by
    have hall (i : ℕ) := hf _ (hA.iterate_maps i (sub hx))
    rw [log_iterate L x (fun i => hp _ (hA.iterate_maps i (sub hx)))]
    have hc : (∑ i ∈ range L, logCorrection (iterate i x)) ≤
        L * (1 / (3 * (floorValue : ℝ))) := by
      simpa using sum_le_sum (s := range L) (fun i _ => logCorrection_le_floor (hall i))
    have hmul := mul_le_mul_of_nonneg_right occupation_log_margin (show (0 : ℝ) ≤ L by positivity)
    linarith
  have hsum := sum_le_sum stepbound
  simp only [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hsum
  have hl : 0 < log 3 := Real.log_pos (by norm_num)
  change (63/100 : ℝ) * L * S.card ≤ _
  apply (mul_le_mul_iff_of_pos_right hl).mp
  linarith

private theorem parity_weight_total (L : ℕ) (w : ℝ) :
    (∑ r ∈ range (2^L), w^oddCount L r) = (1+w)^L := by
  induction L with
  | zero => simp [oddCount]
  | succ L ih =>
    rw [pow_succ (2 : ℕ), Nat.mul_two, sum_range_add, ← sum_add_distrib, pow_succ (1+w)]
    rw [← ih, sum_mul]
    apply sum_congr rfl
    intro r _
    have ha := affine_shift L 1 r
    simp only [one_mul] at ha
    have hpar : iterate L (2^L+r) % 2 = (1 + iterate L r) % 2 := by
      rw [ha.1]
      simpa only [one_mul] using DivergenceVerification.add_odd_multiple_parity 1
        (oddCount L r) (iterate L r)
    rw [oddCount, oddCount, ha.2, hpar]
    by_cases h : iterate L r % 2 = 0
    · have h' : (1 + iterate L r) % 2 ≠ 0 := by omega
      simp [h, h', pow_succ]
      ring
    · have h' : (1 + iterate L r) % 2 = 0 := by omega
      simp [h, h', pow_succ]
      ring

private theorem occupation_log_base :
    log (27/10) ≤ log (31/16) + (63/100 : ℝ) * log (17/10) := by
  have hpow : (27/10 : ℝ)^100 ≤ (31/16)^100 * (17/10)^63 := by norm_num
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
  linarith

private theorem occupation_count {A : Finset ℕ} (hA : StepPermutes A)
    (hf : ∀ x ∈ A, floorValue ≤ x) (L : ℕ) :
    ((A.filter (fun x => x < 2^L)).card : ℝ) ≤ (31/16 : ℝ)^L := by
  let S := A.filter (fun x => x < 2^L)
  change (S.card : ℝ) ≤ _
  by_cases hn : S.Nonempty
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hn
    let w : ℝ := 17/10
    have hw : 0 < log w := Real.log_pos (by norm_num [w])
    have hav : ∑ x ∈ S, (1 / (S.card : ℝ)) = 1 := by
      simp [hc.ne']
    have jensen := convexOn_exp.map_sum_le (t := S) (w := fun _ => 1 / (S.card : ℝ))
      (p := fun x => (oddCount L x : ℝ) * log w)
      (fun _ _ => by positivity) hav (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, Real.exp_nat_mul, Real.exp_log (show 0 < w by norm_num [w])] at jensen
    have hj : (S.card : ℝ) * exp ((63/100 : ℝ) * L * log w) ≤ ∑ x ∈ S, w^oddCount L x := by
      have hmean : (63/100 : ℝ) * L * log w ≤
          ∑ x ∈ S, (1 / (S.card : ℝ)) * ((oddCount L x : ℝ) * log w) := by
        have h := (le_div_iff₀ hc).mpr (odds_mean_lower hA hf L)
        have hm := mul_le_mul_of_nonneg_right h hw.le
        rw [← mul_sum, ← sum_mul]
        convert hm using 1
        ring
      have hm := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hmean).trans jensen) hc.le
      calc
        _ ≤ (S.card : ℝ) * ∑ x ∈ S, (1 / (S.card : ℝ)) * w^oddCount L x := hm
        _ = _ := by rw [← mul_sum]; field_simp
    have hu : (∑ x ∈ S, w^oddCount L x) ≤ (1+w)^L := by
      rw [← parity_weight_total L w]
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact mem_range.mpr (mem_filter.mp hx).2
      · intro i _ _
        positivity
    have hb : (1+w)^L ≤ (31/16 : ℝ)^L * exp ((63/100 : ℝ) * L * log w) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      have h := mul_le_mul_of_nonneg_right occupation_log_base (show (0 : ℝ) ≤ L by positivity)
      rw [show 1 + w = (27/10 : ℝ) by norm_num [w]]
      change (L : ℝ) * log (27/10) ≤ (L : ℝ) * log (31/16) + (63/100 : ℝ) * L * log (17/10)
      linarith
    exact (mul_le_mul_iff_of_pos_right (exp_pos _)).mp (hj.trans (hu.trans hb))
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity


private theorem shell_recip {A : Finset ℕ} (hA : StepPermutes A)
    (hf : ∀ x ∈ A, floorValue ≤ x) (L : ℕ) :
    (∑ x ∈ A.filter (fun x => 2^L ≤ x ∧ x < 2^(L + 1)), recip x) ≤ 2 * (31/32 : ℝ)^(L + 1) := by
  let S := A.filter (fun x => 2^L ≤ x ∧ x < 2^(L + 1))
  have hc : (S.card : ℝ) ≤ (31/16 : ℝ)^(L + 1) := by
    apply le_trans _ (occupation_count hA hf (L + 1))
    exact_mod_cast card_le_card (show S ⊆ A.filter (fun x => x < 2^(L + 1)) from
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩)
  have hs : (∑ x ∈ S, recip x) ≤ ∑ _ ∈ S, (1 : ℝ) / 2^L := by
    apply sum_le_sum
    intro x hx
    unfold recip
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_filter.mp hx).2.1)
  simp only [sum_const, nsmul_eq_mul] at hs
  apply hs.trans
  calc
    (S.card : ℝ) * (1 / 2^L) ≤ (31/16 : ℝ)^(L + 1) * (1 / 2^L) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [show (31/16 : ℝ) = (31/32) * 2 by norm_num, mul_pow, pow_succ (2 : ℝ) L]; field_simp

private theorem tail_recip {A : Finset ℕ} (hA : StepPermutes A)
    (hf : ∀ x ∈ A, floorValue ≤ x) :
    (∑ x ∈ A.filter (fun x => 2^525 ≤ x), recip x) ≤ 1024 / 2^25 := by
  let S (n : ℕ) := A.filter (fun x => (2:ℕ)^525 ≤ x ∧ x < 2^(525+n))
  let q : ℝ := 31/32
  have hsum (n : ℕ) : (∑ x ∈ S n, recip x) ≤ ∑ j ∈ range n, (2*q^526)*q^j := by
    induction n with
    | zero =>
      have he : S 0 = ∅ := by
        ext x
        simp [S]
      simp [he]
    | succ n ih =>
      let U := A.filter (fun x => (2:ℕ)^(525+n) ≤ x ∧ x < 2^(525+n+1))
      have hlow : (2:ℕ)^525 ≤ 2^(525+n) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hhi : (2:ℕ)^(525+n) ≤ 2^(525+n+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hU : S (n+1) = S n ∪ U := by
        ext x
        simp only [S, U, mem_union, mem_filter]
        rw [show 525 + (n+1) = 525+n+1 by omega]
        constructor
        · rintro ⟨hx, hl, hu⟩
          by_cases h : x < 2^(525+n)
          · exact Or.inl ⟨hx, hl, h⟩
          · exact Or.inr ⟨hx, le_of_not_gt h, hu⟩
        · rintro (⟨hx, hl, hu⟩ | ⟨hx, hl, hu⟩)
          · exact ⟨hx, hl, hu.trans_le hhi⟩
          · exact ⟨hx, hlow.trans hl, hu⟩
      have hdis : Disjoint (S n) U := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (not_le_of_gt (mem_filter.mp h₁).2.2) (mem_filter.mp h₂).2.1
      rw [hU, sum_union hdis, sum_range_succ]
      apply add_le_add ih
      have h := shell_recip hA hf (525+n)
      change (∑ x ∈ U, recip x) ≤ 2*q^(525+n+1) at h
      rw [show 525+n+1 = 526+n by omega, pow_add, ← mul_assoc] at h
      exact h
  let n := A.sup id
  have he : S n = A.filter (fun x => 2^525 ≤ x) := by
    ext x
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by
      have hsup : x ≤ n := Finset.le_sup (f := id) h.1
      have hpow : (2:ℕ)^n ≤ 2^(525+n) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (hsup.trans_lt Nat.lt_two_pow_self).trans_le hpow⟩⟩
  rw [← he]
  have hq : Summable (fun j : ℕ => (2*q^526)*q^j) :=
    (summable_geometric_of_lt_one (show 0 ≤ q by norm_num [q])
      (show q < 1 by norm_num [q])).mul_left _
  apply (hsum n).trans ((hq.sum_le_tsum _ (fun _ _ => by positivity)).trans _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (show 0 ≤ q by norm_num [q])
    (show q < 1 by norm_num [q])]
  norm_num [q]

private theorem shell_large {x : ℕ} (hx : 27 ≤ x) (h : ¬ shellLength x ≤ 525) :
    2^525 ≤ x := by
  have hlo := (Nat.le_div_iff_mul_le (by positivity)).mp (leading_digit hx).1
  have hpow : (2:ℕ)^525 ≤ 2^shellLength x := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private noncomputable def allToOddFactor : ℝ := 4/3 + 1 / (3 * (floorValue : ℝ))

private theorem sum_recip_le {A : Finset ℕ} (hA : StepPermutes A)
    (hf : ∀ x ∈ A, floorValue ≤ x) :
    (∑ x ∈ A, recip x) ≤ allToOddFactor * ∑ x ∈ A, oddRecip x := by
  have pointwise (x : ℕ) (hm : x ∈ A) :
      recip x - recip (step x) ≤ allToOddFactor * oddRecip x - recip x := by
    have hx : (0 : ℝ) < x := by exact_mod_cast (by decide : 0 < floorValue).trans_le (hf x hm)
    unfold oddRecip
    by_cases ho : x % 2 = 1
    · rw [ite_eq_left ho]
      have e : (2 : ℝ) * step x = 3*x+1 := by
        exact_mod_cast CombinedWindows.two_mul_step_odd x (by omega)
      have e' : (step x : ℝ) = (3*x+1)/2 := by linarith
      have hf' : (1 : ℝ) / x ≤ 1 / floorValue := recip_le_floor (hf x hm)
      have h :
          ((x : ℝ)+1) / (3*x+1) ≤ (1 + 1/(floorValue : ℝ))/3 := by
        calc
          _ ≤ ((x : ℝ)+1) / (3*x) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          _ = (1 + 1/(x : ℝ))/3 := by field_simp
          _ ≤ _ := by linarith
      have hm' := mul_le_mul_of_nonneg_right h (show 0 ≤ (1 : ℝ) / x by positivity)
      calc
        recip x - recip (step x) = ((x : ℝ)+1) / (3*x+1) * (1/x) := by
          unfold recip
          rw [e']
          field_simp
          ring
        _ ≤ _ := by
          apply hm'.trans_eq
          unfold allToOddFactor recip
          ring
    · rw [ite_eq_right ho]
      have e : (2 : ℝ) * step x = x := by exact_mod_cast CombinedWindows.two_mul_step_even x (by omega)
      have e' : (step x : ℝ) = x/2 := by linarith
      unfold recip
      rw [e']
      field_simp
      linarith
  have h := sum_le_sum pointwise
  simp only [sum_sub_distrib, ← mul_sum] at h
  have hperm := hA.sum_iterate 1 recip
  change (∑ x ∈ A, recip (step x)) = _ at hperm
  rw [hperm, sub_self] at h
  exact sub_nonneg.mp h

private noncomputable def tailAllowance : ℝ := 321/2097152
private noncomputable def gapAllowance : ℝ := 10580237664102933069824/443902449389746650087423

private theorem reciprocal_bound {A : Finset ℕ} (hA : StepPermutes A)
    (hances : ∀ x ∈ A, AncestorsAboveFloor x) (hu : ∀ x ∈ A, x % 3 ≠ 0)
    (certificate : FiniteCertificate) :
    (∑ x ∈ A, oddRecip x) / 3 ≤ gapAllowance := by
  classical
  have hf (x : ℕ) (hx : x ∈ A) : floorValue ≤ x := hances x hx x
    (by
      by_contra! hn
      have hz : x = 0 := by omega
      exact hu x hx (by simp [hz]))
    0 rfl
  let P := A.filter (fun x => 0 < credit x)
  let L := P.filter (fun x => shellLength x ≤ 525)
  let H := P.filter (fun x => ¬ shellLength x ≤ 525)
  have fact {x : ℕ} (hx : x ∈ P) :
      x % 2 = 1 ∧ (x % 9 = 2 ∨ x % 9 = 8) ∧ (x : ℝ) * credit x < maxCharge :=
    credit_active (hf x (mem_filter.mp hx).1) (hu x (mem_filter.mp hx).1) (mem_filter.mp hx).2
  have hinj : Set.InjOn endpoint P := by
    intro x hx y hy e
    have hinj := endpoint_injective hA (fun x hx => (by decide : 54 ≤ floorValue).trans (hf x hx))
    exact hinj (mem_filter.mpr ⟨(mem_filter.mp hx).1, (fact hx).1⟩)
      (mem_filter.mpr ⟨(mem_filter.mp hy).1, (fact hy).1⟩) e
  have hmaps : P.image endpoint ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hA.iterate_maps (shellLength x) (mem_filter.mp hx).1
  have hdebit : (∑ x ∈ P, recip (endpoint x)) ≤ allToOddFactor * ∑ x ∈ A, oddRecip x := by
    rw [← sum_image hinj]
    exact (sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by unfold recip; positivity)).trans
      (sum_recip_le hA hf)
  have hsmall : (∑ x ∈ L, residual x) ≤ finiteAllowance := by
    apply le_trans _ (certificate L ?_)
    · apply sum_le_sum
      intro x hx
      have hp := (mem_filter.mp hx).1
      have hxA := (mem_filter.mp hp).1
      exact residual_le_layers (mem_filter.mp hp).2 (fact hp).2.1 (fact hp).2.2.le
        (fun i => hf _ (hA.iterate_maps i hxA)) (mem_filter.mp hx).2
    · intro x hx
      have hp := (mem_filter.mp hx).1
      have hxA := (mem_filter.mp hp).1
      exact ⟨(mem_filter.mp hx).2, (fact hp).1, (fact hp).2.1,
        hances x hxA, hances _ (hA.iterate_maps (shellLength x) hxA)⟩
  have hlarge : (∑ x ∈ H, residual x) ≤ tailAllowance := by
    have hsub : H ⊆ A.filter (fun x => 2^525 ≤ x) := by
      intro x hx
      have hxA := (mem_filter.mp (mem_filter.mp hx).1).1
      exact mem_filter.mpr ⟨hxA, shell_large ((by decide : 27 ≤ floorValue).trans (hf x hxA))
        (mem_filter.mp hx).2⟩
    have hb : (∑ x ∈ H, recip x) ≤ 1024 / 2^25 :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold recip; positivity)).trans
        (tail_recip hA hf)
    calc
      _ ≤ ∑ x ∈ H, maxCharge * recip x := by
        apply sum_le_sum
        intro x hx
        have hp := (mem_filter.mp hx).1
        have hx' : (0 : ℝ) < x := by
          exact_mod_cast (by decide : 0 < floorValue).trans_le (hf x (mem_filter.mp hp).1)
        have hb : credit x ≤ maxCharge / (x : ℝ) := by
          apply (le_div_iff₀ hx').mpr
          exact (mul_comm _ _).le.trans (fact hp).2.2.le
        unfold residual recip
        rw [mul_one_div, mul_one_div]
        exact max_le (by unfold maxCharge; positivity)
          ((sub_le_self _ (by unfold debit; positivity)).trans hb)
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left hb (by norm_num [maxCharge])).trans_eq
          (by norm_num [maxCharge, tailAllowance])
  have hsplit := sum_filter_add_sum_filter_not P (fun x => shellLength x ≤ 525) residual
  change (∑ x ∈ L, residual x) + (∑ x ∈ H, residual x) = _ at hsplit
  have hcredit : (∑ x ∈ A, credit x) = ∑ x ∈ P, credit x := by
    unfold P
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : 0 < credit x
    · simp [h]
    · simp [le_antisymm (le_of_not_gt h) (credit_nonneg x)]
  have hpoint : (∑ x ∈ P, credit x) ≤
      (∑ x ∈ P, residual x) + debit * ∑ x ∈ P, recip (endpoint x) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact (sub_le_iff_le_add.mp (le_max_right 0 _))
  have hmain :
      (∑ x ∈ A, oddRecip x) ≤ finiteAllowance + tailAllowance +
        debit * (allToOddFactor * ∑ x ∈ A, oddRecip x) := by
    have hh := add_le_add (add_le_add hsmall hlarge)
      (mul_le_mul_of_nonneg_left hdebit (show 0 ≤ debit by norm_num [debit]))
    rw [hsplit] at hh
    exact (sum_credit hA).symm.trans hcredit |>.le.trans (hpoint.trans hh)
  have hpos : 0 < 1 - debit * allToOddFactor := by
    norm_num [debit, allToOddFactor, floorValue]
  have hratio :
      (finiteAllowance + tailAllowance) / (3 * (1 - debit * allToOddFactor)) = gapAllowance := by
    norm_num [finiteAllowance, tailAllowance, debit, allToOddFactor, floorValue, gapAllowance]
  rw [← hratio]
  apply (le_div_iff₀ (by positivity : 0 < 3 * (1 - debit * allToOddFactor))).mpr
  nlinarith


namespace ExtraCycle

/-- The period times ln 2 minus the number of odd inputs times ln 3. -/
noncomputable def logGap (C : ExtraCycle) : ℝ :=
  gap C.period (oddCount C.period C.minimum)

private theorem logGap_eq (C : ExtraCycle) : C.logGap = ∑ x ∈ C.states, logCorrection x := by
  have hpos (i : ℕ) : 0 < iterate i C.minimum := by
    have hm := C.lower (C.forward ((C.mem_states _).mpr ⟨0, C.period_pos, rfl⟩) i)
    exact (Nat.zero_lt_of_lt C.minimum_gt_one).trans_le hm
  have h := log_iterate C.period C.minimum hpos
  rw [C.returns, sub_self] at h
  rw [states, sum_image C.distinct_times]
  unfold logGap gap
  linarith

theorem logGap_pos (C : ExtraCycle) : 0 < C.logGap := by
  rw [C.logGap_eq]
  have hm : C.minimum ∈ C.states := (C.mem_states _).mpr ⟨0, C.period_pos, rfl⟩
  have hx : 0 < C.minimum := Nat.zero_lt_of_lt C.minimum_gt_one
  have hl : 0 < logCorrection C.minimum := by
    unfold logCorrection
    rw [ite_eq_left C.odd_minimum]
    exact Real.log_pos (lt_add_of_pos_right _ (by positivity))
  exact hl.trans_le (single_le_sum (fun x hx' => (logCorrection_bounds (hx.trans_le (C.lower hx'))).1) hm)

end ExtraCycle

/-- The uniform rational bound for every finite collection of additional cycles. -/
theorem finite_gap_bound (verified : VerifiedBelowTwoPow71) (certificate : FiniteCertificate)
    (cycles : Finset ExtraCycle) :
    (∑ C ∈ cycles, C.logGap) ≤ (10580237664102933069824 / 443902449389746650087423 : ℝ) := by
  let A := cycles.biUnion ExtraCycle.states
  have hA : StepPermutes A := by
    constructor
    · intro x hx
      obtain ⟨C, hC, hx'⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨C, hC, C.forward hx' 1⟩
    · intro x hx
      obtain ⟨C, hC, hx'⟩ := mem_biUnion.mp hx
      obtain ⟨z, hz, hz'⟩ := C.onto hx'
      exact ⟨z, mem_biUnion.mpr ⟨C, hC, hz⟩, hz'⟩
  have hances (x : ℕ) (hx : x ∈ A) : AncestorsAboveFloor x := by
    obtain ⟨C, _, hx'⟩ := mem_biUnion.mp hx
    intro z hz t h
    exact C.ancestor_floor verified hx' hz t h
  have hu (x : ℕ) (hx : x ∈ A) : x % 3 ≠ 0 := by
    obtain ⟨C, _, hx'⟩ := mem_biUnion.mp hx
    exact C.unit hx'
  have hdis : (cycles : Set ExtraCycle).PairwiseDisjoint ExtraCycle.states :=
    fun _ _ _ _ h => ExtraCycle.disjoint_states h
  simp only [ExtraCycle.logGap_eq, ← sum_biUnion hdis]
  change (∑ x ∈ A, logCorrection x) ≤ gapAllowance
  apply le_trans _ (reciprocal_bound hA hances hu certificate)
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro x hx
  obtain ⟨C, _, hx'⟩ := mem_biUnion.mp hx
  simpa only [div_eq_mul_inv] using
    (logCorrection_bounds ((Nat.zero_lt_of_lt C.minimum_gt_one).trans_le (C.lower hx'))).2

/-- Display (1). The sum converges and is strictly below 0.023835. -/
theorem total_gap_bound (verified : VerifiedBelowTwoPow71)
    (h : recurrenceBound ≤ (9601633043 / 137438953472 : ℚ)) :
    Summable ExtraCycle.logGap ∧ (∑' C : ExtraCycle, C.logGap) < (23835 / 1000000 : ℝ) := by
  have certificate := finiteCertificate_of_recurrenceBound h
  have hn : 0 ≤ ExtraCycle.logGap := fun C => C.logGap_pos.le
  have h := finite_gap_bound verified certificate
  exact ⟨summable_of_sum_le hn h, (Real.tsum_le_of_sum_le hn h).trans_lt (by norm_num)⟩

/-- The distance above the preceding multiple of ln 3. -/
noncomputable def periodRemainder (p : ℕ) : ℝ :=
  p * log 2 - (⌊(p : ℝ) * (log 2 / log 3)⌋ : ℤ) * log 3

/-- No additional cycle has a period whose remainder is at least 0.024. -/
theorem no_extra_cycle_at_period (verified : VerifiedBelowTwoPow71)
    (h : recurrenceBound ≤ (9601633043 / 137438953472 : ℚ)) (p : ℕ) (large : (3 / 125 : ℝ) ≤ periodRemainder p) :
    ¬ ∃ C : ExtraCycle, C.period = p := by
  rintro ⟨C, rfl⟩
  have hp := C.logGap_pos
  have hl : 0 < log 3 := Real.log_pos (by norm_num)
  have hk : (oddCount C.period C.minimum : ℝ) ≤ (C.period : ℝ) * (log 2 / log 3) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hl).mpr
    unfold ExtraCycle.logGap gap at hp
    linarith
  have hf : ((oddCount C.period C.minimum : ℤ) : ℝ) ≤
      (⌊(C.period : ℝ) * (log 2 / log 3)⌋ : ℤ) := by
    exact_mod_cast Int.le_floor.mpr (by simpa using hk)
  have hle : periodRemainder C.period ≤ C.logGap := by
    unfold periodRemainder ExtraCycle.logGap gap
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by simpa using hf) hl.le) _
  obtain ⟨hs, hb⟩ := total_gap_bound verified h
  have hi := hs.le_tsum C (fun D _ => D.logGap_pos.le)
  linarith [large.trans (hle.trans hi)]

#print axioms finiteCertificate_of_recurrenceBound
#print axioms endpoint_quotient
#print axioms ExtraCycle.logGap_pos
#print axioms finite_gap_bound
#print axioms total_gap_bound
#print axioms no_extra_cycle_at_period

end CollatzGapSum
