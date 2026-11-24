import Skeleton_A_CycleEscape
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer bounds for a strict-minimum shortcut lap. The period exclusion below
uses both the cost of the first odd inputs and the spacing of distinct odd
integers. All logarithms are natural. -/
namespace SkeletonA.CycleEscape.LongLap

open DivergenceVerification (iterate step oddCount iterate_add)
open Finset Real

noncomputable def gap (p k : ℕ) : ℝ := p * log 2 - k * log 3

private def oddTimes (p x : ℕ) := (range p).filter (fun i => iterate i x % 2 = 1)

private theorem card_oddTimes (p x : ℕ) : (oddTimes p x).card = oddCount p x := by
  induction p with
  | zero => simp [oddTimes, oddCount]
  | succ p ih =>
    by_cases h : iterate p x % 2 = 0
    · simp [oddTimes, range_add_one, filter_insert, h, oddCount, ← ih]
    · have h' : iterate p x % 2 = 1 := by omega
      simp [oddTimes, range_add_one, filter_insert, h', oddCount, ← ih]

private theorem count_le (p x : ℕ) : oddCount p x ≤ p := by
  rw [← card_oddTimes]
  exact (card_filter_le ..).trans_eq (card_range p)

private noncomputable def correction (c : ℕ) : ℝ := log (1 + 1 / (3 * c : ℝ))

private theorem gap_sum (p x : ℕ) (hx : 0 < x) (ret : iterate p x = x) :
    gap p (oddCount p x) = ∑ i ∈ oddTimes p x, correction (iterate i x) := by
  have increment (i : ℕ) :
      log (iterate (i+1) x) - log (iterate i x) =
        (if iterate i x % 2 = 1 then log 3 + correction (iterate i x) else 0) - log 2 := by
    let c := iterate i x
    have hc : (0 : ℝ) < c := by exact_mod_cast IndependentMerger.iterate_pos hx i
    change log (step c) - log c = (if c % 2 = 1 then _ else _) - _
    by_cases he : c % 2 = 0
    · have eq : (2 : ℝ) * step c = c := by exact_mod_cast CombinedWindows.two_mul_step_even c he
      rw [show (step c : ℝ) = c / 2 by linarith, log_div hc.ne' (by norm_num)]
      simp [he]
    · have eq : (2 : ℝ) * step c = 3 * c + 1 := by
        exact_mod_cast CombinedWindows.two_mul_step_odd c he
      have hrewrite : (step c : ℝ) = 3 * c * (1 + 1 / (3 * c)) / 2 := by
        field_simp
        linarith
      simp only [show c % 2 = 1 by omega, ite_true]
      rw [hrewrite, log_div (by positivity) (by norm_num),
        log_mul (by positivity) (by positivity), log_mul (by norm_num) hc.ne']
      unfold correction
      dsimp [c]
      ring
  have e := sum_congr (s₁ := range p) rfl (fun i _ => increment i)
  rw [sum_range_sub (fun i => log (iterate i x)), ret, show iterate 0 x = x from rfl, sub_self, sum_sub_distrib, ← sum_filter, sum_add_distrib] at e
  simp only [sum_const, card_range, nsmul_eq_mul] at e
  change 0 = ((oddTimes p x).card : ℝ) * log 3 + _ - _ at e
  rw [card_oddTimes] at e
  unfold gap oddTimes
  linarith

/-- Every finite path has at least the affine offset of the word with
all its odd steps first. This bound also holds for prescribed rational paths. -/
private theorem offset_floor (p x : ℕ) :
    (3 : ℝ) ^ oddCount p x * (x + 1) ≤
      (2 : ℝ)^p * iterate p x + 2 ^ oddCount p x := by
  induction p with
  | zero => simp [oddCount, iterate]
  | succ p ih =>
    let c := iterate p x
    by_cases he : c % 2 = 0
    · have e : (2 : ℝ) * step c = c := by exact_mod_cast CombinedWindows.two_mul_step_even c he
      simp only [oddCount, show iterate p x % 2 = 0 from he, ite_true, Nat.add_zero, pow_succ,
        iterate, mul_assoc]
      exact ih.trans_eq (congrArg (fun t : ℝ => (2 : ℝ)^p * t + 2^oddCount p x) e.symm)
    · have e : (2 : ℝ) * step c = 3 * c + 1 := by
        exact_mod_cast CombinedWindows.two_mul_step_odd c he
      have powle : (2 : ℝ)^oddCount p x ≤ 2^p := pow_le_pow_right₀ (by norm_num) (count_le p x)
      simp only [oddCount, show iterate p x % 2 ≠ 0 from he, ite_false, pow_succ, iterate, mul_assoc]
      change _ ≤ (2 : ℝ)^p * (2 * step c) + _
      rw [e]
      dsimp [c]
      linarith [show (2 : ℝ)^p * (3 * iterate p x + 1) =
        3 * ((2 : ℝ)^p * iterate p x) + 2^p by ring]

private theorem distinct_times {p x : ℕ} (inside : AboveInside p x) (ret : iterate p x = x)
    {i j : ℕ} (hi : i < p) (hj : j < p) (eq : iterate i x = iterate j x) : i = j := by
  wlog lt : i < j generalizing i j
  · by_contra ne
    exact ne (this hj hi eq.symm (by omega)).symm
  have e := congrArg (iterate (p-j)) eq
  rw [← iterate_add, ← iterate_add, show j + (p-j) = p by omega, ret] at e
  have := inside (i + (p-j)) (by omega) (by omega)
  omega

/-- Summing the odd-step corrections for distinct odd integers at least x
gives 6 times the sum at most log(1 + 2k/(x-1)). -/
private theorem packed (s : Finset ℕ) (x : ℕ) (hx : 1 < x)
    (members : ∀ c ∈ s, x ≤ c ∧ c % 2 = 1) :
    6 * ∑ c ∈ s, correction c ≤ log (1 + 2 * s.card / (x - 1 : ℝ)) := by
  induction s using Finset.induction_on_min generalizing x with
  | empty => simp
  | insert c s lt ih =>
    have hin := members c (mem_insert_self ..)
    have hc : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
    have hx' : (1 : ℝ) < x := by exact_mod_cast hx
    have hxc : (x : ℝ) ≤ c := by exact_mod_cast hin.1
    have tail := ih (c+2) (by omega) (by
      intro d hd
      have hm := members d (mem_insert_of_mem hd)
      have := lt d hd
      exact ⟨by omega, hm.2⟩)
    push_cast at tail
    have bound := Real.log_le_sub_one_of_pos (x := 1 + 1 / (3 * c)) (by positivity)
    have lower := Real.lt_log_one_add_of_pos (x := 2 / (c - 1 : ℝ)) (by positivity)
    have frac : 2 * (2 / (c - 1 : ℝ)) / (2 / (c - 1 : ℝ) + 2) = 2 / c := by
      field_simp
      ring
    rw [frac] at lower
    have localBound : 6 * correction c ≤ log (1 + 2 / (c - 1 : ℝ)) := by
      unfold correction
      linarith [show 6 * (1 / (3 * c : ℝ)) = 2 / c by ring]
    have hnot : c ∉ s := fun h => (lt_irrefl c) (lt c h)
    rw [sum_insert hnot, card_insert_of_notMem hnot, mul_add, Nat.cast_add_one]
    apply (add_le_add localBound tail).trans
    rw [show (c : ℝ) + 2 - 1 = c + 1 by ring] at *
    rw [← log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc
      _ = 1 + 2 * (s.card + 1 : ℝ) / (c - 1) := by field_simp; ring
      _ ≤ _ := by gcongr

/-- The two count inequalities every strict-minimum lap with minimum above one
must satisfy. The lower inequality is strict because log(1+t) > t/(1+t). -/
theorem lap_bounds {p x : ℕ} (hx : 1 < x) (hp : 0 < p)
    (inside : AboveInside p x) (ret : iterate p x = x) :
    1 - (2/3 : ℝ)^oddCount p x < (x + 1 : ℝ) * gap p (oddCount p x) ∧
    6 * gap p (oddCount p x) ≤ log (1 + 2 * (oddCount p x : ℝ) / (x - 1)) := by
  let k := oddCount p x
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hk : 0 < k := by
    have hodd : x % 2 = 1 := by
      by_contra h
      have even := CombinedWindows.two_mul_step_even x (by omega)
      by_cases h1 : 1 < p
      · have h2 := inside 1 (by decide) h1
        change x < step x at h2
        omega
      · have : p = 1 := by omega
        subst p
        change step x = x at ret
        omega
    have mem : 0 ∈ oddTimes p x := by simp [oddTimes, hp, iterate, hodd]
    change 0 < oddCount p x
    rw [← card_oddTimes]
    exact Finset.card_pos.mpr ⟨0, mem⟩
  constructor
  · let u := 1 - (2/3 : ℝ)^k
    have hu : 0 < u := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hk.ne')
    have hu' : u ≤ 1 := sub_le_self _ (by positivity)
    have off := offset_floor p x
    rw [ret] at off
    have e : 1 + u / x ≤ (2 : ℝ)^p / 3^k := by
      dsimp only [u]
      rw [div_pow]
      field_simp
      dsimp [k] at *
      linarith
    have lg := Real.log_le_log (by positivity) e
    rw [Real.log_div (by positivity) (by positivity), log_pow, log_pow] at lg
    have strict := Real.lt_log_one_add_of_pos (x := u / x) (by positivity)
    have small : u / (x + 1) ≤ 2 * (u / x) / (u / x + 2) := by
      field_simp
      nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu')]
    exact (div_lt_iff₀ (by positivity)).mp (small.trans_lt (strict.trans_le lg)) |>.trans_eq (mul_comm ..)
  · let s := oddTimes p x
    have inj : Set.InjOn (fun i => iterate i x) s := by
      intro i hi j hj eq
      exact distinct_times inside ret (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) eq
    have bound := packed (s.image (fun i => iterate i x)) x hx (by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have ht := mem_filter.mp hi
      refine ⟨?_, ht.2⟩
      by_cases h0 : i = 0
      · subst i; rfl
      · exact (inside i (by omega) (mem_range.mp ht.1)).le)
    rw [sum_image inj, card_image_of_injOn inj] at bound
    rw [gap_sum p x (by omega) ret, ← card_oddTimes]
    exact bound

/-- The region left by the two unconditional bounds. -/
def Admissible (p x k : ℕ) : Prop :=
  1 - (2/3 : ℝ)^k < (x + 1 : ℝ) * gap p k ∧
  6 * gap p k ≤ log (1 + 2 * (k : ℝ) / (x - 1))

theorem exclude_outside_bounds {p x : ℕ} (hx : 1 < x) (hp : 0 < p)
    (outside : ¬ Admissible p x (oddCount p x)) : Exclude p x := by
  intro inside _ _ eq
  exact outside (lap_bounds hx hp inside ((equation_closed p x).mpr eq))

/-- j is a trial odd count just below exact equality of the two powers. -/
def Resonant (p j : ℕ) : Prop :=
  0 < gap p j ∧ p * gap p j ≤ 1 - (2/3 : ℝ)^j

private theorem impossible_at_resonance {p x j k : ℕ} (hx : 1 < x) (long : x < p)
    (res : Resonant p j) (width : j ≤ 364 * (x - 1)) : ¬ Admissible p x k := by
  rintro ⟨lo, hi⟩
  obtain ⟨pos, tiny⟩ := res
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have xp : (x : ℝ) + 1 ≤ p := by exact_mod_cast long
  have log3 : 1 < log (3 : ℝ) := by
    have := Real.lt_log_one_add_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have posk : 0 < gap p k := by
    have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2:ℝ)/3 ≤ 1) (n := k)
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (x + 1 : ℝ)) hn]
  rcases lt_trichotomy k j with h | rfl | h
  · have kj : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have w : (j : ℝ) ≤ 364 * (x - 1 : ℝ) := by
      have hw : (j : ℝ) ≤ 364 * ((x - 1 : ℕ) : ℝ) := by exact_mod_cast width
      simpa [Nat.cast_sub (show 1 ≤ x by omega)] using hw
    have arg : 1 + 2 * (k : ℝ) / (x - 1) ≤ 3^6 := by
      have : 2 * (k : ℝ) / (x-1) ≤ 728 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      norm_num
      linarith
    have logle := Real.log_le_log (by positivity : 0 < 1 + 2 * (k : ℝ) / (x - 1)) arg
    rw [Real.log_pow] at logle
    unfold gap at pos hi
    norm_num at logle
    nlinarith [mul_nonneg (sub_nonneg.mpr kj) (by linarith : 0 ≤ log (3 : ℝ))]
  · linarith [mul_le_mul_of_nonneg_right xp pos.le]
  · have jk : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have gj : gap p j ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ p by linarith) pos.le
      linarith [show 0 ≤ (2/3 : ℝ)^j by positivity]
    unfold gap at gj posk
    nlinarith [mul_nonneg (sub_nonneg.mpr jk) (by linarith : 0 ≤ log (3 : ℝ))]

/-- An exclusion depending on the period and minimum alone. It covers every
possible actual odd count, including counts different from the trial j. -/
theorem longLap_resonant {p x j : ℕ} (hx : 1 < x) (long : x < p)
    (res : Resonant p j) (width : j ≤ 364 * (x - 1)) : Exclude p x :=
  exclude_outside_bounds hx (by omega) (impossible_at_resonance hx long res width)

/-- External finite verification, restricted to positive starts. -/
def VerifiedBelowTwoPow71 : Prop :=
  ∀ x : ℕ, 0 < x → x < 2^71 → MersenneMerger.ReachesOne x

private theorem exclude_below_floor (verified : VerifiedBelowTwoPow71) {p x : ℕ}
    (hx : 1 < x) (hp : 0 < p) (small : x < 2^71) : Exclude p x := by
  intro inside _ _ eq
  have ret := (equation_closed p x).mpr eq
  obtain ⟨t, hit⟩ := verified x (by omega) small
  have floor (i : ℕ) : x ≤ iterate i x := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i < p
      · cases i with
        | zero => exact le_rfl
        | succ i => exact (inside _ (by omega) early).le
      · rw [show i = p + (i-p) by omega, iterate_add, ret]
        exact ih _ (by omega)
  have := floor t
  omega

theorem longLap_resonant_of_floor (verified : VerifiedBelowTwoPow71) {p j : ℕ}
    (res : Resonant p j) (width : j ≤ 364 * (2^71 - 1)) :
    ∀ x, 1 < x → x < p → Exclude p x := by
  intro x hx long
  by_cases small : x < 2^71
  · exact exclude_below_floor verified hx (by omega) small
  · exact longLap_resonant hx long res (by omega)

/-- The exact remaining proposition, with a lower cutoff for the minimum. -/
def Remainder (cutoff : ℕ) : Prop :=
  ∀ p x, cutoff ≤ x → 1 < x → x < p → Admissible p x (oddCount p x) →
    AboveInside p x → iterate p x ≠ x

private theorem remainder_of_node (node : Node_longLap) (cutoff : ℕ) : Remainder cutoff := by
  intro p x _ hx long _ inside ret
  exact node p x hx long (lengthRange_closed p x long inside ret) inside
    (spacing_closed p x inside) (product_closed p x (by omega) inside ret) ((equation_closed p x).mp ret)

private theorem node_of_remainder {cutoff : ℕ} (remaining : Remainder cutoff)
    (below : ∀ p x, 1 < x → x < p → x < cutoff → Exclude p x) : Node_longLap := by
  intro p x hx long _
  by_cases small : x < cutoff
  · exact below p x hx long small
  · intro inside _ _ eq
    have ret := (equation_closed p x).mpr eq
    exact remaining p x (by omega) hx long (lap_bounds hx (by omega) inside ret) inside ret

theorem node_iff_remainder : Node_longLap ↔ Remainder 0 :=
  ⟨fun n => remainder_of_node n _, fun r => node_of_remainder r (by omega)⟩

theorem node_iff_remainder_of_floor (verified : VerifiedBelowTwoPow71) :
    Node_longLap ↔ Remainder (2^71) :=
  ⟨fun n => remainder_of_node n _, fun r => node_of_remainder r (fun _ _ hx long small =>
    exclude_below_floor verified hx (by omega) small)⟩

#print axioms lap_bounds
#print axioms exclude_outside_bounds
#print axioms longLap_resonant
#print axioms longLap_resonant_of_floor
#print axioms node_iff_remainder
#print axioms node_iff_remainder_of_floor

end SkeletonA.CycleEscape.LongLap
