import IndependentMerger
import ParityWindows
import CombinedWindows
import P006ActualCycle

/-! Splitting positive orbits by periodicity, and each obstruction by scale.
The conjecture is the right side of GeneralMerger.target_iff_convergence. -/
namespace SkeletonA.CycleEscape

open DivergenceVerification (step iterate iterate_add SameParityPrefix)
open PossibilitiesP006 (Follows wordDenominator)
open PossibilitiesP004 (wordNumerator)

abbrev Collatz : Prop := ∀ n : Nat, 0 < n → MersenneMerger.ReachesOne n

/-- Record the actual parities, starting with the input. -/
def itinerary : Nat → Nat → List Bool
  | 0, _ => []
  | p+1, n => (n % 2 == 1) :: itinerary p (step n)

theorem itinerary_length (p n : Nat) : (itinerary p n).length = p := by
  induction p generalizing n <;> simp [itinerary, *]

private theorem cast_step (n : Nat) : PossibilitiesP006.step 1 (n : Int) = (step n : Nat) := by
  unfold PossibilitiesP006.step step
  split <;> split <;> omega

private theorem follows_itinerary (p n : Nat) :
    Follows 1 (itinerary p n) n (iterate p n) := by
  induction p generalizing n with
  | zero => rfl
  | succ p ih =>
    change _ ∧ _
    constructor
    · split <;> rename_i h <;> simp at h <;> omega
    · rw [cast_step, CombinedWindows.iterate_succ_step]
      exact ih (step n)

/-- A candidate minimum, with no second visit or smaller value before step p. -/
def AboveInside (p x : Nat) : Prop := ∀ i, 0 < i → i < p → x < iterate i x

/-- Repetition of h initial parity symbols at an interior position costs 2^h in height. -/
def WindowSpacing (p x : Nat) : Prop :=
  ∀ i h, 0 < i → i < p → SameParityPrefix h x (iterate i x) → x + 2^h ≤ iterate i x

def Node_spacing : Prop := ∀ p x, AboveInside p x → WindowSpacing p x

theorem spacing_closed : Node_spacing := by
  intro p x above i h hi hip same
  have lt := above i hi hip
  have eq := DivergenceVerification.sameParityPrefix_mod h x (iterate i x) same
  have dvd := CombinedWindows.dvd_sub_of_mod_eq (2^h) (iterate i x) x eq.symm
  have le := Nat.le_of_dvd (show 0 < iterate i x - x by omega) dvd
  omega

def Node_equation : Prop := ∀ p x : Nat,
  iterate p x = x ↔ wordDenominator (itinerary p x) * (x : Int) = wordNumerator (itinerary p x)

theorem equation_closed : Node_equation := by
  intro p x
  have actual := (PossibilitiesP006.follows_iff_affine 1 (by decide) _ _ _).mp (follows_itinerary p x)
  simp only [Int.one_mul] at actual
  unfold wordDenominator
  have pos : 0 < (2 : Int)^(itinerary p x).length := Int.pow_pos (by decide)
  constructor
  · intro ret
    rw [ret] at actual
    rw [Int.sub_mul]
    omega
  · intro eq
    rw [Int.sub_mul] at eq
    have same : (2 : Int)^(itinerary p x).length * (iterate p x : Int) =
        (2 : Int)^(itinerary p x).length * (x : Int) := by omega
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos) same
    omega

/-- The product window for a lap based at its strict minimum. -/
def ProductWindow (p x : Nat) : Prop :=
  2^p * CombinedWindows.boundProd (fun _ => x) p x ≤ CombinedWindows.boundSucc (fun _ => x) p x

def Node_product : Prop :=
  ∀ p x, 0 < x → AboveInside p x → iterate p x = x → ProductWindow p x

theorem product_closed : Node_product := by
  intro p x hx above ret
  apply CombinedWindows.window_test _ _ _ hx ret
  intro i hi _
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact Nat.le_of_lt (above _ (by omega) hi)

/-- If the minimal return time exceeds the minimum, the lap reaches twice its minimum. -/
def Doubles (p x : Nat) : Prop := ∃ i, i < p ∧ 2*x ≤ iterate i x
def Node_lengthRange : Prop := ∀ p x, x < p → AboveInside p x → iterate p x = x → Doubles p x

theorem lengthRange_closed : Node_lengthRange := by
  intro p x long above lap
  apply Classical.byContradiction
  intro never
  let values := (List.range p).map (fun i => iterate i x)
  have distinct : values.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp [values] at hi hj ⊢
    intro same
    have equal := congrArg (iterate (p-j)) same
    rw [← iterate_add, ← iterate_add, show j+(p-j)=p by omega, lap] at equal
    have strict := above (i+(p-j)) (by omega) (by omega)
    omega
  have subset : values ⊆ List.range' x x := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hip := List.mem_range.mp hi
    have lo : x ≤ iterate i x := by
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => exact Nat.le_of_lt (above _ (by omega) hip)
    have hi' : ¬ 2*x ≤ iterate i x := fun h => never ⟨i,hip,h⟩
    exact List.mem_range'_1.mpr ⟨lo,by omega⟩
  have count := distinct.length_le_of_subset subset
  simp [values] at count
  omega

/-- Exclude an integral quotient at x for the actual p-symbol word. -/
def Exclude (p x : Nat) : Prop :=
  AboveInside p x → WindowSpacing p x → ProductWindow p x →
    wordDenominator (itinerary p x) * (x : Int) ≠ wordNumerator (itinerary p x)

def Node_shortLap : Prop := ∀ p x, 0 < p → 1 < x → p ≤ x → Exclude p x
def Node_longLap : Prop := ∀ p x, 1 < x → x < p → Doubles p x → Exclude p x

def Escapes (x : Nat) : Prop := ∀ B, ∃ K, ∀ t, K ≤ t → B < iterate t x

/-- Eventual exponential lower growth, allowing any positive reciprocal-integer rate. -/
def Exponential (x : Nat) : Prop :=
  ∃ d K : Nat, 0 < d ∧ ∀ t, K ≤ t → 2^(t/d) ≤ iterate t x

def Drops (x : Nat) : Prop := ∃ t, iterate t x < x

def Node_fastDrop : Prop := ∀ x, 1 < x → Escapes x → Exponential x → Drops x
def Node_slowDrop : Prop := ∀ x, 1 < x → Escapes x → ¬ Exponential x → Drops x

private theorem bounded_below_on_lap {p x : Nat} (hp : 0 < p) (interior : AboveInside p x)
    (ret : iterate p x = x) (t : Nat) : x ≤ iterate t x := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t = 0
    · subst t; exact Nat.le_refl _
    by_cases early : t < p
    · exact Nat.le_of_lt (interior _ (by omega) early)
    · have sum : p + (t-p) = t := by omega
      rw [← sum, iterate_add, ret]
      exact ih _ (by omega)

private theorem exclude_of_collatz (allOne : Collatz) {p x : Nat} (hp : 0 < p) (hx : 1 < x) :
    Exclude p x := by
  intro interior _ _ eq
  obtain ⟨t, hit⟩ := allOne x (by omega)
  have floor := bounded_below_on_lap hp interior ((equation_closed p x).mpr eq) t
  omega

theorem shortLap_of_collatz (h : Collatz) : Node_shortLap :=
  fun _ _ hp hx _ => exclude_of_collatz h hp hx

theorem longLap_of_collatz (h : Collatz) : Node_longLap :=
  fun _ _ hx hp _ => exclude_of_collatz h (by omega) hx

private theorem drop_of_collatz (h : Collatz) {x : Nat} (hx : 1 < x) : Drops x := by
  obtain ⟨t, eq⟩ := h x (by omega)
  exact ⟨t, by omega⟩

theorem fastDrop_of_collatz (h : Collatz) : Node_fastDrop := fun _ hx _ _ => drop_of_collatz h hx
theorem slowDrop_of_collatz (h : Collatz) : Node_slowDrop := fun _ hx _ _ => drop_of_collatz h hx

private theorem least_witness {P : Nat → Prop} (h : ∃ x, P x) :
    ∃ m, P m ∧ ∀ x, P x → m ≤ x := by
  obtain ⟨x, hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases smaller : ∃ y, y < x ∧ P y
    · obtain ⟨y, lt, hy⟩ := smaller
      exact ih y lt hy
    · exact ⟨x, hx, fun y hy => Classical.byContradiction (fun bad => smaller ⟨y, by omega, hy⟩)⟩

/-- An orbit without repeated values visits a fixed finite interval only finitely often. -/
private theorem escapes_of_distinct {n : Nat}
    (distinct : ∀ i j, iterate i n = iterate j n → i = j) : Escapes n := by
  intro B
  have above (b : Nat) : ∃ K, ∀ t, K ≤ t → b ≤ iterate t n := by
    induction b with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨K, hK⟩ := ih
      by_cases seen : ∃ i, iterate i n = b
      · obtain ⟨i, at_i⟩ := seen
        refine ⟨max K (i+1), fun t ht => ?_⟩
        have lower := hK t (Nat.le_trans (Nat.le_max_left ..) ht)
        have late := Nat.le_trans (Nat.le_max_right ..) ht
        have ne : iterate t n ≠ b := fun e => (by omega : t ≠ i) (distinct t i (e.trans at_i.symm))
        omega
      · exact ⟨K, fun t ht => by
          have lower := hK t ht
          have ne : iterate t n ≠ b := fun e => seen ⟨t, e⟩
          omega⟩
  exact above (B+1)

private theorem reaches_on_lap (equation : Node_equation) (spacing : Node_spacing)
    (product : Node_product) (extent : Node_lengthRange) (short : Node_shortLap) (long : Node_longLap)
    {z d : Nat} (hz : 0 < z) (hd : 0 < d) (ret : iterate d z = z) : MersenneMerger.ReachesOne z := by
  obtain ⟨x, ⟨a, at_x⟩, lower⟩ := least_witness (P := fun x => ∃ a, iterate a z = x) ⟨z, 0, rfl⟩
  have ret_x : iterate d x = x := by
    rw [← at_x, ← iterate_add, Nat.add_comm a d, iterate_add, ret]
  obtain ⟨p, ⟨hp, lap⟩, first⟩ := least_witness (P := fun p => 0 < p ∧ iterate p x = x)
    ⟨d, hd, ret_x⟩
  have interior : AboveInside p x := by
    intro t ht htp
    have floor := lower (iterate t x) ⟨a+t, by rw [iterate_add, at_x]⟩
    have ne : iterate t x ≠ x := fun same => (by omega : ¬ p ≤ t) (first t ⟨ht, same⟩)
    omega
  have hx : 0 < x := by
    rw [← at_x]
    exact IndependentMerger.iterate_pos hz a
  by_cases one : x = 1
  · exact ⟨a, at_x.trans one⟩
  · have excl : Exclude p x := by
      by_cases h : p ≤ x
      · exact short p x hp (by omega) h
      · exact long p x (by omega) (by omega) (extent p x (by omega) interior lap)
    exact False.elim (excl interior (spacing p x interior) (product p x hx interior lap) ((equation p x).mp lap))

/-- Every positive periodic state belongs to the shortcut cycle through 1. -/
def Node_noExtraCycle : Prop :=
  ∀ x p, 0 < x → 0 < p → iterate p x = x → x = 1 ∨ x = 2

def Node_noEscape : Prop := ∀ x, 0 < x → ¬ Escapes x

private theorem on_base_cycle (t : Nat) : iterate t 1 = 1 ∨ iterate t 1 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [iterate]
    rcases ih with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem periodic_hit_one {x p : Nat} (hp : 0 < p) (lap : iterate p x = x)
    (hit : MersenneMerger.ReachesOne x) : x = 1 ∨ x = 2 := by
  obtain ⟨t, ht⟩ := hit
  have again (k : Nat) : iterate (p*k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, iterate_add, ih, lap]
  have large := Nat.mul_le_mul_right t hp
  have last := again t
  rw [show p*t = t+(p*t-t) by omega, iterate_add, ht] at last
  rw [← last]
  exact on_base_cycle _

theorem noExtraCycle_of_collatz (h : Collatz) : Node_noExtraCycle :=
  fun x _ hx hp lap => periodic_hit_one hp lap (h x hx)

theorem noExtraCycle_of_lapNodes (equation : Node_equation) (spacing : Node_spacing)
    (product : Node_product) (extent : Node_lengthRange) (short : Node_shortLap) (long : Node_longLap) : Node_noExtraCycle := by
  intro x p hx hp lap
  exact periodic_hit_one hp lap (reaches_on_lap equation spacing product extent short long hx hp lap)

private theorem escape_after {x : Nat} (esc : Escapes x) (i : Nat) : Escapes (iterate i x) := by
  intro B
  obtain ⟨K, bound⟩ := esc B
  exact ⟨K, fun t late => by rw [← iterate_add]; exact bound _ (by omega)⟩

private theorem one_does_not_escape : ¬ Escapes 1 := by
  intro esc
  obtain ⟨K, bound⟩ := esc 2
  have large := bound K (Nat.le_refl _)
  rcases on_base_cycle K with eq | eq <;> omega

theorem noEscape_of_collatz (h : Collatz) : Node_noEscape := by
  intro x hx esc
  obtain ⟨t, hit⟩ := h x hx
  have tail := escape_after esc t
  rw [hit] at tail
  exact one_does_not_escape tail

private theorem exponential_after_iff (x i : Nat) : Exponential (iterate i x) ↔ Exponential x := by
  constructor
  · rintro ⟨d,K,hd,rate⟩
    refine ⟨2*d,2*i+K,by omega,fun t ht => ?_⟩
    have tail := rate (t-i) (by omega)
    rw [← iterate_add, show i+(t-i) = t by omega] at tail
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right
      (show t/2 ≤ t-i by omega))) tail
  · rintro ⟨d,K,hd,rate⟩
    refine ⟨d,K,hd,fun t ht => ?_⟩
    rw [← iterate_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right
      (show t ≤ i+t by omega))) (rate (i+t) (by omega))

private theorem exclude_escape_by_drop {P : Nat → Prop}
    (shift : ∀ x i, P x → P (iterate i x))
    (drop : ∀ x, 1 < x → Escapes x → P x → Drops x)
    {n : Nat} (hn : 0 < n) (esc : Escapes n) (property : P n) : False := by
  obtain ⟨x, ⟨pos, escape, px⟩, lo⟩ := least_witness (P := fun x => 0 < x ∧ Escapes x ∧ P x)
    ⟨n, hn, esc, property⟩
  have ne : x ≠ 1 := fun e => one_does_not_escape (e ▸ escape)
  obtain ⟨t, lt⟩ := drop x (by omega) escape px
  have floor := lo _ ⟨IndependentMerger.iterate_pos pos t, escape_after escape t, shift x t px⟩
  omega

theorem fastDrop_iff : Node_fastDrop ↔ ∀ x, 0 < x → Escapes x → ¬ Exponential x :=
  ⟨fun drop _ pos esc rate => exclude_escape_by_drop
    (fun x i => (exponential_after_iff x i).mpr) drop pos esc rate,
   fun h x hx esc rate => False.elim (h x (by omega) esc rate)⟩

theorem slowDrop_iff : Node_slowDrop ↔ ∀ x, 0 < x → Escapes x → Exponential x :=
  ⟨fun drop _ pos esc => Classical.byContradiction (fun slow => exclude_escape_by_drop
    (P := fun x => ¬ Exponential x) (fun x i hx h => hx ((exponential_after_iff x i).mp h))
    drop pos esc slow),
   fun h x hx esc slow => False.elim (slow (h x (by omega) esc))⟩

theorem noEscape_of_dropNodes (fast : Node_fastDrop) (slow : Node_slowDrop) : Node_noEscape :=
  fun x pos esc => fastDrop_iff.mp fast x pos esc (slowDrop_iff.mp slow x pos esc)

theorem collatz_of_cycle_and_escape (cycles : Node_noExtraCycle) (noEscape : Node_noEscape) : Collatz := by
  intro n pos
  by_cases repeated : ∃ i j, i < j ∧ iterate i n = iterate j n
  · obtain ⟨i,j,lt,eq⟩ := repeated
    have lap : iterate (j-i) (iterate i n) = iterate i n := by
      rw [← iterate_add, show i+(j-i)=j by omega, ← eq]
    rcases cycles _ _ (IndependentMerger.iterate_pos pos i) (by omega) lap with one | two
    · exact ⟨i,one⟩
    · exact ⟨i+1,by rw [iterate,two]; rfl⟩
  · apply False.elim
    apply noEscape n pos
    apply escapes_of_distinct
    intro i j eq
    by_cases lt : i < j
    · exact False.elim (repeated ⟨i,j,lt,eq⟩)
    by_cases gt : j < i
    · exact False.elim (repeated ⟨j,i,gt,eq.symm⟩)
    omega

theorem collatz_of_nodes : Node_equation → Node_spacing → Node_product → Node_lengthRange → Node_shortLap →
    Node_longLap → Node_fastDrop → Node_slowDrop → Collatz :=
  fun eqn spacing product extent short long fast slow =>
    collatz_of_cycle_and_escape (noExtraCycle_of_lapNodes eqn spacing product extent short long)
      (noEscape_of_dropNodes fast slow)

#print axioms equation_closed
#print axioms spacing_closed
#print axioms product_closed
#print axioms lengthRange_closed
#print axioms collatz_of_nodes
end SkeletonA.CycleEscape
