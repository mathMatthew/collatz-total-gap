import P004FixedBlock

/-!
P006: actual signed-integer cycles for the P004 fixed-block criterion.

The orbit predicate below checks the parity at every step of the actual
shortcut map. An odd offset is essential for the affine converse. These
theorems do not assert positivity or a new primitive cycle. They do not
formalize cutoff existence, rotation, or the common-cycle classification.
-/

namespace PossibilitiesP006

open PossibilitiesP004

def step (d x : Int) : Int :=
  if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- A prescribed finite parity path under the actual map, with both endpoints. -/
def Follows (d : Int) : List Bool → Int → Int → Prop
  | [], x, y => x = y
  | bit :: rest, x, y =>
      x % 2 = (if bit then 1 else 0) ∧ Follows d rest (step d x) y

instance followsDecidable (d : Int) : (word : List Bool) → (x y : Int) →
    Decidable (Follows d word x y)
  | [], x, y => inferInstanceAs (Decidable (x = y))
  | bit :: rest, x, y =>
    letI := followsDecidable d rest (step d x) y
    inferInstanceAs (Decidable
      (x % 2 = (if bit then 1 else 0) ∧ Follows d rest (step d x) y))

theorem three_pow_mod_two (k : Nat) : (3 : Int) ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => simp [Int.pow_succ, Int.mul_emod, ih]

/-- The integer affine endpoint equation forces all prescribed branches. -/
theorem follows_iff_affine (d : Int) (hd : d % 2 = 1)
    (word : List Bool) (x y : Int) :
    Follows d word x y ↔
      (2 : Int) ^ word.length * y =
        (3 : Int) ^ oddCount word * x + d * wordNumerator word := by
  induction word generalizing x with
  | nil => simp [Follows, oddCount, wordNumerator, eq_comm]
  | cons bit rest ih =>
    cases bit
    · simp only [Follows, Bool.false_eq_true, ite_false, List.length_cons,
        oddCount, Nat.zero_add, wordNumerator, Int.pow_succ, Int.zero_add]
      rw [ih]
      constructor
      · rintro ⟨hx, htail⟩
        have hstep : step d x = x / 2 := by simp [step, hx]
        rw [hstep] at htail
        have hdouble : x / 2 * 2 = x := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hx)
        grind
      · intro heq
        have hmod := congrArg (fun z : Int => z % 2) heq
        simp [Int.mul_emod, Int.add_emod, three_pow_mod_two] at hmod
        have hx : x % 2 = 0 := by omega
        refine ⟨hx, ?_⟩
        have hstep : step d x = x / 2 := by simp [step, hx]
        rw [hstep]
        have hdouble : x / 2 * 2 = x := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hx)
        grind
    · simp only [Follows, ite_true, List.length_cons, oddCount,
        wordNumerator, Int.pow_succ]
      rw [ih]
      have hpow : (3 : Int) ^ (1 + oddCount rest) =
          3 * (3 : Int) ^ oddCount rest := by rw [Int.pow_add]; simp
      rw [hpow]
      constructor
      · rintro ⟨hx, htail⟩
        have hstep : step d x = (3 * x + d) / 2 := by simp [step, hx]
        rw [hstep] at htail
        have heven : (3 * x + d) % 2 = 0 := by omega
        have hdouble : (3 * x + d) / 2 * 2 = 3 * x + d :=
          Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero heven)
        grind
      · intro heq
        have hmod := congrArg (fun z : Int => z % 2) heq
        simp [Int.mul_emod, Int.add_emod, three_pow_mod_two, hd] at hmod
        have hx : x % 2 = 1 := by omega
        refine ⟨hx, ?_⟩
        have hstep : step d x = (3 * x + d) / 2 := by simp [step, hx]
        rw [hstep]
        have heven : (3 * x + d) % 2 = 0 := by omega
        have hdouble : (3 * x + d) / 2 * 2 = 3 * x + d :=
          Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero heven)
        grind

def wordDenominator (word : List Bool) : Int :=
  (2 : Int) ^ word.length - (3 : Int) ^ oddCount word

theorem closed_iff_equation (d : Int) (hd : d % 2 = 1)
    (word : List Bool) (x : Int) :
    Follows d word x x ↔ wordDenominator word * x = d * wordNumerator word := by
  rw [follows_iff_affine d hd]
  unfold wordDenominator
  constructor <;> intro h <;> grind

theorem exists_closed_iff_divides (d : Int) (hd : d % 2 = 1)
    (word : List Bool) :
    (∃ x : Int, Follows d word x x) ↔ wordDenominator word ∣ d * wordNumerator word := by
  simp only [closed_iff_equation d hd, Int.dvd_def]
  constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, hx.symm⟩

/-- Nonempty binary words have odd, hence nonzero, cycle denominators. -/
theorem word_denominator_ne_zero (word : List Bool) (hw : word ≠ []) :
    wordDenominator word ≠ 0 := by
  cases word with
  | nil => contradiction
  | cons bit rest =>
    intro heq
    have hmod := congrArg (fun z : Int => z % 2) heq
    simp [wordDenominator, Int.pow_succ, Int.sub_emod,
      three_pow_mod_two] at hmod

/-- P004's quotient criterion with a gcd certificate in place of Bézout data. -/
theorem exact_quotient_criterion_coprime (M N c D R A d : Int)
    (hid : M * N - c * D = R * A)
    (hD : D ≠ 0) (hM : M ≠ 0) (hcoprime : Int.gcd D A = 1) :
    D ∣ d * N ↔ D ∣ d * R ∧ M ∣ d * c + (d * R / D) * A := by
  constructor
  · rintro ⟨q, hq⟩
    have hdiv := necessary_divisibility_coprime M N c D R A d q hid
      (by grind) hcoprime
    refine ⟨hdiv, q, ?_⟩
    have hquot := Int.ediv_mul_cancel hdiv
    have hcancel : D * (d * c + (d * R / D) * A) = D * (M * q) := by grind
    exact Int.eq_of_mul_eq_mul_left hD hcancel
  · rintro ⟨hdiv, q, hq⟩
    refine ⟨q, ?_⟩
    have hquot := Int.ediv_mul_cancel hdiv
    have hcancel : M * (d * N) = M * (D * q) := by grind
    exact Int.eq_of_mul_eq_mul_left hM hcancel

theorem pumped_word_nonempty (block tail : List Bool) (r : Nat)
    (hb : block ≠ []) (hr : 0 < r) : repeatWord block r ++ tail ≠ [] := by
  intro heq
  have hlen : (repeatWord block r ++ tail).length = 0 := by rw [heq]; rfl
  rw [List.length_append, repeated_word_length] at hlen
  have hbpos : 0 < block.length := by cases block <;> simp_all
  have hprod := Nat.mul_pos hbpos hr
  omega

/-- The two arithmetic conditions, with all constants computed from the words. -/
def FixedBlockCondition (block tail : List Bool) (r : Nat) (d : Int) : Prop :=
  let a := (2 : Int) ^ block.length
  let b := (3 : Int) ^ oddCount block
  let c := wordNumerator block
  let e := (2 : Int) ^ tail.length
  let f := (3 : Int) ^ oddCount tail
  let g := wordNumerator tail
  let D := denominator a b e f r
  let K := d * obstruction a b c e f g
  D ∣ K ∧ (a - b) ∣ d * c + (K / D) * a ^ r

instance (block tail : List Bool) (r : Nat) (d : Int) :
    Decidable (FixedBlockCondition block tail r d) := by
  unfold FixedBlockCondition
  infer_instance

/-- Exact full-integrality criterion for actual words; no assumed certificates. -/
theorem pumped_integrality_iff (block tail : List Bool) (r : Nat) (d : Int)
    (hb : block ≠ []) (hr : 0 < r) :
    wordDenominator (repeatWord block r ++ tail) ∣
      d * wordNumerator (repeatWord block r ++ tail) ↔
      FixedBlockCondition block tail r d := by
  have hD := word_denominator_ne_zero (repeatWord block r ++ tail)
    (pumped_word_nonempty block tail r hb hr)
  unfold wordDenominator at hD ⊢
  rw [pumped_word_denominator] at hD ⊢
  rw [pumped_word_numerator]
  exact exact_quotient_criterion_coprime _ _ _ _ _ _ _
    (fixed_block_identity _ _ _ _ _ _ _)
    hD (word_denominator_ne_zero block hb) (pumped_denominator_coprime block tail r)

/-- Both divisibility conditions are equivalent to a closed prescribed orbit
of the actual shortcut map, for any signed odd offset. The cycle need not
be primitive, positive, or nontrivial. -/
theorem pumped_cycle_iff (block tail : List Bool) (r : Nat) (d : Int)
    (hb : block ≠ []) (hr : 0 < r) (hd : d % 2 = 1) :
    (∃ x : Int, Follows d (repeatWord block r ++ tail) x x) ↔
      FixedBlockCondition block tail r d := by
  rw [exists_closed_iff_divides d hd]
  exact pumped_integrality_iff block tail r d hb hr

/-- The exact quotient gives the actual starting point whenever the test passes. -/
theorem pumped_cycle_at_quotient (block tail : List Bool) (r : Nat) (d : Int)
    (hb : block ≠ []) (hr : 0 < r) (hd : d % 2 = 1)
    (htest : FixedBlockCondition block tail r d) :
    let word := repeatWord block r ++ tail
    let x := d * wordNumerator word / wordDenominator word
    Follows d word x x := by
  dsimp only
  rw [closed_iff_equation d hd]
  have hdiv := (pumped_integrality_iff block tail r d hb hr).mpr htest
  have hquot := Int.ediv_mul_cancel hdiv
  grind

/- Small exact controls, reusing known cycles to test the formal definitions. -/
theorem positive_control : Follows 1 [true, false] 1 1 := by decide
theorem negative_control : Follows 1 [true, true, false] (-5) (-5) := by decide
theorem alternate_offset_control : Follows 5 [false, false, true] 4 4 := by decide
theorem zero_control : Follows 1 [false] 0 0 := by decide
theorem empty_word_control : Follows 1 [] (-7) (-7) := by decide
theorem negative_offset_control : Follows (-1) [true] 1 1 := by decide

/-- The first factor alone does not imply full integrality, as in P004. -/
theorem residual_condition_control :
    (denominator 4 9 8 3 1 ∣ obstruction 4 9 5 8 3 4) ∧
      ¬ FixedBlockCondition [true, true] [false, false, true] 1 1 := by decide

/-- Dropping oddness of d invalidates the affine converse. -/
theorem even_offset_control :
    (2 : Int) ^ [true].length * (-2) =
      (3 : Int) ^ oddCount [true] * (-2) + 2 * wordNumerator [true] ∧
      ¬ Follows 2 [true] (-2) (-2) := by decide

#print axioms three_pow_mod_two
#print axioms follows_iff_affine
#print axioms closed_iff_equation
#print axioms exists_closed_iff_divides
#print axioms word_denominator_ne_zero
#print axioms exact_quotient_criterion_coprime
#print axioms pumped_word_nonempty
#print axioms pumped_integrality_iff
#print axioms pumped_cycle_iff
#print axioms pumped_cycle_at_quotient
#print axioms positive_control
#print axioms negative_control
#print axioms alternate_offset_control
#print axioms zero_control
#print axioms empty_word_control
#print axioms negative_offset_control
#print axioms residual_condition_control
#print axioms even_offset_control

end PossibilitiesP006
