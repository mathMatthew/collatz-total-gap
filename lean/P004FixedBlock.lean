import Std

/-!
Fixed-block insertion algebra for Collatz possibilities P004.

This file proves an all-length numerator identity, a divisibility obstruction,
and an exact integer criterion. The final specialization connects the identity
to actual chronological binary words. It also proves persistence after a strict
signed cutoff is reached, but not that such a cutoff is eventually reached. Rotation invariance, actual
branch realization, primitive-period classification and the Collatz conjecture
are not formalized here.
-/

namespace PossibilitiesP004

/-- Numerator for r repetitions of a fixed block with factors a,b and numerator c. -/
def repeatedNumerator (a b c : Int) : Nat → Int
  | 0 => 0
  | r + 1 => b * repeatedNumerator a b c r + a ^ r * c

def fullNumerator (a b c f g : Int) (r : Nat) : Int :=
  f * repeatedNumerator a b c r + a ^ r * g

def denominator (a b e f : Int) (r : Nat) : Int :=
  e * a ^ r - f * b ^ r

def obstruction (a b c e f g : Int) : Int :=
  (a - b) * g - (e - f) * c

theorem repeated_numerator_identity (a b c : Int) (r : Nat) :
    (a - b) * repeatedNumerator a b c r = c * (a ^ r - b ^ r) := by
  induction r with
  | zero => simp [repeatedNumerator]
  | succ r ih =>
    simp only [repeatedNumerator, Int.pow_succ]
    grind

theorem fixed_block_identity (a b c e f g : Int) (r : Nat) :
    (a - b) * fullNumerator a b c f g r - c * denominator a b e f r =
      obstruction a b c e f g * a ^ r := by
  have h := repeated_numerator_identity a b c r
  unfold fullNumerator denominator obstruction
  grind

/-- The dominant term recurrence, valid for arbitrary integer parameters. -/
theorem dominant_denominator_step (L m E F : Int) (r : Nat) :
    denominator L m E F (r + 1) =
      L * denominator L m E F r + F * (L - m) * m ^ r := by
  simp only [denominator, Int.pow_succ]
  grind

/-- Once the difference is positive, the dominant-base recurrence increases it. -/
theorem dominant_denominator_strict_growth (L m E F : Int) (r : Nat)
    (hL : 1 < L) (hm : 0 < m) (hdom : m < L) (hF : 0 < F)
    (hpositive : 0 < denominator L m E F r) :
    denominator L m E F r < denominator L m E F (r + 1) := by
  have hfirst : 0 < (L - 1) * denominator L m E F r :=
    Int.mul_pos (by omega) hpositive
  have hsecond : 0 < F * (L - m) * m ^ r :=
    Int.mul_pos (Int.mul_pos hF (by omega)) (Int.pow_pos hm)
  have hdifference : denominator L m E F (r + 1) - denominator L m E F r =
      (L - 1) * denominator L m E F r + F * (L - m) * m ^ r := by
    rw [dominant_denominator_step]
    grind
  omega

/-- A strict nonnegative cutoff remains valid at every subsequent exponent.
This theorem does not assert existence of the initial cutoff exponent r. -/
theorem dominant_cutoff_persists (L m E F C : Int) (r n : Nat)
    (hL : 1 < L) (hm : 0 < m) (hdom : m < L) (hF : 0 < F)
    (hC : 0 ≤ C) (hcut : C < denominator L m E F r) :
    C < denominator L m E F (r + n) := by
  induction n with
  | zero => simpa using hcut
  | succ n ih =>
    have hgrow := dominant_denominator_strict_growth L m E F (r + n)
      hL hm hdom hF (by omega)
    exact Int.lt_trans ih hgrow

/-- For the other sign, exchange the dominant and subordinate terms. -/
theorem swapped_denominator (a b e f : Int) (r : Nat) :
    denominator b a f e r = - denominator a b e f r := by
  unfold denominator
  grind

/-- Abstract arithmetic consumer. The Bézout identity is an explicit hypothesis. -/
theorem necessary_divisibility (M N c D R A d q u v : Int)
    (hid : M * N - c * D = R * A)
    (hcycle : d * N = q * D)
    (hbezout : u * D + v * A = 1) : D ∣ d * R := by
  refine ⟨u * d * R + v * (M * q - c * d), ?_⟩
  grind

/-- The same obstruction using a gcd certificate rather than Bézout coefficients. -/
theorem necessary_divisibility_coprime (M N c D R A d q : Int)
    (hid : M * N - c * D = R * A)
    (hcycle : d * N = q * D)
    (hcoprime : Int.gcd D A = 1) : D ∣ d * R := by
  have hproduct : D ∣ A * (d * R) := by
    refine ⟨M * q - c * d, ?_⟩
    grind
  have hcancel := Int.dvd_gcd_mul_iff_dvd_mul.mpr hproduct
  simpa [hcoprime] using hcancel

/-- Division-free exact criterion; K is the quotient of dR by D. -/
theorem exact_witness_criterion (M N c D R A d u v : Int)
    (hid : M * N - c * D = R * A)
    (hD : D ≠ 0) (hM : M ≠ 0)
    (hbezout : u * D + v * A = 1) :
    D ∣ d * N ↔ ∃ K : Int, d * R = D * K ∧ M ∣ d * c + K * A := by
  constructor
  · rintro ⟨q, hq⟩
    have hn := necessary_divisibility M N c D R A d q u v hid
      (by grind) hbezout
    obtain ⟨K, hK⟩ := hn
    refine ⟨K, hK, q, ?_⟩
    have hcancel : D * (d * c + K * A) = D * (M * q) := by grind
    exact Int.eq_of_mul_eq_mul_left hD hcancel
  · rintro ⟨K, hK, q, hq⟩
    refine ⟨q, ?_⟩
    have hcancel : M * (d * N) = M * (D * q) := by grind
    exact Int.eq_of_mul_eq_mul_left hM hcancel

/-- Exact criterion with Euclidean integer division, guarded by divisibility. -/
theorem exact_quotient_criterion (M N c D R A d u v : Int)
    (hid : M * N - c * D = R * A)
    (hD : D ≠ 0) (hM : M ≠ 0)
    (hbezout : u * D + v * A = 1) :
    D ∣ d * N ↔ D ∣ d * R ∧ M ∣ d * c + (d * R / D) * A := by
  rw [exact_witness_criterion M N c D R A d u v hid hD hM hbezout]
  constructor
  · rintro ⟨K, hK, hMdiv⟩
    refine ⟨⟨K, hK⟩, ?_⟩
    have hquot : d * R / D = K := by
      rw [hK]
      exact Int.mul_ediv_cancel_left K hD
    simpa [hquot] using hMdiv
  · rintro ⟨hdiv, hMdiv⟩
    refine ⟨d * R / D, ?_, hMdiv⟩
    have hquot := Int.ediv_mul_cancel hdiv
    grind

/-- Number of odd letters in a chronological parity word. -/
def oddCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + oddCount bs

/-- Chronological cusenbar numerator: a leading odd step contributes
3^(number of later odd steps), and every later position is shifted by one. -/
def wordNumerator : List Bool → Int
  | [] => 0
  | b :: bs => (if b then (3 : Int) ^ oddCount bs else 0) + 2 * wordNumerator bs

theorem oddCount_append (u v : List Bool) :
    oddCount (u ++ v) = oddCount u + oddCount v := by
  induction u with
  | nil => simp [oddCount]
  | cons bit u ih => simp [oddCount, ih, Nat.add_assoc]

theorem word_numerator_append (u v : List Bool) :
    wordNumerator (u ++ v) = (3 : Int) ^ oddCount v * wordNumerator u +
      (2 : Int) ^ u.length * wordNumerator v := by
  induction u with
  | nil => simp [wordNumerator]
  | cons bit u ih =>
    cases bit <;>
      simp only [List.cons_append, wordNumerator, Bool.false_eq_true,
        ite_false, ite_true, oddCount_append, List.length_cons, Int.pow_succ,
        Int.pow_add] <;> rw [ih] <;> grind

/-- This agrees with the usual chronological update: an even letter leaves
C alone, and an odd letter replaces C by 3C + 2^(previous length). -/
theorem word_numerator_append_bit (word : List Bool) (bit : Bool) :
    wordNumerator (word ++ [bit]) =
      if bit then 3 * wordNumerator word + (2 : Int) ^ word.length
      else wordNumerator word := by
  rw [word_numerator_append]
  cases bit <;> simp [wordNumerator, oddCount]

/-- Append the fixed block once at each successor. -/
def repeatWord (block : List Bool) : Nat → List Bool
  | 0 => []
  | r + 1 => repeatWord block r ++ block

theorem repeated_word_length (block : List Bool) (r : Nat) :
    (repeatWord block r).length = block.length * r := by
  induction r with
  | zero => simp [repeatWord]
  | succ r ih => simp [repeatWord, ih, Nat.mul_succ]

theorem repeated_word_odd_count (block : List Bool) (r : Nat) :
    oddCount (repeatWord block r) = oddCount block * r := by
  induction r with
  | zero => simp [repeatWord, oddCount]
  | succ r ih => simp [repeatWord, oddCount_append, ih, Nat.mul_succ]

theorem repeated_word_numerator (block : List Bool) (r : Nat) :
    wordNumerator (repeatWord block r) =
      repeatedNumerator ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
        (wordNumerator block) r := by
  induction r with
  | zero => simp [repeatWord, wordNumerator, repeatedNumerator]
  | succ r ih =>
    simp only [repeatWord, word_numerator_append, repeatedNumerator,
      repeated_word_length, Int.pow_mul, ih]

theorem pumped_word_numerator (block tail : List Bool) (r : Nat) :
    wordNumerator (repeatWord block r ++ tail) =
      fullNumerator ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
        (wordNumerator block) ((3 : Int) ^ oddCount tail) (wordNumerator tail) r := by
  simp only [word_numerator_append, repeated_word_numerator,
    repeated_word_length, Int.pow_mul, fullNumerator]

/-- The full denominator is the ordinary power-of-two minus power-of-three
cycle denominator of the actual concatenated word. -/
theorem pumped_word_denominator (block tail : List Bool) (r : Nat) :
    (2 : Int) ^ (repeatWord block r ++ tail).length -
      (3 : Int) ^ oddCount (repeatWord block r ++ tail) =
      denominator ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
        ((2 : Int) ^ tail.length) ((3 : Int) ^ oddCount tail) r := by
  simp only [List.length_append, oddCount_append, repeated_word_length,
    repeated_word_odd_count, Int.pow_add, Int.pow_mul, denominator]
  grind

/-- The eliminated factor is coprime to the complete denominator for every
actual pair of words, including an empty tail and zero repetitions. -/
theorem pumped_denominator_coprime (block tail : List Bool) (r : Nat) :
    Int.gcd
      (denominator ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
        ((2 : Int) ^ tail.length) ((3 : Int) ^ oddCount tail) r)
      (((2 : Int) ^ block.length) ^ r) = 1 := by
  unfold denominator
  rw [Int.gcd_mul_right_sub_left]
  simp only [← Int.pow_mul, ← Int.pow_add]
  exact Int.pow_gcd_pow_of_gcd_eq_one (by decide : Int.gcd 3 2 = 1)

/-- Full integrality of an actual pumped word forces its entire cycle
denominator to divide a fixed integer dR, independent of r. -/
theorem pumped_word_necessary_divisibility (block tail : List Bool)
    (r : Nat) (d : Int)
    (hintegral :
      ((2 : Int) ^ (repeatWord block r ++ tail).length -
        (3 : Int) ^ oddCount (repeatWord block r ++ tail)) ∣
        d * wordNumerator (repeatWord block r ++ tail)) :
    (denominator ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
      ((2 : Int) ^ tail.length) ((3 : Int) ^ oddCount tail) r) ∣
      d * obstruction ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
        (wordNumerator block) ((2 : Int) ^ tail.length)
        ((3 : Int) ^ oddCount tail) (wordNumerator tail) := by
  rw [pumped_word_numerator, pumped_word_denominator] at hintegral
  obtain ⟨q, hq⟩ := hintegral
  apply necessary_divisibility_coprime
    (((2 : Int) ^ block.length) - ((3 : Int) ^ oddCount block))
    (fullNumerator ((2 : Int) ^ block.length) ((3 : Int) ^ oddCount block)
      (wordNumerator block) ((3 : Int) ^ oddCount tail) (wordNumerator tail) r)
    (wordNumerator block) _ _ (((2 : Int) ^ block.length) ^ r) d q
  · exact fixed_block_identity _ _ _ _ _ _ _
  · grind
  · exact pumped_denominator_coprime block tail r

#print axioms repeated_numerator_identity
#print axioms fixed_block_identity
#print axioms dominant_denominator_step
#print axioms dominant_denominator_strict_growth
#print axioms dominant_cutoff_persists
#print axioms swapped_denominator
#print axioms necessary_divisibility
#print axioms necessary_divisibility_coprime
#print axioms exact_witness_criterion
#print axioms exact_quotient_criterion
#print axioms word_numerator_append
#print axioms word_numerator_append_bit
#print axioms repeated_word_numerator
#print axioms pumped_word_numerator
#print axioms pumped_word_denominator
#print axioms pumped_denominator_coprime
#print axioms pumped_word_necessary_divisibility

end PossibilitiesP004
