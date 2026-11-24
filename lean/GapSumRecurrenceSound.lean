import GapSumRecurrence
import Node_LongLap
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log

/-! Bounds for the inverse filters, upward rounding and backward recurrence. -/
namespace CollatzGapSum.Recurrence

open DivergenceVerification (step iterate iterate_add)
open Finset

set_option maxRecDepth 4096

@[simp] theorem vectorGet_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  exact Vector.getElem_ofFn i.isLt

def AncestorsAtFloor (x : ℕ) : Prop :=
  ∀ z, 0 < z → ∀ t, iterate t z = x → floor ≤ z

theorem ancestors_step_back {x z : ℕ} (hx : AncestorsAtFloor x) (h : step z = x) :
    AncestorsAtFloor z := by
  intro y hy t e
  exact hx y hy (t + 1) (by rw [iterate_add, e]; exact h)

private theorem even_preimage (z : ℕ) : step (2*z) = z := by
  unfold step
  rw [ite_eq_left (by omega)]
  omega

theorem odd_preimage {z : ℕ} (hz : z % 3 = 2) :
    0 < (2*z-1)/3 ∧ step ((2*z-1)/3) = z ∧
      3 * ((2*z-1)/3) + 1 = 2*z := by
  have ho : (2*z-1)/3 % 2 ≠ 0 := by omega
  have h := CombinedWindows.two_mul_step_odd ((2*z-1)/3) ho
  omega

private theorem inverseGain_shift (a d z k : ℕ) :
    inverseGain a d (z + k*3^d) = inverseGain a d z := by
  induction a generalizing d z k with
  | zero => rfl
  | succ a ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [inverseGain]
      have he : 2 * (z + k*3^(d+1)) = 2*z + (2*k)*3^(d+1) := by ring
      rw [he, ih (d+1)]
      have hv : z + k * 3^(d+1) = z + (k * 3^d) * 3 := by rw [pow_succ, mul_assoc]
      have hm : (z + k*3^(d+1)) % 3 = z % 3 := by rw [hv]; simp
      rw [hm]
      split
      · rename_i hz
        have hInv : (2*(z+k*3^(d+1))-1)/3 = (2*z-1)/3 + (2*k)*3^d := by
          rw [he, show 2 * k * 3^(d+1) = ((2*k)*3^d) * 3 by rw [pow_succ]; ring]
          rw [show 2*z + (2*k*3^d)*3 - 1 = (2*k*3^d)*3 + (2*z-1) by omega]
          rw [Nat.mul_comm (2*k*3^d), Nat.mul_add_div (by decide)]
          omega
        rw [he] at hInv
        rw [hInv, ih d]
      · rfl

private theorem inverseGain_mod (a d z : ℕ) :
    inverseGain a d (z % 3^d) = inverseGain a d z := by
  conv_rhs => rw [← Nat.mod_add_div z (3^d), Nat.mul_comm (3^d), inverseGain_shift]

theorem gain6_eq (z : ℕ) : gain6 z = inverseGain 9 6 z := by
  unfold gain6 gains6
  simp only [vectorGet_ofFn]
  exact inverseGain_mod 9 6 z

theorem gain2_eq (z : ℕ) : gain2 z = inverseGain 3 2 z := by
  unfold gain2 gains2
  simp only [vectorGet_ofFn]
  exact inverseGain_mod 3 2 z

private theorem inverseGain_le (a d z : ℕ) : inverseGain a d z ≤ (3/2 : ℚ)^d := by
  induction a generalizing d z with
  | zero => exact one_le_pow₀ (by norm_num)
  | succ a ih =>
    cases d with
    | zero => simp [inverseGain]
    | succ d =>
      rw [inverseGain, max_le_iff, max_le_iff]
      refine ⟨one_le_pow₀ (by norm_num), ?_, ?_⟩
      · have h := ih (d+1) (2*z)
        have hp : (0:ℚ) ≤ (3/2 : ℚ)^(d+1) := by positivity
        linarith
      · split
        · rw [pow_succ, mul_comm _ (3/2 : ℚ)]
          exact mul_le_mul_of_nonneg_left (ih _ _) (by norm_num)
        · positivity

theorem gain6_le (z : ℕ) : gain6 z ≤ (729/64 : ℚ) := by
  rw [gain6_eq]
  exact (inverseGain_le _ _ _).trans_eq (by norm_num)

private theorem inverse_odd_lower (a d z : ℕ) (hz : z % 3 = 2) :
    (3/2 : ℚ) * inverseGain a d ((2*z-1)/3) ≤ inverseGain (a+1) (d+1) z := by
  rw [inverseGain, ite_eq_left hz]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem gain6_max : gain6 728 = (729/64 : ℚ) := by
  apply le_antisymm (gain6_le _)
  rw [gain6_eq]
  have h₁ := inverse_odd_lower 8 5 728 (by decide)
  have h₂ := inverse_odd_lower 7 4 485 (by decide)
  have h₃ := inverse_odd_lower 6 3 323 (by decide)
  have h₄ := inverse_odd_lower 5 2 215 (by decide)
  have h₅ := inverse_odd_lower 4 1 143 (by decide)
  have h₆ := inverse_odd_lower 3 0 95 (by decide)
  change (3/2:ℚ) * inverseGain 8 5 485 ≤ _ at h₁
  change (3/2:ℚ) * inverseGain 7 4 323 ≤ _ at h₂
  change (3/2:ℚ) * inverseGain 6 3 215 ≤ _ at h₃
  change (3/2:ℚ) * inverseGain 5 2 143 ≤ _ at h₄
  change (3/2:ℚ) * inverseGain 4 1 95 ≤ _ at h₅
  change (3/2:ℚ) * 1 ≤ _ at h₆
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- At length 70 every initial residue clears the inverse floor. Length 69
does not clear it for the largest gain. -/
theorem startFree_exact :
    (∀ r, (floor:ℚ)*gain6 r ≤ 27*(2:ℚ)^startFree) ∧
    27*(2:ℚ)^(startFree-1) < (floor:ℚ)*gain6 728 := by
  constructor
  · intro r
    exact (mul_le_mul_of_nonneg_left (gain6_le r) (by positivity)).trans (by norm_num)
  · rw [gain6_max]
    norm_num

private theorem inverseGain_valid (a d z : ℕ) (hz : 0 < z) (hA : AncestorsAtFloor z) :
    (floor : ℚ) * inverseGain a d z ≤ z := by
  have hzF : (floor : ℚ) ≤ z := by exact_mod_cast hA z hz 0 rfl
  induction a generalizing d z with
  | zero => simpa [inverseGain] using hzF
  | succ a ih =>
    cases d with
    | zero => simpa [inverseGain] using hzF
    | succ d =>
      rw [inverseGain, mul_max_of_nonneg _ _ (by positivity),
        mul_max_of_nonneg _ _ (by positivity), max_le_iff, max_le_iff, mul_one]
      refine ⟨hzF, ?_, ?_⟩
      · have h := ih (d+1) (2*z) (by omega)
          (ancestors_step_back hA (even_preimage z)) (by
            exact_mod_cast hA (2*z) (by omega) 1 (even_preimage z))
        push_cast at h
        linarith
      · split
        · rename_i hr
          obtain ⟨hpos, hstep, heq⟩ := odd_preimage hr
          have h := ih d ((2*z-1)/3) hpos (ancestors_step_back hA hstep) (by
            exact_mod_cast hA _ hpos 1 hstep)
          have e : (3:ℚ) * (((2*z-1)/3 : ℕ) : ℚ) + 1 = 2*z := by exact_mod_cast heq
          nlinarith
        · rw [mul_zero]
          positivity

theorem start_gain {z : ℕ} (hz : 0 < z) (hA : AncestorsAtFloor z) :
    (floor : ℚ) * gain6 z ≤ z := by rw [gain6_eq]; exact inverseGain_valid _ _ _ hz hA

theorem end_gain {z : ℕ} (hz : 0 < z) (hA : AncestorsAtFloor z) :
    (floor : ℚ) * gain2 z ≤ z := by rw [gain2_eq]; exact inverseGain_valid _ _ _ hz hA

theorem active_floor {x : ℕ} (ha : active x) (hA : AncestorsAtFloor x) :
    (floor : ℚ) * (3/2) < x := by
  unfold active at ha
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  have hx : x % 3 = 2 := by omega
  obtain ⟨hpos, hstep, heq⟩ := odd_preimage hx
  have h := hA _ hpos 1 hstep
  have h' : (floor : ℚ) ≤ (((2*x-1)/3 : ℕ) : ℚ) := by exact_mod_cast h
  have e : (3 : ℚ) * (((2*x-1)/3 : ℕ) : ℚ) + 1 = 2*x := by exact_mod_cast heq
  linarith

theorem residueAfter_spec (r : Residue) (odd : Bool) :
    residue (residueAfter r odd) = ((if odd then 3*residue r+1 else residue r)*5)%9 := by
  revert r odd
  decide

theorem step_residue {x : ℕ} {r : Residue} (hr : x % 9 = residue r) (odd : Bool)
    (ho : x % 2 = odd.toNat) :
    step x % 9 = residue (residueAfter r odd) := by
  rw [residueAfter_spec, ← hr]
  cases odd
  · have e := CombinedWindows.two_mul_step_even x ho
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have e := CombinedWindows.two_mul_step_odd x (by simpa using ho)
    simp only [ite_true]
    omega

theorem first_residue {x : ℕ} (hx : x % 2 = 1) (ha : active x) :
    step x % 9 = residue topResidue := by
  have e := CombinedWindows.two_mul_step_odd x (by omega)
  unfold active at ha
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  change step x % 9 = 8
  omega

theorem ref_step (m : ℕ) : ref m ≤ ref (m+1) ∧ ref (m+1) ≤ ref m + 1 := by
  rw [ref]
  split <;> omega

theorem ref_bounds (m : ℕ) : (3:ℕ)^ref m ≤ 2^m ∧ 2^m < (3:ℕ)^(ref m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [ref]
    split
    · rename_i h
      exact ⟨h, by rw [pow_succ (2:ℕ), pow_succ (3:ℕ) (ref m+1)]; omega⟩
    · rename_i h
      exact ⟨ih.1.trans (by rw [pow_succ]; omega), Nat.lt_of_not_ge h⟩

def ColumnCovers (m : ℕ) (c : Column) (s : ℕ) : Prop :=
  c.val = 57 ∨ s + 28 ≤ ref m + c.val

theorem first_column_covers : ColumnCovers 1 firstColumn 1 := by
  right
  decide

theorem column_next {m s : ℕ} {c : Column} (h : ColumnCovers m c s) (odd : Bool) :
    ColumnCovers (m+1) (columnAfter (ref (m+1) - ref m) c odd) (s + odd.toNat) := by
  have hr := (ref_step m).1
  unfold columnAfter ColumnCovers at *
  split
  · exact Or.inl ‹↑c = 57›
  · have hn : s + 28 ≤ ref m + c.val := h.resolve_left ‹↑c ≠ 57›
    dsimp only
    omega

theorem represented_ge {m s : ℕ} {c : Column} (h : ColumnCovers m c s) (hc : c.val ≠ 57) :
    s ≤ represented (ref m) c := by
  have := h.resolve_left hc
  unfold represented
  omega

theorem le_roundUp (v : ℚ) : v ≤ (roundUp v : ℚ) := by
  have h := Rat.le_ceil (x := v)
  have h' : v.ceil ≤ (v.ceil.toNat : ℤ) := Int.self_le_toNat _
  unfold roundUp
  exact h.trans (by exact_mod_cast h')

theorem gridCoord_strict (i : Fin 2431) : gridCoord i.val < gridCoord (i.val+1) := by
  let k := i.val
  change gridCoord k < gridCoord (k+1)
  rcases lt_trichotomy k 255 with hk | hk | hk
  · simp only [gridCoord, ite_eq_left (show k < 256 by omega),
      ite_eq_left (show k+1 < 256 by omega)]
    omega
  · rw [hk]
    decide
  · have h₀ : ¬ k < 256 := by omega
    have h₁ : ¬ k+1 < 256 := by omega
    simp only [gridCoord, ite_eq_right h₀, ite_eq_right h₁]
    by_cases h : (k-256)%128 = 127
    · have he : (k+1-256)%128 = 0 := by omega
      have hd : (k+1-256)/128 = (k-256)/128+1 := by omega
      rw [h, he, hd, ← Nat.add_assoc, pow_succ]
      have hp := Nat.two_pow_pos (1 + (k-256)/128)
      omega
    · have he : (k+1-256)%128 = (k-256)%128+1 := by omega
      have hd : (k+1-256)/128 = (k-256)/128 := by omega
      rw [he, hd]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- An ordinary live grid cell is an upper bound on the unrounded value.
The last index denotes overflow and has no finite upper bound. -/
def GridCovers (g : GridIndex) (v : ℝ) : Prop :=
  g.val ≠ 0 ∧ (g.val = gridSize ∨ v ≤ (gridValue g : ℝ))

theorem threshold_pos (r : Residue) : 0 < (potential r * (1-slack) : ℚ) := by
  unfold potential
  split <;> norm_num [slack]

theorem index_covers (r : Residue) (v : ℚ)
    (h : potential r * (1-slack) ≤ v) : GridCovers (index r v) (v : ℝ) := by
  unfold index
  rw [ite_eq_right (not_lt.mpr h)]
  let k := grid.findIdx (fun n => decide (n ≥ roundUp (v*256)))
  have hsize : grid.size = gridSize := by simp [grid]
  have hk : k ≤ gridSize := by rw [← hsize]; exact Array.findIdx_le_size
  have hpos : 0 < v := (threshold_pos r).trans_le h
  have found (hk' : k < gridSize) : v ≤ (gridValue ⟨k, by omega⟩ : ℚ) := by
    have hlt : grid.findIdx (fun n => decide (n ≥ roundUp (v*256))) < grid.size := by
      rw [hsize]
      exact hk'
    have hs := Array.findIdx_getElem (w := hlt)
    have hs' : roundUp (v*256) ≤ gridCoord k := by
      dsimp only [k]
      simpa only [grid, Array.getElem_ofFn, decide_eq_true_eq] using hs
    have hcast : (roundUp (v*256) : ℚ) ≤ (gridCoord k : ℚ) := by exact_mod_cast hs'
    exact (le_div_iff₀ (by norm_num : (0:ℚ)<256)).mpr ((le_roundUp _).trans hcast)
  change k ≠ 0 ∧ (k = gridSize ∨ (v:ℝ) ≤ (gridValue ⟨k, by omega⟩ : ℝ))
  have hn : k ≠ 0 := by
    intro he
    have hf := found (show k < gridSize by rw [he]; decide)
    have hz : gridValue ⟨k, Nat.lt_succ_of_le hk⟩ = 0 := by
      simp [gridValue, gridCoord, he]
    rw [hz] at hf
    exact (not_lt_of_ge hf) hpos
  exact ⟨hn, (eq_or_lt_of_le hk).imp_right fun hlt => by exact_mod_cast found hlt⟩

theorem grid_next {r : Residue} {g : GridIndex} {v w : ℝ} (odd : Bool) (hg : GridCovers g v)
    (hw : w = if odd then 3*(v+1)/2 else v/2)
    (ht : ((potential (residueAfter r odd) * (1-slack) : ℚ) : ℝ) ≤ w) :
    GridCovers (gridAfter r odd g) w := by
  obtain ⟨hn, ho | hg'⟩ := hg
  · rw [gridAfter, ite_eq_left (Or.inr ho)]
    exact ⟨hn, Or.inl ho⟩
  · by_cases ho : g.val = gridSize
    · rw [gridAfter, ite_eq_left (Or.inr ho)]
      exact ⟨hn, Or.inl ho⟩
    · rw [gridAfter, ite_eq_right (not_or.mpr ⟨hn,ho⟩)]
      have hm : w ≤ ((advance odd (gridValue g) : ℚ) : ℝ) := by
        rw [hw]
        cases odd <;> simp [advance] <;> linarith
      have hp : potential (residueAfter r odd) * (1-slack) ≤ advance odd (gridValue g) := by
        exact_mod_cast ht.trans hm
      obtain ⟨hh,hh'⟩ := index_covers _ _ hp
      exact ⟨hh, hh'.imp_right (hm.trans ·)⟩

theorem phase_lt (m : ℕ) : phase m < 76 := by
  unfold phase startFree
  split <;> omega

theorem phase_power (m : ℕ) : (2:ℕ)^m ≡ 2^(phase m) [MOD 9] := by
  by_cases hm : m < startFree
  · simp [phase, hm, Nat.ModEq.refl]
  · have he : m = phase m + 6*((m - startFree)/6) := by
      simp only [phase, ite_eq_right hm]
      omega
    conv_lhs => rw [he, pow_add, pow_mul]
    have h : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
    simpa only [one_pow, mul_one] using
      (Nat.ModEq.refl ((2:ℕ)^(phase m))).mul (h.pow ((m-startFree)/6))

private theorem digits_nodup (least : ℕ) : (digits least).Nodup := by
  unfold digits
  apply List.Nodup.filter
  exact (List.nodup_range (n := 27)).map (by intro a b h; change a+27=b+27 at h; omega)

private theorem mem_digits {b least : ℕ} :
    b ∈ digits least ↔ 27 ≤ b ∧ b < 54 ∧ least ≤ b := by
  unfold digits
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hl⟩
    omega
  · intro h
    exact ⟨⟨b-27, by omega, by omega⟩, h.2.2⟩

private theorem le_fold_max_of_mem {q : ℚ} (xs : List ℚ) (init : ℚ) (h : q ∈ xs) :
    q ≤ xs.foldl max init := by
  have hinit (l : List ℚ) (a : ℚ) : a ≤ l.foldl max a := by
    induction l generalizing a with
    | nil => exact le_rfl
    | cons x xs ih => exact (le_max_left _ _).trans (ih _)
  induction xs generalizing init with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hq
    · exact (le_max_right _ _).trans (hinit xs _)
    · exact ih _ hq

private theorem fold_max_nonneg (xs : List ℚ) {init : ℚ} (h : 0 ≤ init) :
    0 ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact h
  | cons x xs ih => exact ih (h.trans (le_max_left _ _))

theorem shellWeight_nonneg (m b : ℕ) : 0 ≤ shellWeight m b := by
  unfold shellWeight
  split
  · exact le_rfl
  · exact fold_max_nonneg _ le_rfl

theorem weights_eq (m b : ℕ) (hm : m < 76) (hb : 27 ≤ b) :
    weights weightTable m b = shellWeight m b := by
  unfold weights
  rw [dite_eq_left hm]
  by_cases h : b-27 < 28
  · simp only [dite_eq_left h, weightTable, vectorGet_ofFn]
    rw [Nat.sub_add_cancel hb]
  · rw [dite_eq_right h, shellWeight, ite_eq_left (Or.inl (by omega))]

private theorem residueWeight_ge {m least r : ℕ} (S : Finset ℕ)
    (h : ∀ b ∈ S, b ∈ digits least ∧
      active ((b*2^m+r)%729) ∧
      (startFree ≤ m ∨ (floor : ℚ) * gain6 ((b*2^m+r)%729) < ((b:ℚ)+1)*2^m)) :
    (∑ b ∈ S, 1 / (b : ℚ)) ≤ residueWeight m least r := by
  let term : ℕ → ℚ := fun b =>
    if active ((b*2^m+r)%729) &&
      (m ≥ startFree || ((b:ℚ)+1)*2^m > (floor:ℚ)*gain6 ((b*2^m+r)%729))
    then 1 / (b:ℚ) else 0
  change _ ≤ ((digits least).map term).sum
  rw [← List.sum_toFinset _ (digits_nodup least)]
  calc
    _ = ∑ b ∈ S, term b := by
      apply sum_congr rfl
      intro b hb
      obtain ⟨_, ha, hp⟩ := h _ hb
      unfold term
      have ht : ((active ((b*2^m+r)%729)) &&
        (m ≥ startFree || ((b:ℚ)+1)*2^m > (floor:ℚ)*gain6 ((b*2^m+r)%729))) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨ha, hp⟩
      rw [ite_eq_left ht]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        simpa using (h b hb).1
      · intro b _ _
        unfold term
        split <;> positivity

private theorem active_mod729 (x : ℕ) : active (x % 729) = active x := by
  unfold active
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 729)]

/-- Weight of the digits sharing a common parity representative.
The high-length rows retain only the two active classes and use period six. -/
theorem shell_capacity (m least r : ℕ) (S : Finset ℕ) (hl : 27 ≤ least)
    (h : ∀ b ∈ S, 27 ≤ b ∧ b < 54 ∧ least ≤ b ∧ active (b*2^m+r) ∧
      (floor : ℚ)*(3/2) < ((b:ℚ)+1)*2^m ∧
      (floor : ℚ)*gain6 (b*2^m+r) < ((b:ℚ)+1)*2^m) :
    (∑ b ∈ S, 1 / (b:ℚ)) ≤ weights weightTable (phase m) least := by
  rw [weights_eq _ _ (phase_lt m) hl]
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    exact shellWeight_nonneg ..
  obtain ⟨b₀, hb₀⟩ := hne
  have h54 : ¬ least ≥ 54 := by have := h b₀ hb₀; omega
  have hn : ¬ 54 * (2:ℚ)^(phase m) ≤ (floor : ℚ)*(3/2) := by
    by_cases hm : m < startFree
    · have hh := (h b₀ hb₀).2.2.2.2.1
      have h54' : ((b₀:ℚ)+1) ≤ 54 := by
        exact_mod_cast Nat.succ_le_of_lt (h b₀ hb₀).2.1
      rw [phase, ite_eq_left hm]
      exact not_le_of_gt (hh.trans_le (mul_le_mul_of_nonneg_right h54' (by positivity)))
    · have hph : 70 ≤ phase m := by simp [phase, hm]
      have hpow : (2:ℚ)^70 ≤ (2:ℚ)^(phase m) := pow_le_pow_right₀ (by norm_num) hph
      linarith [show (floor:ℚ)*(3/2) < 54*(2:ℚ)^70 by norm_num]
  rw [shellWeight, ite_eq_right (not_or.mpr ⟨h54, hn⟩)]
  let n := if phase m ≥ startFree then 9 else 729
  let i := r % n
  have hin : i ∈ List.range n := by
    apply List.mem_range.mpr
    apply Nat.mod_lt
    dsimp [n]
    split <;> decide
  apply (residueWeight_ge S (m := phase m) (least := least) (r := i) ?_).trans
    (le_fold_max_of_mem _ _ (List.mem_map.mpr ⟨i, hin, rfl⟩))
  intro b hb
  obtain ⟨h27, hb54, hleast, ha, hF, hg⟩ := h b hb
  refine ⟨mem_digits.mpr ⟨h27, hb54, hleast⟩, ?_, ?_⟩
  · rw [active_mod729]
    have hm : (b*2^(phase m)+i) ≡ b*2^m+r [MOD 9] := by
      apply ((phase_power m).symm.mul_left b).add
      have hdvd : 9 ∣ n := by dsimp [n]; split <;> decide
      exact (Nat.mod_mod_of_dvd _ hdvd)
    simpa only [active, show (b*2^(phase m)+i)%9 = (b*2^m+r)%9 from hm] using ha
  · by_cases hp : phase m ≥ startFree
    · exact Or.inl hp
    · have hm : m < startFree := by
        by_contra! ht
        apply hp
        simp [phase, not_lt.mpr ht]
      have e : phase m = m := by simp [phase, hm]
      have en : n = 729 := by simp [n, hp]
      have eg : gain6 ((b*2^(phase m)+i)%729) = gain6 (b*2^m+r) := by
        unfold gain6
        simp only [e, Nat.mod_mod]
        congr 2
        change (b*2^m+r%n)%729 = (b*2^m+r)%729
        rw [en, Nat.add_mod_mod]
      right
      rw [eg, e]
      exact hg

theorem leastDigit_le {b s : ℕ} {r : Residue} (h : 27 ≤ b)
    (he : (floor : ℚ) * gain2 (residue r) < ((b:ℚ)+1)*3^s) :
    leastDigit s r ≤ b := by
  unfold leastDigit
  refine max_le h ?_
  have hd := (div_lt_iff₀ (show 0 < (3:ℚ)^s by positivity)).2 he
  have hi : ⌊(floor:ℚ)*gain2 (residue r) / 3^s⌋ ≤ (b:ℤ) :=
    Int.floor_le_iff.mpr (by simpa using hd)
  exact (Int.toNat_le_toNat hi)

theorem debitAt_antitone (m : ℕ) {s t : ℕ} (h : s ≤ t) : debitAt m t ≤ debitAt m s := by
  unfold debitAt
  have h₁ : 0 ≤ debit*(1-slack) := by norm_num [debit, slack]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) h))
    h₁

theorem debitAt_nonneg (m s : ℕ) : 0 ≤ debitAt m s := by
  unfold debitAt
  have h : 0 ≤ debit*(1-slack) := by norm_num [debit, slack]
  positivity

theorem thickness_antitone (j : ℕ) {a b : ℚ} (h : a ≤ b) :
    thickness j b ≤ thickness j a :=
  max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl h) _)

theorem residue_lt (r : Residue) : residue r < 9 := by
  have := r.isLt
  unfold residue
  omega

def cell (j n : ℕ) (r : Residue) (c : Column) (g : GridIndex) : ℕ :=
  (((table (tableBits false) (tableBits true) (weights weightTable) j n).get r).get c).get g

theorem cell_succ (j n : ℕ) (r : Residue) (c : Column) (g : GridIndex) :
    let m := horizon - n
    let shift := ref (m+1) - ref m
    cell j (n+1) r c g =
      (cell j n (residueAfter r false) (columnAfter shift c false) (gridAfter r false g) +
       cell j n (residueAfter r true) (columnAfter shift c true) (gridAfter r true g) + 1) / 2 +
        if g.val = 0 then 0 else payment (weights weightTable) j m (ref m) r c := by
  simp only [cell, table, backward, nextRow, tableBits, vectorGet_ofFn]

theorem le_rounded_average (a b : ℕ) : ((a:ℝ)+b)/2 ≤ (((a+b+1)/2 : ℕ) : ℝ) := by
  have hn : a+b ≤ 2*((a+b+1)/2) := by omega
  have h : (a:ℝ)+b ≤ 2*(((a+b+1)/2 : ℕ) : ℝ) := by exact_mod_cast hn
  linarith

end CollatzGapSum.Recurrence
