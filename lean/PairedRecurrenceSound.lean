import PairedRecurrence
import GapSumRecurrenceSound

/-! Bounds for the finer grid, the partnered digits and the tagged backward recurrence. -/
namespace CollatzGapSum.Paired

open CollatzGapSum.Recurrence (Residue Column residue residueAfter potential slack layerEdge
  advance roundUp ref columnAfter represented phase leastDigit weightTable weights topResidue
  firstColumn horizon scale layerCount le_roundUp threshold_pos vectorGet_ofFn)
open Finset

set_option maxRecDepth 4096

/-- An ordinary live grid cell is an upper bound on the unrounded value.
The last index denotes overflow and has no finite upper bound. -/
def GridCovers (g : GridIndex) (v : ℝ) : Prop :=
  g.val ≠ 0 ∧ (g.val = gridSize ∨ v ≤ (gridValue g : ℝ))

theorem index_covers (r : Residue) (v : ℚ)
    (h : potential r * (1-slack) ≤ v) : GridCovers (index r v) (v : ℝ) := by
  unfold index
  rw [ite_eq_right (not_lt.mpr h)]
  let k := grid.findIdx (fun n => decide (n ≥ roundUp (v*1024)))
  have hsize : grid.size = gridSize := by simp [grid]
  have hk : k ≤ gridSize := by rw [← hsize]; exact Array.findIdx_le_size
  have hpos : 0 < v := (threshold_pos r).trans_le h
  have found (hk' : k < gridSize) : v ≤ (gridValue ⟨k, by omega⟩ : ℚ) := by
    have hlt : grid.findIdx (fun n => decide (n ≥ roundUp (v*1024))) < grid.size := by
      rw [hsize]
      exact hk'
    have hs := Array.findIdx_getElem (w := hlt)
    have hs' : roundUp (v*1024) ≤ gridCoord k := by
      dsimp only [k]
      simpa only [grid, Array.getElem_ofFn, decide_eq_true_eq] using hs
    have hcast : (roundUp (v*1024) : ℚ) ≤ (gridCoord k : ℚ) := by exact_mod_cast hs'
    exact (le_div_iff₀ (by norm_num : (0:ℚ)<1024)).mpr ((le_roundUp _).trans hcast)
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

theorem partnered_nonneg (m : ℕ) : 0 ≤ partnered m := fold_max_nonneg _ le_rfl

/-- Leading digits whose starts share their low bits and are 8 or 26 modulo 27. -/
theorem partnered_capacity (m a : ℕ) (S : Finset ℕ)
    (h : ∀ d ∈ S, 27 ≤ d ∧ d < 54 ∧ ((d * 2^m + a) % 27 = 8 ∨ (d * 2^m + a) % 27 = 26)) :
    (∑ d ∈ S, 1 / (d:ℚ)) ≤ partnered m := by
  let r := a % 27
  let term : ℕ → ℚ := fun d =>
    if (d * 2^m + r) % 27 = 8 ∨ (d * 2^m + r) % 27 = 26 then 1 / (d : ℚ) else 0
  let digits : List ℕ := (List.range 27).map fun (i : ℕ) => i + 27
  have hnodup : digits.Nodup :=
    (List.nodup_range (n := 27)).map (by intro x y e; change x + 27 = y + 27 at e; omega)
  have hmem (d : ℕ) : d ∈ digits ↔ 27 ≤ d ∧ d < 54 := by
    simp only [digits, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hd
      exact ⟨d - 27, by omega, by omega⟩
  have hsum : (∑ d ∈ S, 1 / (d:ℚ)) ≤ (digits.map term).sum := by
    rw [← List.sum_toFinset _ hnodup]
    calc
      _ = ∑ d ∈ S, term d := by
        apply sum_congr rfl
        intro d hd
        have hc := (h d hd).2.2
        have e : (d * 2^m + r) % 27 = (d * 2^m + a) % 27 := Nat.add_mod_mod _ _ _
        simp only [term, e, ite_eq_left hc]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          exact List.mem_toFinset.mpr ((hmem d).mpr ⟨(h d hd).1, (h d hd).2.1⟩)
        · intro d _ _
          simp only [term]
          split <;> positivity
  apply hsum.trans
  unfold partnered
  apply le_fold_max_of_mem
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩

theorem partneredAt_eq (m : ℕ) (hm : m < 528) : partneredAt partneredTable m = partnered m := by
  unfold partneredAt partneredTable
  rw [dite_eq_left hm]
  simp only [vectorGet_ofFn]

def cell (n : ℕ) (t : Tag) (r : Residue) (c : Column) (g : GridIndex) : ℕ :=
  ((((table (tableBits false) (tableBits true) (weights weightTable) (partneredAt partneredTable)
    n).get t).get r).get c).get g

theorem cell_succ (n : ℕ) (t : Tag) (r : Residue) (c : Column) (g : GridIndex)
    (ht : ¬ (t.val < 2 ∧ 40 ≤ horizon - n)) :
    let m := horizon - n
    let shift := ref (m+1) - ref m
    cell (n+1) t r c g =
      (cell n (tagAfter m t false) (residueAfter r false) (columnAfter shift c false)
          (gridAfter r false g) +
       cell n (tagAfter m t true) (residueAfter r true) (columnAfter shift c true)
          (gridAfter r true g) + 1) / 2 +
        if g.val = 0 then 0 else
          payment (weights weightTable) (partneredAt partneredTable) t m (ref m) r c := by
  simp only [cell, table, backward, tableBits, vectorGet_ofFn, ite_eq_right ht]

theorem layerNumerator_eq (j : ℕ) :
    layerNumerator finalTable j = cell horizon firstTag topResidue firstColumn (firstIndex j) := rfl

end CollatzGapSum.Paired
