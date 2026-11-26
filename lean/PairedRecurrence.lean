import GapSumRecurrence

/-! Exact finite arithmetic for the total-gap bound on the finer grid, with no
endpoint debit and with the pairing of a start `a` with `(3a - 1)/4`.

The grid has 512 points per doubling up to `2^32`. A tag records how the parity
word begins. The numerical counterpart is `total_gap_pairing_exact.py 512 32`
in the research repository. Because the endpoint debit is zero, every layer has
the same thickness, so one table serves all 24 layers; a layer only selects its
first grid index. -/
namespace CollatzGapSum.Paired

open CollatzGapSum.Recurrence (Residue Column residue residueAfter potential slack layerEdge
  advance roundUp ref columnAfter represented phase leastDigit weightTable weights topResidue
  firstColumn horizon scale layerCount)

abbrev gridSize : Nat := 17408
abbrev GridIndex := Fin (gridSize + 1)

def gridCoord (i : Nat) : Nat :=
  if i < 1024 then i else (512 + (i - 1024) % 512) * 2^(1 + (i - 1024) / 512)

def grid : Array Nat := Array.ofFn (fun i : Fin gridSize => gridCoord i.val)

def gridValue (i : GridIndex) : Rat := (gridCoord i.val : Rat) / 1024

def index (r : Residue) (v : Rat) : GridIndex :=
  if v < potential r * (1 - slack) then 0 else
    let target := roundUp (v * 1024)
    let k := grid.findIdx (· ≥ target)
    ⟨k, Nat.lt_succ_of_le (by dsimp [k]; simpa [grid] using grid.findIdx_le_size)⟩

def gridAfter (r : Residue) (odd : Bool) (g : GridIndex) : GridIndex :=
  if g.val = 0 ∨ g.val = gridSize then g
  else index (residueAfter r odd) (advance odd (gridValue g))

/-- How the parity word begins. 0: only odd steps so far. 1: odd steps, then one
halving. 2: between 4 and 38 odd steps, then two halvings (dropped at shell
lengths from 72). 3: between 2 and 38 odd steps, a halving, an odd step (this
includes the partners). 4: other. -/
abbrev Tag := Fin 5

/-- The tag of a word of length `m + 1` from the tag of its first `m` bits.
The first two tags are not continued to length 40 or more. -/
def tagAfter (m : Nat) (t : Tag) (odd : Bool) : Tag :=
  if t.val = 0 then (if m + 1 < 40 then (if odd then 0 else 1) else 4)
  else if t.val = 1 then (if odd then (if 3 ≤ m then 3 else 4) else (if 5 ≤ m then 2 else 4))
  else t

/-- Largest total of `1/d` over leading digits whose start is 8 or 26 modulo 27,
over the residues of the common low bits. -/
def partnered (m : Nat) : Rat :=
  ((List.range 27).map fun (r : Nat) =>
    (((List.range 27).map fun (i : Nat) => i + 27).map fun (d : Nat) =>
      if (d * 2^m + r) % 27 = 8 ∨ (d * 2^m + r) % 27 = 26 then 1 / (d : Rat) else 0).sum).foldl max 0

def partneredTable : Vector Rat 528 := Vector.ofFn fun m => partnered m.val

def partneredAt (data : Vector Rat 528) (m : Nat) : Rat :=
  if h : m < 528 then data.get ⟨m, h⟩ else 0

/-- Thickness of one layer. -/
def width : Rat := (321/64 : Rat) / (layerCount : Rat)

def payment (weights : Nat → Nat → Rat) (part : Nat → Rat) (t : Tag) (m q : Nat)
    (r : Residue) (c : Column) : Nat :=
  let s := represented q c
  let b := if c.val = 57 then 27 else leastDigit s r
  let full := weights (phase m) b
  let onTime :=
    if t.val = 2 ∧ 72 ≤ m then 0
    else if t.val = 3 ∧ 71 ≤ m then max (full - part m) 0
    else full
  let early :=
    if t.val = 3 ∧ 71 ≤ m + 2 ∧ m + 2 ≤ horizon then roundUp (width * part (m + 2) * (scale : Rat))
    else 0
  roundUp (width * onTime * (scale : Rat)) + early

abbrev Row := Vector Nat (gridSize + 1)
abbrev Table := Vector (Vector Row 58) 6
abbrev Tables := Vector Table 5
abbrev Edges := Vector (Vector GridIndex (gridSize + 1)) 6

def tableBits (odd : Bool) : Edges := Vector.ofFn (fun r =>
  Vector.ofFn (fun g => gridAfter r odd g))

def zeroTable : Table :=
  Vector.replicate 6 (Vector.replicate 58 (Vector.replicate (gridSize + 1) 0))

def backward (evenEdges oddEdges : Edges) (weights : Nat → Nat → Rat) (part : Nat → Rat)
    (m : Nat) (values : Tables) : Tables :=
  let q := ref m
  let shift := ref (m+1) - q
  Vector.ofFn fun t : Tag =>
    if t.val < 2 ∧ 40 ≤ m then zeroTable else
    let evenTable := values.get (tagAfter m t false)
    let oddTable := values.get (tagAfter m t true)
    Vector.ofFn fun r =>
      let e := evenEdges.get r
      let o := oddEdges.get r
      Vector.ofFn fun c =>
        let p := payment weights part t m q r c
        let even := (evenTable.get (residueAfter r false)).get (columnAfter shift c false)
        let odd := (oddTable.get (residueAfter r true)).get (columnAfter shift c true)
        Vector.ofFn fun g =>
          (even.get (e.get g) + odd.get (o.get g) + 1) / 2 +
            if g.val = 0 then 0 else p

def table (evenEdges oddEdges : Edges) (weights : Nat → Nat → Rat) (part : Nat → Rat) :
    Nat → Tables
  | 0 => Vector.replicate 5 zeroTable
  | n + 1 => backward evenEdges oddEdges weights part (horizon - n)
      (table evenEdges oddEdges weights part n)

def firstIndex (j : Nat) : GridIndex :=
  index topResidue (advance true (12 - layerEdge j))

def firstTag : Tag := 0

def layerNumerator (final : Tables) (j : Nat) : Nat :=
  (((final.get firstTag).get topResidue).get firstColumn).get (firstIndex j)

def finalTable : Tables :=
  table (tableBits false) (tableBits true) (weights weightTable) (partneredAt partneredTable) horizon

def layerNumerators : List Nat :=
  let final := finalTable
  (List.range layerCount).map (layerNumerator final)

def recurrenceNumerator : Nat := layerNumerators.sum

/-- Sum of the rounded layer expectations including the forced first odd bit. -/
def recurrenceBound : Rat := (recurrenceNumerator : Rat) / (2 * (scale : Rat))

end CollatzGapSum.Paired
