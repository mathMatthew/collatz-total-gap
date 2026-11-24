import Std

/-! Exact finite arithmetic for section 3 of the total-gap bound.
The numerical counterpart is `scripts/combined/loop_cycle_mass.py`. -/
namespace CollatzGapSum.Recurrence

abbrev floor : Nat := 2^71
abbrev horizon : Nat := 525
abbrev scale : Nat := 2^38
abbrev layerCount : Nat := 24
abbrev gridSize : Nat := 2432
abbrev Residue := Fin 6
abbrev Column := Fin 58
abbrev GridIndex := Fin (gridSize + 1)

def residue (r : Residue) : Nat := r.val + 1 + r.val / 2

def active (r : Nat) : Bool := r % 9 == 2 || r % 9 == 8

def residueAfter (r : Residue) (odd : Bool) : Residue :=
  let z := ((if odd then 3 * residue r + 1 else residue r) * 5) % 9
  ⟨min 5 (z - (z/3 + 1)), by omega⟩

def potential (r : Residue) : Rat := if active (residue r) then 12 else 447/64

def slack : Rat := (525 : Rat) / (3 * (floor : Rat))
def layerEdge (j : Nat) : Rat := (321/64 : Rat) * (j : Rat) / (layerCount : Rat)
def debit : Rat := 1/64

def advance (odd : Bool) (v : Rat) : Rat :=
  if odd then 3 * (v + 1) / 2 else v / 2

def roundUp (v : Rat) : Nat := v.ceil.toNat

def gridCoord (i : Nat) : Nat :=
  if i < 256 then i else (128 + (i - 256) % 128) * 2^(1 + (i - 256) / 128)

def grid : Array Nat := Array.ofFn (fun i : Fin gridSize => gridCoord i.val)

def gridValue (i : GridIndex) : Rat := (gridCoord i.val : Rat) / 256

def index (r : Residue) (v : Rat) : GridIndex :=
  if v < potential r * (1 - slack) then 0 else
    let k := grid.findIdx (· ≥ roundUp (v * 256))
    ⟨k, Nat.lt_succ_of_le (by dsimp [k]; simpa [grid] using grid.findIdx_le_size)⟩

def gridAfter (r : Residue) (odd : Bool) (g : GridIndex) : GridIndex :=
  if g.val = 0 ∨ g.val = gridSize then g
  else index (residueAfter r odd) (advance odd (gridValue g))

def ref : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let s := ref m
    if 3^(s+1) ≤ (2:Nat)^(m+1) then s+1 else s

def columnAfter (shift : Nat) (c : Column) (odd : Bool) : Column :=
  if c.val = 57 then c else
    ⟨min 57 (c.val + odd.toNat - shift), by omega⟩

def represented (q : Nat) (c : Column) : Nat := q + c.val - 28

/-- The inverse search from the checker, visiting an inverse doubling or an
inverse odd edge. The second argument caps the number of odd edges. -/
def inverseGain : Nat → Nat → Nat → Rat
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | a + 1, d + 1, z =>
      max 1 (max (inverseGain a (d+1) (2*z) / 2)
        (if z % 3 = 2 then (3/2 : Rat) * inverseGain a d ((2*z-1)/3) else 0))

def gains6 : Vector Rat 729 := Vector.ofFn fun r => inverseGain 9 6 r.val
def gains2 : Vector Rat 9 := Vector.ofFn fun r => inverseGain 3 2 r.val

def gain6 (r : Nat) : Rat := gains6.get ⟨r % 729, Nat.mod_lt _ (by decide)⟩
def gain2 (r : Nat) : Rat := gains2.get ⟨r % 9, Nat.mod_lt _ (by decide)⟩

/-- The first length where the start filter is vacuous, as in Python. -/
abbrev startFree : Nat := 70

def phase (m : Nat) : Nat :=
  if m < startFree then m else startFree + (m - startFree) % 6

def digits (least : Nat) : List Nat := (List.range 27).map (· + 27) |>.filter (least ≤ ·)

/-- Exact fractional shell weight for one residue of the common binary representative. -/
def residueWeight (m least r : Nat) : Rat :=
  ((digits least).map fun b =>
    let res := (b * 2^m + r) % 729
    if active res && (m ≥ startFree || (((b:Rat)+1) * (2:Rat)^m > (floor : Rat) * gain6 res)) then
      1 / (b : Rat) else 0).sum

def shellWeight (m least : Nat) : Rat :=
  if least ≥ 54 ∨ 54 * (2:Rat)^m ≤ (floor : Rat) * (3/2) then 0 else
    ((List.range (if m ≥ startFree then 9 else 729)).map (residueWeight m least)).foldl max 0

def leastDigit (s : Nat) (r : Residue) : Nat :=
  max 27 (((floor : Rat) * gain2 (residue r) / (3:Rat)^s).floor).toNat

def thickness (j : Nat) (d : Rat) : Rat :=
  max 0 (layerEdge (j+1) - max (layerEdge j) d)

def debitAt (m s : Nat) : Rat := debit * (1 - slack) * ((2:Rat)^m / (3:Rat)^s)

def payment (weights : Nat → Nat → Rat) (j m q : Nat) (r : Residue) (c : Column) : Nat :=
  let s := represented q c
  let b := if c.val = 57 then 27 else leastDigit s r
  let d := if c.val = 57 then 0 else debitAt m s
  roundUp (thickness j d * weights (phase m) b * (scale : Rat))

abbrev Row := Vector Nat (gridSize + 1)
abbrev Table := Vector (Vector Row 58) 6
abbrev Edges := Vector (Vector GridIndex (gridSize + 1)) 6

def tableBits (odd : Bool) : Edges := Vector.ofFn (fun r =>
  Vector.ofFn (fun g => gridAfter r odd g))

def nextRow (values : Table) (shift : Nat) (r : Residue) (c : Column) (odd : Bool) : Row :=
  (values.get (residueAfter r odd)).get (columnAfter shift c odd)

def backward (evenEdges oddEdges : Edges) (weights : Nat → Nat → Rat)
    (j m : Nat) (values : Table) : Table :=
  let q := ref m
  let shift := ref (m+1) - q
  Vector.ofFn fun r =>
    let e := evenEdges.get r
    let o := oddEdges.get r
    Vector.ofFn fun c =>
      let p := payment weights j m q r c
      let even := nextRow values shift r c false
      let odd := nextRow values shift r c true
      Vector.ofFn fun g =>
        (even.get (e.get g) + odd.get (o.get g) + 1) / 2 +
          if g.val = 0 then 0 else p

def table (evenEdges oddEdges : Edges) (weights : Nat → Nat → Rat) (j : Nat) : Nat → Table
  | 0 => Vector.replicate 6 (Vector.replicate 58 (Vector.replicate (gridSize + 1) 0))
  | n + 1 => backward evenEdges oddEdges weights j (horizon - n) (table evenEdges oddEdges weights j n)

def weightTable : Vector (Vector Rat 28) 76 :=
  Vector.ofFn fun m => Vector.ofFn fun b => shellWeight m (b.val + 27)

def weights (data : Vector (Vector Rat 28) 76) (m b : Nat) : Rat :=
  if hm : m < 76 then
    if hb : b - 27 < 28 then (data.get ⟨m, hm⟩).get ⟨b - 27, hb⟩ else 0
  else 0

def topResidue : Residue := 5

def firstIndex (j : Nat) : GridIndex :=
  index topResidue (advance true (12 - layerEdge j))

def firstColumn : Column := ⟨29 - ref 1, by decide⟩

def layerNumerator (evenEdges oddEdges : Edges) (cache : Vector (Vector Rat 28) 76) (j : Nat) : Nat :=
  (((table evenEdges oddEdges (weights cache) j horizon).get topResidue).get firstColumn).get
    (firstIndex j)

def recurrenceNumerator : Nat :=
  let evenEdges := tableBits false
  let oddEdges := tableBits true
  let cache := weightTable
  ((List.range layerCount).map (layerNumerator evenEdges oddEdges cache)).sum

/-- Sum of the rounded layer expectations including the forced first odd bit. -/
def recurrenceBound : Rat := (recurrenceNumerator : Rat) / (2 * (scale : Rat))

end CollatzGapSum.Recurrence
