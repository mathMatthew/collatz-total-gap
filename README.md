# Total logarithmic gap of positive Collatz cycles

This repository accompanies the paper, [A bound on the total logarithmic gap of positive Collatz cycles](paper/total-gap.pdf). The [Markdown manuscript](paper/total-gap.md) contains the same argument.

The paper assumes that every positive integer below 2^71 reaches 1. Under that assumption, it gives an upper bound of 0.023835 for the sum of the logarithmic gaps of all additional positive cycles.

## Contents

- [`paper/`](paper/) — the paper in PDF and Markdown.
- [`code/`](code/) — the Python calculation and its helper.
- [`lean/`](lean/) — the Lean proof and the modules it imports.
- [`proofs/`](proofs/) — notes on the occupation estimate used in the tail bound.

## Run the calculation

With Python 3.9 or later and NumPy installed, run:

```sh
python3 code/loop_cycle_mass.py
```

The program uses exact rational and integer arithmetic. It prints the finite charge bound `9601633043/137438953472`, the tail allowance `321/2097152`, and the resulting gap bound. It also runs additional checks from the research project. Run Python without `-O`, so its assertions remain enabled.

## Check the Lean proof

Install Lean using [elan](https://github.com/leanprover/elan). The included toolchain and dependency manifest specify Lean 4.35.0 and the Mathlib version. From the repository root, run:

```sh
lake exe cache get
lake build
```

The main theorems are in [`GapSum.lean`](lean/GapSum.lean). They assume the verification below 2^71 and a rational inequality for the finite recurrence. Native Lean and Python computed the same rational value; the Lean kernel has not evaluated that inequality. See the paper's verification section for the details.

To evaluate the finite recurrence with native Lean, first run `lake build`, then:

```sh
lean_bin=$(lake env sh -c 'unset -f lean; command -v lean')
leanc_bin=$(lake env sh -c 'unset -f leanc; command -v leanc')
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
"$lean_bin" --root=lean -o "$tmpdir/GapSumRecurrence.olean" -c "$tmpdir/GapSumRecurrence.c" lean/GapSumRecurrence.lean
"$leanc_bin" -O3 -fPIC -shared -DLEAN_EXPORTING -o "$tmpdir/libGapSumRecurrence.so" "$tmpdir/GapSumRecurrence.c"
LEAN_PATH="$tmpdir" "$lean_bin" --plugin="$tmpdir/libGapSumRecurrence.so" lean/CheckBound.lean
```

This prints a pair containing the fraction `9601633043/137438953472` and `true`. The evaluation uses Lean's compiler and runtime. The package does not include a runner for the earlier entry-by-entry comparison of the two implementations.

## The finer grid with the pairing (not in the paper)

[`PairedGapSum.lean`](lean/PairedGapSum.lean) proves a smaller bound, 5454447461/274877906944 (below 0.0198431643), under the same verification below 2^71. It is not part of the paper. Three things change in the finite recurrence:

- the grid has 512 points per doubling and reaches 2^32;
- there is no endpoint debit, so every layer has the same thickness;
- a start `a` is not paid for directly when its shell length is at least 72 and its parity word begins with between 4 and 38 odd steps followed by two halvings. The paths of `a` and `b = (3a - 1)/4` join, so `b` lies on no cycle, and `a` is paid for by `b`, whose tests stop two steps before its shell length. Every other start is paid for as before.

The recurrence is defined in [`PairedRecurrence.lean`](lean/PairedRecurrence.lean) and its rounding and capacity lemmas are in [`PairedRecurrenceSound.lean`](lean/PairedRecurrenceSound.lean). The main theorem is `paired_total_gap_bound`. As with the paper's theorem, it assumes one rational inequality for the finite recurrence, `Paired.recurrenceBound ≤ 16321268271/274877906944`. Native Lean evaluates the recurrence to exactly that fraction; the Lean kernel has not evaluated it. The same fraction, and each of its 24 layer values, came first from an exact Python calculation (`scripts/total_gap_pairing_exact.py 512 32` in the research repository), which supplies only the number.

To evaluate the paired recurrence with native Lean, first run `lake build`, then run the commands below. They take about 13 minutes and 1.2 GB. Roughly half of that time is the paper's own recurrence: the paired recurrence uses helper definitions from `GapSumRecurrence.lean`, and loading that compiled module evaluates its constants again, the paper's bound included. The result of that part is not used here.

```sh
lean_bin=$(lake env sh -c 'unset -f lean; command -v lean')
leanc_bin=$(lake env sh -c 'unset -f leanc; command -v leanc')
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
"$lean_bin" --root=lean -o "$tmpdir/GapSumRecurrence.olean" -c "$tmpdir/GapSumRecurrence.c" lean/GapSumRecurrence.lean
"$leanc_bin" -O3 -fPIC -shared -DLEAN_EXPORTING -o "$tmpdir/libGapSumRecurrence.so" "$tmpdir/GapSumRecurrence.c"
LEAN_PATH="$tmpdir" "$lean_bin" --root=lean -o "$tmpdir/PairedRecurrence.olean" -c "$tmpdir/PairedRecurrence.c" lean/PairedRecurrence.lean
"$leanc_bin" -O3 -fPIC -shared -DLEAN_EXPORTING -o "$tmpdir/libPairedRecurrence.so" "$tmpdir/PairedRecurrence.c"
LEAN_PATH="$tmpdir" "$lean_bin" --plugin="$tmpdir/libGapSumRecurrence.so" --plugin="$tmpdir/libPairedRecurrence.so" lean/CheckPairedBound.lean
```

This prints the 24 layer numerators (each over 2^39), then a pair containing the fraction `16321268271/274877906944` and `true`.
