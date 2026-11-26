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

## Second proof

A second Lean proof, [`lean/PairedGapSum.lean`](lean/PairedGapSum.lean), lowers the bound to 5454447461/274877906944 (below 0.0198431643) under the same assumption.

To evaluate its finite recurrence with native Lean (about 11 to 14 minutes and 1.3 GB), first run `lake build`, then:

```sh
lean_bin=$(lake env sh -c 'unset -f lean; command -v lean')
leanc_bin=$(lake env sh -c 'unset -f leanc; command -v leanc')
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
"$lean_bin" --root=lean -o "$tmpdir/GapSumRecurrence.olean" -c "$tmpdir/GapSumRecurrence.c" lean/GapSumRecurrence.lean
LEAN_PATH="$tmpdir" "$lean_bin" --root=lean -o "$tmpdir/PairedRecurrence.olean" -c "$tmpdir/PairedRecurrence.c" lean/PairedRecurrence.lean
"$leanc_bin" -O3 -fPIC -shared -DLEAN_EXPORTING -o "$tmpdir/libPairedRecurrence.so" "$tmpdir/GapSumRecurrence.c" "$tmpdir/PairedRecurrence.c"
LEAN_PATH="$tmpdir" "$lean_bin" --plugin="$tmpdir/libPairedRecurrence.so" lean/CheckPairedBound.lean
```

This prints the 24 layer numerators (each over 2^39), then a pair containing the fraction `16321268271/274877906944` and `true`.
