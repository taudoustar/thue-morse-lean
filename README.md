# Exact progression lengths in the Thue–Morse word

[中文说明](README.zh-CN.md) · [Main theorem](modules/ThueMorse.lean#L104) · [Single-file proof](ThueMorseFull.lean) · [Follow-up research](research/)

This Lean 4 formalization answers all three parts of [Question 3.7 of Joshi and Rust](https://arxiv.org/pdf/2501.05830v2#page=7).

Let $t(x)$ be the parity of the number of ones in the binary expansion of $x$. For a positive difference $d$, let $A(d)$ be the greatest number of terms in a progression $x,x+d,\ldots$ on which $t$ is constant. The starting point $x$ ranges over all nonnegative integers. Both colors count.

For every positive length $n$, the odd differences with $A(d)=n$ satisfy the following classification.

| $n$ | Odd differences $d$ | Greatest odd difference |
| --- | --- | --- |
| 1 or 3 | None | Does not exist |
| 2 | 1 | 1 |
| 4 | 11, 13, 35 | 35 |
| 5 | 19, 29 | 29 |
| Every $n \ge 6$ | Infinitely many for each $n$ | Unbounded |

For example, $A(11)=4$ means that some start gives four terms of the same color and **no** start gives five. [`TM.fiber_definition`](modules/ThueMorse.lean#L20) states both conditions explicitly.

## Check the proof

With Lean 4.24.0 installed, run the following from the repository root. The standalone file imports only `Std`.

```sh
lean -j1 -DwarningAsError=true ThueMorseFull.lean
```

The final axiom report for `TM.JoshiRust`, `TM.small_iff` and `TM.full_range` lists only `propext`, `Classical.choice` and `Quot.sound`.

Run `lake build ThueMorse` for the 29 classification modules or `lake build` for both the classification and the follow-up proofs. The toolchain is pinned in [lean-toolchain](lean-toolchain). Neither build needs Mathlib or Python.

## Minimum differences and starting positions

The [follow-up work](research/) studies the least positive odd difference $D(n)$ with $A(d)=n$. Run `lake build TmSpikes` to check the new Lean proofs of [exact lengths and starting positions](research/kit/TmFollowup.lean) and [two families of differences around a spike](research/kit/TmSpikes.lean#L446).

The [nine research notes in Chinese](research/tm-research.pdf) are accompanied by a [table of 3,069 minima](research/kit/minima.csv). The table relies on finite searches, and the asymptotic arguments in the notes await review. The Lean proofs establish the stated lengths for specific differences. They do not certify the minimization over all differences.

## Read the proof

- [`TM.t`, `TM.Run` and `TM.Exact`](modules/TmBasic.lean) define the sequence and its global maximum condition.
- [`TM.every_large`](modules/TmAllLarge.lean#L51) gives an odd difference above any prescribed bound for each $n \ge 6$. It combines a general construction, special cases near powers of two and checks for 6, 7, 10 and 14.
- [`TM.Finite.at_least_six`](modules/TmSix.lean) proves that every odd difference at least 64 admits a progression of length six. [`TM.small_iff`](modules/TmSmall.lean#L35) handles the remaining differences and gives the complete list below six.
- [`TM.JoshiRust`](modules/ThueMorse.lean#L104) combines the results. [`TM.full_range`](modules/ThueMorse.lean#L87) also treats unrestricted positive differences.

## Reproduce the generated files

The optional checks use Python 3.10+ and its standard library. Each command regenerates the finite table in a temporary directory and checks that the modules reproduce the standalone file.

```sh
python scripts/recheck.py          # Compile the modules in a fresh directory
python scripts/recheck.py --single # Check the standalone file there
```

After editing a module, run `python scripts/combine.py` to rebuild [ThueMorseFull.lean](ThueMorseFull.lean). Lean checks the properties of the [finite table](modules/TmData.lean) used by the proof. The generator supplies data only.

## References

Gandhar Joshi and Dan Rust, [*Monochromatic arithmetic progressions in the Fibonacci, Thue-Morse, and Rudin-Shapiro words*](https://arxiv.org/abs/2501.05830v2), §3.2.1, Question 3.7.

A [separate formalization reported by trureturing](https://www.trureturing.org/research/joshi-rust-2025-thue-morse-infinite-odd-fibers/) targets the second part of the question. The proof here uses its own definitions and imports only Lean's standard library.
