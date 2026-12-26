[← All results](../../README.md) · Tiling and harmonic analysis

# Cyclic pd-tiling counterexamples to Problems 1.1 and 1.2

**Both answers are negative.** The same 60 points settle both questions.

[Original question](https://arxiv.org/html/2411.03854v3#S1.SS2) · [Paper (PDF)](paper/cyclic-pd-tiling.pdf) · [Lean 1.1](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Lean 1.2](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23) · [Verification](../../lean/cyclic-pd-tiling/verification.txt)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

Kiss, Londner, Matolcsi and Somlai ask whether pd-tiling implies proper cyclic tiling (Problem 1.1) and whether a set and its pd-tiling complement must both satisfy the Coven–Meyerowitz conditions (Problem 1.2). [Original questions, §1.2](https://arxiv.org/html/2411.03854v3#S1.SS2)

## Answer

A single 60-point set in `ZMod 1800` has a pd-tiling complement and fails (T1). It has no proper tiling complement.

## Proof idea

Interleave two 30-point Chinese remainder constructions on even and odd sites. A shared rational covering weight has nonnegative Fourier transform, as verified by a finite Ramanujan-sum table. The set's mask lacks the ternary prime-power factors that (T1) would require, and PaperLib's necessity theorem rules out proper tiling.

## Prior work

The construction comes from Pietro Bogani's AI-assisted Weak Tiling project and uses the same set as the [Weak Tiling Problem 4.2 counterexample](../weak-tiling-4-2/).

The original paper's authors supplied the questions and definitions. The proof uses Mathlib, PaperLib, and the Coven–Meyerowitz necessary condition for proper tiling.

## Lean verification

[LaTeX source](paper/cyclic-pd-tiling.tex) · [Paper-to-Lean links](paper/literature-links.jsonl) · [Lean project](../../lean/cyclic-pd-tiling/)

The [Lean module](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean) proves `not_PdTilingImpliesProperTilingProblem` and `not_PdTilingCovenMeyerowitzProblem` in namespace `Papers.arxiv_2411_03854.CyclicPdCounterexample`. Both use only `propext`, `Classical.choice`, and `Quot.sound`.

[Problem 1.1](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Problem 1.2](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23)

From the repository root, run the following commands in a POSIX shell. They follow the [verification receipt](../../lean/cyclic-pd-tiling/verification.txt) and compile the six proof modules directly with Lean. A full Lake build treats a missing comment about a computation limit as a style error.

<details>
<summary>Show verification commands</summary>

```sh
(
set -e
cd lean/cyclic-pd-tiling
lake exe cache get
lake build +Papers.arxiv_2411_03854.Defs \
  +Papers.arxiv_2411_03854.CyclicPdCertificate \
  +PaperLib.NumberTheory.Cyclotomic.RamanujanSum
dir=Papers/arxiv_2411_03854
for part in FourierTable Fourier Convolution T1 Witness Counterexample
do
  file="$dir/CyclicPd$part"
  lake env lean -o ".lake/build/lib/lean/$file.olean" "$file.lean"
done
)
```

</details>

The project pins Lean 4.36.0 and exact Mathlib and PaperLib revisions. The included `Defs.lean` is from Google DeepMind's Formal Papers at commit `8c34f76dd2f3b34eb1690de3e4c723a8941a48f1`. The covering and Fourier certificates run inside Lean. [Verification receipt](../../lean/cyclic-pd-tiling/verification.txt)

## Credits and history

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/f1a4b3d8665934e1459f13babfd5063ecebb5f4e) · 8 December 2026

**The paper, mathematical proof, and Lean proof are AI-generated.** Pietro Bogani initiated the project and published the results. OpenAI Codex developed the construction and argument and wrote the manuscript and Lean formalization, with OpenAI Batch assistance for the proof of failure of (T1).

**First version · 8 December 2026.** The PDF posted on 26 December 2026 retypesets the 8 December note and retains its original references. This note is unrefereed. The proof links in the paper point to a fixed revision of the verified Lean source.
