[← All results](../../README.md) · Tiling and harmonic analysis

# Positive-definite tiling in cyclic groups

**One 60-point set modulo 1,800 has a positive-definite tiling complement but cannot tile by translations.**

[Problem 1.1](https://arxiv.org/html/2411.03854v3#S1.Thmproblem1) · [PDF · 3 pp.](paper/cyclic-pd-tiling.pdf) · [Lean 1.1](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Lean 1.2](../../lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23) · [Verification](../../lean/cyclic-pd-tiling/verification.txt)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

In *Functional Tilings and the Coven–Meyerowitz Tiling Conditions* (v3, p. 5), Kiss, Londner, Matolcsi and Somlai ask two questions. Their set A, function f and mask polynomial A(X) are called C, V and P(X) here. The letters A and B below denote two smaller sets.

A set C of residues modulo M **pd-tiles** if there is a real weight V with V(0) = 1, all values and all Fourier coefficients real and nonnegative, and ∑<sub>c ∈ C</sub> V(x − c) = 1 for every residue x. The sum uses no averaging factor. Ordinary tiling asks for a set of translates that covers each residue exactly once.

- [Problem 1.1](https://arxiv.org/html/2411.03854v3#S1.Thmproblem1) asks whether pd-tiling forces ordinary tiling.
- [Problem 1.2](https://arxiv.org/html/2411.03854v3#S1.Thmproblem2) asks whether the set and each pd-complement must both satisfy the Coven–Meyerowitz conditions (T1) and (T2).

## Answer

**No to both.** The set C has a rational pd-complement but fails (T1). This prevents ordinary tiling in Problem 1.1. The failure on the set alone refutes the joint assertion in Problem 1.2. It establishes no separate failure of (T2).

## Proof idea

**Construct the weight.** Two 30-point sets A and B modulo 900 share a rational covering weight. Put C = 2A ∪ (2B + 1) modulo 1,800 and place that weight on even residues, with zero on odd residues. The two parities reproduce the two covers. A finite table of Ramanujan sums verifies Fourier nonnegativity.

**Find the missing factor of three.** Let P(X) be the sum of X<sup>c</sup> over c in C. Condition (T1) requires P(1) to equal the product of Φ<sub>s</sub>(1) over prime powers s > 1 dividing 1,800 for which the cyclotomic polynomial Φ<sub>s</sub> divides P. Here P(1) = 60. Only s = 3 or 9 could supply a factor of three.

Divisibility by Φ<sub>3</sub> would require equal counts modulo 3, but they are (10, 40, 10). Divisibility by Φ<sub>9</sub> would require equal counts in classes 0, 3 and 6 modulo 9, but they are (10, 0, 0). Neither factor occurs.

## Prior work

The same 60 residues give the [counterexample to weak tiling Problem 4.2](../weak-tiling-4-2/) and the [failure of clique divisibility](../sampling-clique-divisibility/). The sampling note calls our sets A, B and C by the names F, E and J.

Kiss, Londner, Matolcsi and Somlai supplied the questions and definitions. The proof uses Mathlib, PaperLib and the Coven–Meyerowitz necessary condition for proper tiling.

**Related work.** The linked PDF preserves the references in the 8 December note. Shilei Fan and Gergely Kiss also answer both questions negatively in [*Positive-definite weak tilings in cyclic groups*, Theorem 1.3 and §9.3](https://arxiv.org/pdf/2612.15147v1#page=2). Their 10,800-point set modulo 324,000 pd-tiles, fails (T1), and is neither a tile nor spectral. Their Theorem 1.2 proves the positive tiling implication for cyclic groups whose orders have at most two distinct prime factors. This comparison makes no claim about priority.

## Lean verification

[LaTeX source](paper/cyclic-pd-tiling.tex) · [Paper-to-Lean links](paper/literature-links.jsonl) · [Lean project](../../lean/cyclic-pd-tiling/)

The formalization uses `ZMod 1800` for the cyclic group. PaperLib supplies the necessity of (T1) for ordinary tiling.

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

**Review record** · [What the checks cover](../../docs/verification.md#reading-the-review-record)

- **Formal statement.** The Lean proof uses the problem definitions in Google DeepMind’s Formal Papers. It refutes the two universal statements separately.
- **Proof and sources.** OpenAI Codex checked the construction against the published definitions. The [comparison with Fan and Kiss](#prior-work) updates the context of the original December note.
- **Human review.** No independent human review of the statement or proof is documented.

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/f1a4b3d8665934e1459f13babfd5063ecebb5f4e) · 8 December 2026

**The paper, mathematical proof, and Lean proof are AI-generated.** Pietro Bogani initiated the project and published the results. OpenAI Codex developed the construction and argument and wrote the manuscript and Lean formalization, with OpenAI Batch assistance for the proof of failure of (T1).

**First version · 8 December 2026.** The PDF posted on 26 December 2026 retypesets the 8 December note and retains its original references. This note is unrefereed. The proof links in the paper point to a fixed revision of the verified Lean source.
