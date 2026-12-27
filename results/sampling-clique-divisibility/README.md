[← All results](../../README.md) · Tiling and harmonic analysis

# Clique divisibility in Fourier sampling

**A maximum clique can have 52 vertices in a group of order 1,800.** The same construction gives infinitely many counterexamples.

[Conjecture 2 (v3)](https://arxiv.org/pdf/1411.7086v3#page=16) · [PDF · 3 pp.](paper/sampling-clique-divisibility.pdf) · [Lean proof](../../lean/sampling-clique-divisibility/SA1/Main.lean#L18) · [Lean family](../../lean/sampling-clique-divisibility/SA1/Family.lean#L6) · [Verification](../../lean/sampling-clique-divisibility/verification.txt)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

Restrict the Fourier matrix of order N to the columns indexed by a frequency set J. How many pairwise orthogonal rows can we choose? Let h<sub>J</sub> be the inverse Fourier transform of the indicator of J. Two distinct rows i, j are orthogonal exactly when h<sub>J</sub>(i − j) = 0. Joining such rows gives the difference graph G(h<sub>J</sub>), so the maximum is its clique number μ(G(h<sub>J</sub>)).

In *Discrete Sampling: A graph theoretic approach to Orthogonal Interpolation*, Siripuram, Wu and Osgood ask whether μ(G(h)) divides N for every circular convolution idempotent h. See [Conjecture 2, v3, §VII, p. 16](https://arxiv.org/pdf/1411.7086v3#page=16) · [IEEE Transactions on Information Theory 65 (2019), §VII.A, p. 8128](https://doi.org/10.1109/TIT.2019.2934688).

## Answer

**The conjecture as printed is false.** At `N = 1800`, an idempotent built from 60 frequencies has maximum clique size **52**. Dividing 1800 by 52 leaves remainder 32.

This example establishes no minimum group order. The same construction gives infinitely many counterexamples. For every positive integer `m`, take all frequencies modulo `1800m` that reduce to one of the original 60 modulo 1800. The maximum clique size is exactly `52m`, which never divides `1800m`.

**Scope.** The [divisibility conjecture in v1, §III.C, p. 8](https://arxiv.org/pdf/1411.7086v1#page=8) assumes a full orthogonal sampling set and asks whether the number of frequencies divides N. That hypothesis would require 60 mutually orthogonal rows here. Only 52 exist. This leaves the conditional question and Conjecture 1 in v3 untouched.

## Proof idea

**Why 52?** A clique projects to at most 26 residues modulo 900, with two lifts per residue. Both bounds are attained.

Under the Chinese remainder theorem write `ZMod 900` as a product of cyclic groups of orders 4, 9 and 25. In each factor the residues have a low and a high digit. Let `F` use the low digits at 4 and 9 and the high digit at 25, and let `E` use the other choice. The frequency set is `2F ∪ (1 + 2E)`, and `h` is the inverse Fourier transform of its indicator. In the [tiling notation](../cyclic-pd-tiling/), F = A, E = B and J = C. The Fourier idempotent h<sub>J</sub> here differs from the covering weight V there.

- **Graph.** Each box sum is a product of three geometric sums, so its zeros are given by divisibility conditions. When 900 does not divide the difference, one of the two box sums is always zero. Hence `h` vanishes there exactly when both do. It also vanishes at 900.
- **Upper bound.** Reduce a clique modulo 900. Points with different residues modulo 5 must have different labels `(x mod 2, x mod 3)`. Points with the same residue modulo 5 have different pairs of high digits at 4 and 9, so there are at most 6 of them, and at most 5 if they share one label. A class using `c` labels has at most `4 + c` points. The five classes use at most six labels in total, so there are at most `20 + 6 = 26` points, and at most 52 before the reduction.
- **Lower bound.** The [26 listed residues](../../lean/sampling-clique-divisibility/SA1/Clique.lean#L86) together with their translates by 900 form a clique of size 52.
- **Family.** The new idempotent equals `h(t / m)` on multiples of `m` and vanishes elsewhere. Each residue class modulo `m` gives a copy of the original graph. All vertices in different classes are adjacent, so a largest clique takes exactly 52 vertices from each copy.

## Prior work

Siripuram, Wu and Osgood posed the conjecture. The 60 frequencies are exactly the [60 residues](../../lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L538) in Pietro Bogani’s [5 December 2026 submission to Left to Solve](https://lefttosolve.com/r/31280) (Rome time). The [cyclic pd-tiling paper](../cyclic-pd-tiling/) describes their construction. Here the exact clique size of 52 gives the divisibility counterexample, and lifting the frequency set gives the infinite family.

## Lean verification

[LaTeX source](paper/sampling-clique-divisibility.tex) · [Proof-to-Lean map](paper/literature-links.jsonl) · [Lean project](../../lean/sampling-clique-divisibility/)

The formal statement and its definitions are given in Lean ([Statement.lean](../../lean/sampling-clique-divisibility/SA1/Statement.lean)):

<details>
<summary>Read the Lean statement</summary>

```lean
def IsCircularIdempotent {N : ℕ} [NeZero N] (h : ZMod N → ℂ) : Prop :=
  ∀ x : ZMod N, (∑ y : ZMod N, h y * h (x - y)) = h x

def IsDifferenceClique {N : ℕ} (h : ZMod N → ℂ) (S : Finset (ZMod N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h (x - y) = 0

def IsMaximumDifferenceClique {N : ℕ} (h : ZMod N → ℂ) (S : Finset (ZMod N)) : Prop :=
  IsDifferenceClique h S ∧ ∀ T : Finset (ZMod N), IsDifferenceClique h T → T.card ≤ S.card

def ConjectureTwo : Prop :=
  ∀ (N : ℕ) [NeZero N] (h : ZMod N → ℂ), IsCircularIdempotent h →
    ∀ S : Finset (ZMod N), IsMaximumDifferenceClique h S → S.card ∣ N

def Disproof : Prop := ¬ ConjectureTwo
```

</details>

- [`SA1.disproof`](../../lean/sampling-clique-divisibility/SA1/Main.lean#L18) · `Disproof`
- [`SA1.idem_isCircularIdempotent`](../../lean/sampling-clique-divisibility/SA1/Idem.lean) · the inverse transform of any indicator is idempotent
- [`SA1.idem_mask_eq_zero_iff`](../../lean/sampling-clique-divisibility/SA1/Graph.lean) · the graph at 1800 as divisibility conditions
- [`SA1.base_card_le`](../../lean/sampling-clique-divisibility/SA1/Count.lean) · the bound 26 modulo 900
- [`SA1.witness_isMaximum`](../../lean/sampling-clique-divisibility/SA1/Main.lean), [`SA1.maximum_card`](../../lean/sampling-clique-divisibility/SA1/Main.lean) · the largest cliques have 52 vertices
- [`SA1.family`](../../lean/sampling-clique-divisibility/SA1/Family.lean#L6) · the statement for every `m ≥ 1`

All of them depend only on `propext`, `Classical.choice` and `Quot.sound`. Finite checks use `decide +kernel`, which adds no axiom. The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run these commands from the repository root.

```sh
cd lean/sampling-clique-divisibility
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verification receipt](../../lean/sampling-clique-divisibility/verification.txt)

To rebuild the outline, run `tectonic sampling-clique-divisibility.tex` in the [paper directory](paper/).

## Credits and history

**Review record** · [What the checks cover](../../docs/verification.md#reading-the-review-record)

- **Formal statement.** The Lean statement uses Conjecture 2 as printed in v3. It does not impose the extra sampling hypothesis from v1.
- **Proof and sources.** OpenAI Codex reviewed the clique argument and compared the two versions of the conjecture.
- **Human review.** No independent human review of the statement or proof is documented.

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/554f9db2e753107bd2775143623fa783d091f32f) · 23 December 2026

Pietro Bogani initiated and directed the project. OpenAI Codex (GPT-6.3 Astra) developed and reviewed the paper proof and prepared the outline. Claude Code (Opus 5.6 and Sonnet 5.6) and OpenAI Batch (GPT-6.2 Sol) wrote the Lean proof.

**The mathematical proof and the Lean proof are AI-generated.** This result has not been peer reviewed.
