[← All results](../../README.md) · Tiling and harmonic analysis

# A counterexample to weak tiling Problem 4.2

**Sixty separated unit intervals weakly tile their complement but cannot tile the line.**

[Original question](https://arxiv.org/html/2506.23631v2#S4.SS2) · [Paper (PDF)](paper/weak-tiling.pdf) · [Lean proof](../../lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Verification](https://lefttosolve.com/p/WeakTiling.problem_4_2)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

If a finite union of at least three intervals weakly tiles its complement, must it also tile properly?

Mihail N. Kolountzakis, Nir Lev and Máté Matolcsi posed this as Problem 4.2. [Original question, §4.2](https://arxiv.org/html/2506.23631v2#S4.SS2) · [Journal publication](https://doi.org/10.1007/s10476-025-00121-5)

## Answer

**No.** The counterexample consists of 60 strictly separated open intervals of length one. A positive, locally finite measure on the translation parameters covers their complement with total weight one almost everywhere. No set of real translation parameters gives an ordinary tiling, even up to a set of measure zero.

## Proof idea

Two 30-point subsets of the integers admit the same periodic fractional covering. Placing one on the even sites and the other on the odd sites gives a 60-point set with an explicit fractional covering. Its polynomial has no factor of order a positive power of three among the cyclotomic polynomials. Since three divides 60, this rules out every possible period of an ordinary translational tiling of the integers. Doubling each site and replacing it by a unit interval gives the real example. Sampling a hypothetical real tiling at a common offset in each unit cell would recover the impossible integer tiling.

## Prior work

- **The original problem.** Nir Lev and Máté Matolcsi introduced weak tiling of the complement in their work on convex domains. Mihail N. Kolountzakis, Nir Lev and Máté Matolcsi then posed the finite-union-of-intervals question answered here. [Origins of weak tiling and Definition 1.1](https://arxiv.org/html/2506.23631v2#S1) · [Problem 4.2](https://arxiv.org/html/2506.23631v2#S4.SS2)
- **The integer tiling obstruction.** Ethan M. Coven and Aaron D. Meyerowitz proved the necessary prime-power condition used here (Theorem B1). Their Lemma 1.2 attributes periodicity of integer tilings by a finite set to earlier work of G. Hajós, N. G. de Bruijn, C. Swenson and D. J. Newman. The paper specializes the prime-power argument to the prime three. [Coven and Meyerowitz](https://arxiv.org/html/math/9802122)
- **Background for the search.** The investigation drew on work on functional tilings by Gergely Kiss, Itay Londner, Máté Matolcsi and Gábor Somlai, and on examples of nonnegative rational weak complements by Gergely Kiss, Caleb Marshall, Máté Matolcsi and Gábor Somlai. [Functional tilings](https://arxiv.org/abs/2411.03854) · [Nonnegative weak tilings](https://arxiv.org/abs/2611.13593)

## Lean verification

[LaTeX source](paper/weak-tiling.tex)

The arithmetic check uses Python 3 and its standard library. Run `python3 results/weak-tiling-4-2/verify_witness.py` from the catalogue root to reproduce the covering equations and the residue counts in the paper. The Lean proof also covers the passage to real translates. [Certificate checker](verify_witness.py)

The PDF links each major proof step to the corresponding Lean declarations at a pinned commit. Where the methods differ, the paper explains the correspondence. The machine-readable map uses named LaTeX passages and fully qualified Lean declaration names. [Linked PDF](paper/weak-tiling.pdf) · [Literature Links annotations](paper/literature-links.jsonl)

The declaration `OMA.disproof` proves the negation of the exact type of `WeakTiling.problem_4_2`. Left to Solve accepted it with the axioms `propext`, `Classical.choice`, and `Quot.sound`. The accepted source uses Lean 4.33.1, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. [Theorem](../../lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/WeakTiling.lean)

To reproduce the official check, start in the root of a clean clone of this catalogue. The following shell commands use Git, Bash, Python 3 and a working Lean installation via elan. The comparison checks that this catalogue contains the exact accepted source bytes.

<details>
<summary>Show verification commands</summary>

```bash
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents.git
git -C open-math-agents checkout --detach 74735a28f1cfaa080297ae2e835ac86f23bb3d9d
cmp lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean open-math-agents/proofs/WeakTiling.problem_4_2.lean
cd open-math-agents
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git .oma/formal-conjectures
git -C .oma/formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd .oma/formal-conjectures && lake exe cache get)
bash tools/oma.sh check WeakTiling.problem_4_2
```

</details>

Left to Solve merged the refutation on 6 December 2026 and credited it to @pietrobogani. On 7 December its independent statement review was pending. [Merged submission](https://github.com/lefttosolve2/open-math-agents/pull/209630) · [Live result and review status](https://lefttosolve.com/p/WeakTiling.problem_4_2)

## Credits and history

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/33094d7f8567c0f33bfbe76c775a585fee51743e) · 7 December 2026

**The paper, mathematical proof, and Lean proof are AI-generated.** Pietro Bogani initiated the project and published the result. Codex (GPT-6.2 Astra) found the counterexample, developed the argument, generated the Lean proof using the credited sources below, and wrote the manuscript.

**First version · 7 December 2026.** The 8 December revision expands the explanation of the construction and the passage from real translates to integer shifts. The PDF posted on 26 December 2026 retypesets the 8 December note and retains its original references. This note is unrefereed. A fuller paper will follow.

**The Lean statement and reused code.** Silvère Gangloff contributed the weak tiling problem statements to Google DeepMind’s Formal Conjectures. The proof uses those definitions and the Lean community’s Mathlib library. Its construction of the weak tiling measure adapts code from Kenta Kitamura’s formalization of the neighboring Problem 4.3. The accepted file records the adaptation and the Formal Conjectures Authors’ Apache 2.0 notice. [Gangloff’s contribution](https://github.com/google-deepmind/formal-conjectures/pull/3930) · [Kitamura’s source](https://github.com/KitaKen1/weak-tiling-counterexample/blob/5bf93234cc51f02fd7681407d77dcebde592f3ac/formal-conjectures-v4.27.0/WeakTilingCounterexample.lean) · [Attribution in the accepted proof](../../lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L682)

**Suggested citation.** Pietro Bogani (project curator), *Sixty unit intervals that weakly tile their complement but do not tile the line*, first version, 7 December 2026, exposition revised 8 December 2026. Manuscript and proof generated by Codex (GPT-6.2 Astra). Cite the relevant catalogue commit and the original question.
