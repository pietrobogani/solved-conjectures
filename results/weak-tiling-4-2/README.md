# Weak Tiling Problem 4.2

**Can a finite union of at least three intervals weakly tile its complement without admitting a proper tiling? Yes.** Pietro Bogani, working with Codex (GPT-6.2 Astra), constructed 60 strictly separated open intervals of length one. A positive, locally finite measure on the translation parameters covers their complement with total weight one almost everywhere. No set of real translation parameters gives an ordinary tiling, even up to a set of measure zero. This answers Problem 4.2 of Mihail N. Kolountzakis, Nir Lev and Máté Matolcsi in the negative. [Original question, §4.2](https://arxiv.org/html/2506.23631v2#S4.SS2) · [Journal publication](https://doi.org/10.1007/s10476-025-00121-5)

## Proof

Two 30-point subsets of the integers admit the same periodic fractional covering. Placing one on the even sites and the other on the odd sites gives a 60-point set with an explicit fractional covering. Its polynomial has no factor of order a positive power of three among the cyclotomic polynomials. Since three divides 60, this rules out every possible period of an ordinary translational tiling of the integers. Doubling each site and replacing it by a unit interval gives the real example. Sampling a hypothetical real tiling at a common offset in each unit cell would recover the impossible integer tiling. [Paper](paper/weak-tiling.pdf) · [Editable source](paper/weak-tiling.tex)

The arithmetic check uses Python 3 and its standard library. Run `python3 results/weak-tiling-4-2/verify_witness.py` from the catalogue root to reproduce the covering equations and the residue counts in the paper. The Lean proof also covers the passage to real translates. [Certificate checker](verify_witness.py)

## Lean verification

The declaration `OMA.disproof` proves the negation of the exact type of `WeakTiling.problem_4_2`. Left to Solve accepted it with the axioms `propext`, `Classical.choice`, and `Quot.sound`. The accepted source uses Lean 4.33.1, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. [Theorem](../../lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/WeakTiling.lean)

To reproduce the official check, start in the root of a clean clone of this catalogue. The following shell commands use Git, Bash, Python 3 and a working Lean installation via elan. The comparison checks that this catalogue contains the exact accepted source bytes.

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

## Contributions and record

The integer tiling obstruction uses the prime-power condition of Coven and Meyerowitz. The measure-theoretic part of the Lean proof adapts work by Kenta Kitamura on the neighboring Problem 4.3. The submitted source retains its attribution and Apache 2.0 notice. [Coven and Meyerowitz, Theorem B1](https://arxiv.org/abs/math/9802122) · [Kitamura’s Lean source](https://github.com/KitaKen1/weak-tiling-counterexample/blob/5bf93234cc51f02fd7681407d77dcebde592f3ac/formal-conjectures-v4.27.0/WeakTilingCounterexample.lean)

Left to Solve merged the refutation on 6 December 2026 and credited it to @pietrobogani. On 7 December its independent statement review was pending. The manuscript is an unrefereed research note. [Merged submission](https://github.com/lefttosolve2/open-math-agents/pull/209630) · [Live result and review status](https://lefttosolve.com/p/WeakTiling.problem_4_2)

**Suggested citation.** Pietro Bogani, *Sixty unit intervals that weakly tile their complement but do not tile the line*, 7 December 2026. AI-assisted research with Codex (GPT-6.2 Astra). Cite the relevant catalogue commit and the original question.
