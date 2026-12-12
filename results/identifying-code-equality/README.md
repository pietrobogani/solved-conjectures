# Identifying-code equality in triangle-free cubic graphs

## Question and theorem

An identifying code is a set of vertices whose intersections with the closed neighborhoods of all vertices are nonempty and pairwise distinct. Let \(G\) be a finite connected simple triangle-free 3-regular graph on \(n\) vertices. The minimum size of an identifying code of \(G\) is \(2n/3\) if and only if \(G\) is isomorphic to \(K_{3,3}\). The source paper proves the upper bound and discusses its known equality examples. [Chakraborty, Foucaud, Henning and Lehtilä, Corollary 15(a) and Section 5](https://arxiv.org/html/2403.17877v4#S5)

## Proof

The proof uses a maximum cut to construct identifying codes on the two sides. It repairs collisions arising from internal edges and repeated neighborhoods and counts the repairs to obtain a strict bound for graphs other than \(K_{3,3}\). A code with two vertices from each side of \(K_{3,3}\) attains the bound, and any identifying code must select at least two from each side. [Strict bound](../../lean/identifying-code-equality/src/ICE/Main.lean) · [Equality classification](../../lean/identifying-code-equality/src/ICE/Iff.lean)

## Lean verification

The main declaration is `IdentifyingCodeEquality.idNumber_eq_two_thirds_iff`. The build prints its axiom dependencies, which are `propext`, `Classical.choice`, and `Quot.sound`.

The project pins [Lean v4.33.1](../../lean/identifying-code-equality/lean-toolchain) and [Mathlib v4.33.1 and its dependencies](../../lean/identifying-code-equality/lake-manifest.json). From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run:

```sh
cd lean/identifying-code-equality
lake exe cache get
lake build +ICE.Iff:olean
```

## Contributions

Chakraborty, Foucaud, Henning and Lehtilä established the original upper bound and identified \(K_{3,3}\) as an equality example. Pietro Bogani selected the problem, directed the work and reviewed the result for this collection. The paper argument was developed with Claude Code and GPT-6.3 Astra. Claude Code specialists formalized it in Lean, including the final equivalence.
