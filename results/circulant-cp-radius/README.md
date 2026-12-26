[← All results](../../README.md) · Operator algebras and quantum information

# The sharp radius for completely positive circulant matrices

**An exact finite formula for every dimension d ≥ 5.** The formula gives a radius that works even on the boundary. Every larger radius fails.

[Remark V.15](https://arxiv.org/pdf/2501.04786v2#page=24) · [Proof outline (PDF)](paper/circulant-cp-radius.pdf) · [Lean proof](../../lean/circulant-cp-radius/QI1/Main.lean#L10) · [Verification](../../lean/circulant-cp-radius/verification.txt)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

Aabhas Gulati, Ion Nechita and Satvik Singh proved that a small enough ball around the all-ones vector has the property below. They asked how large it can be as a function of dimension. See [*Entanglement in cyclic sign invariant quantum states*, J. Math. Phys. 66, 122202 (2025)](https://doi.org/10.1063/5.0285294), specifically [Theorem V.14, p. 23](https://arxiv.org/pdf/2501.04786v2#page=23) and [Remark V.15, p. 24 of arXiv v2](https://arxiv.org/pdf/2501.04786v2#page=24).

Take a real circulant matrix with first row a = (1, a<sub>1</sub>, …, a<sub>d−1</sub>). Each row is a cyclic shift of the previous row. Suppose the matrix is **doubly nonnegative** (positive semidefinite and entrywise nonnegative). How close must <i>a</i> be to <b>1</b> to guarantee that the matrix is **completely positive**, meaning it can be written as XX<sup>T</sup> with <i>X</i> entrywise nonnegative?

We write <b>1</b> for the authors’ |e⟩. Following Theorem V.14, we use Euclidean distance on the entire first row, counting both entries of each pair of opposite lags. The remark itself does not repeat the norm. The center, the fixed diagonal and the restriction to doubly nonnegative circulants all matter. In the quantum setting of the paper, the guarantee certifies separability for the corresponding cyclic mixtures of Dicke states.

## Answer

For d ≥ 5, let L<sub>d</sub> be the finite maximum defined below. Then the largest radius is

> **R<sub>d</sub> = √(d/L<sub>d</sub>).**

If ‖a − <b>1</b>‖<sub>2</sub> ≤ R<sub>d</sub>, the matrix is completely positive. For every s > R<sub>d</sub> there is a doubly nonnegative example within distance <i>s</i> that fails complete positivity. This is [`QI1.solves_rho`](../../lean/circulant-cp-radius/QI1/Main.lean#L10). For d ≤ 4 the two cones already agree by [Gulati, Nechita and Singh, Proposition V.6](https://arxiv.org/pdf/2501.04786v2#page=18), so every radius works.

## Proof idea

Fix the set of frequencies a factor can use. The normalized nonnegative factors then form a polytope. The first selection lists its vertices and their powers. The second reconstructs supporting inequalities from the powers where equality holds. The key step is proving that these lists include an inequality that determines the sharp radius.

For example, the single frequency S = {1} gives the candidate √(3d/2) / (2 + cos(2π/d)) in [Lemma 3.2 of the outline](paper/circulant-cp-radius.pdf#page=3). Other supports can yield a smaller radius.

### The finite formula

The three steps below specify a finite rule, although the number of supports can grow exponentially.

**1. List the possible factor vertices.** Take each nonempty subset <i>S</i> of the frequencies 1, …, ⌊d/2⌋. Give each frequency multiplicity m<sub>i</sub> = 2, except m<sub>i</sub> = 1 when 2i = d. Write n = ∑<sub>i ∈ S</sub> m<sub>i</sub>. Form the d × n matrix <i>B</i> whose columns for <i>i</i> are cos(2πij/d) and sin(2πij/d) for j = 0, …, d − 1, omitting the sine when m<sub>i</sub> = 1. For each invertible selection of <i>n</i> rows <i>I</i>, solve B<sub>I</sub> z = −<b>1</b>. Keep the solutions with <b>1</b> + Bz ≥ 0. For each, put e<sub>i</sub> = ‖z<sub>i</sub>‖²/m<sub>i</sub>, where z<sub>i</sub> is the block of coefficients for frequency <i>i</i>. Call the resulting list of power vectors E<sub>S</sub>.

**2. List the supporting inequalities.** Choose |S| linearly independent vectors from E<sub>S</sub> and solve e · w = 1 on those vectors. Keep <i>w</i> only if w<sub>i</sub> > 0 for every i ∈ S and e · w ≤ 1 on all of E<sub>S</sub>. Put b<sub>i</sub> = 1 + w<sub>i</sub> and λ = (∑<sub>i ∈ S</sub> m<sub>i</sub> b<sub>i</sub>)/(1 + n). Retain the selection only if b<sub>i</sub> > λ throughout <i>S</i>. Record the number

> D = ∑<sub>i ∈ S</sub> m<sub>i</sub> b<sub>i</sub>² − (∑<sub>i ∈ S</sub> m<sub>i</sub> b<sub>i</sub>)²/(1 + n).

**3. Take the maximum.** Let L<sub>d</sub> be the largest recorded <i>D</i> over all the supports and selections. A single frequency of order <i>d</i> guarantees that the list is nonempty.

### Why the formula is sharp

The [Fourier transform](../../lean/circulant-cp-radius/QI1/Fourier.lean) turns the row into a symmetric probability distribution. Group opposite frequencies and write x<sub>i</sub> for their combined masses away from zero. The squared distance becomes dQ(x) with

> Q(x) = (∑<sub>i</sub> x<sub>i</sub>)² + ∑<sub>i</sub> x<sub>i</sub>²/m<sub>i</sub>.

Complete positivity corresponds to mixtures of normalized power spectra of nonnegative factors. A supporting inequality b · x ≤ 1 on one support reduces to (b − <b>1</b>) · e ≤ 1 for each factor. With positive weights this is a convex quadratic test, so checking [factor vertices](../../lean/circulant-cp-radius/QI1/Polytope.lean) suffices.

* **Inside the ball.** The proof considers a closest separating inequality and minimizes the support in case of ties. Tangency and the distance bound force every active b<sub>i</sub> to exceed one. Strict convexity forces the tight factors to be vertices, and enough independent tight rows exist to recover the inequality in step 2. A failure inside the claimed ball would therefore give a record larger than L<sub>d</sub>. See [`QI1.A_admissible`](../../lean/circulant-cp-radius/QI1/Lower.lean#L224).
* **Sharpness.** A winning record gives the contact masses x<sub>i</sub> = m<sub>i</sub>(b<sub>i</sub> − λ)/L<sub>d</sub> on its support. Increasing them slightly in the same proportions preserves double nonnegativity and violates the supporting inequality. This produces examples arbitrarily close outside the ball. See [`QI1.U_sharp`](../../lean/circulant-cp-radius/QI1/Upper.lean#L96).

## Prior work

Yitzchak Shmalo, [*How far the all-ones circulant is from the boundary of the completely positive cone*](https://zenodo.org/records/24774886) (3 December 2026), obtained exact values through dimension 16 and the limit R<sub>d</sub>/√d → 1/3. His Proposition 2.3 describes the convex hull of power spectra. Lemma 3.1 uses tangency to test lower bounds. Lemma 6.1 checks a convex quadratic at vertices on the critical face in dimension 16, and §9 explicitly proposes vertex enumeration on each face in general. See also his [paper and certificate code](https://github.com/yspennstate/circulant-completely-positive-ball/tree/fb4d8ae92d8232f5b6809fe0b5430540ed581944).

The contribution here is a **specific pair of finite selections and a proof that they suffice in every dimension**. The second selection recovers the supporting inequality at the critical distance. The rule can require exponentially many supports. It leaves open Shmalo's separate questions about a simple closed form in large dimensions and the sharp asymptotic correction.

## Lean verification

[LaTeX source](paper/circulant-cp-radius.tex) · [Proof-to-Lean map](paper/literature-links.jsonl) · [Lean project](../../lean/circulant-cp-radius/)

Compare [the hypotheses and the two conclusions](../../lean/circulant-cp-radius/QI1/Statement.lean#L29) with [the theorem](../../lean/circulant-cp-radius/QI1/Main.lean#L10). The formalization uses the nonnegative Fourier and autocorrelation descriptions in [Gulati, Nechita and Singh, §V](https://arxiv.org/pdf/2501.04786v2#page=16). The verified result is a mathematical formula. The [noncomputable Lean definitions](../../lean/circulant-cp-radius/QI1/Formula.lean) use classical choice to specify unique solutions of linear systems. Fourier diagonalization tests positive semidefiniteness. Averaging a nonnegative factorization over cyclic shifts expresses its first row as a sum of autocorrelations.

From the repository root, with Lean 4.33.1 and Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
cd lean/circulant-cp-radius
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verification receipt](../../lean/circulant-cp-radius/verification.txt). The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

To rebuild the outline, run `tectonic circulant-cp-radius.tex` in the [paper directory](paper/).

## Credits and history

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/fec1b547614c62e25e06e2fc01497e2d8d57e190) · 23 December 2026

Pietro Bogani initiated and directed the project. OpenAI Codex developed the mathematical argument and prepared the proof outline. Claude Code formalized and checked it in Lean using Mathlib.

The mathematical argument and Lean proof were generated with AI and have not undergone journal peer review.
