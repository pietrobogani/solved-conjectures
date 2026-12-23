# The sharp radius for completely positive circulant matrices

**An exact finite formula for every dimension $d\ge 5$.** The formula gives a radius that works even on the boundary. Every larger radius fails. The mathematical argument and Lean proof were generated with AI and have not undergone journal peer review.

## The question

Aabhas Gulati, Ion Nechita and Satvik Singh proved that a small enough ball around the all-ones vector has the property below. They asked how large it can be as a function of dimension. See [*Entanglement in cyclic sign invariant quantum states*, J. Math. Phys. 66, 122202 (2025)](https://doi.org/10.1063/5.0285294), specifically [Theorem V.14 and Remark V.15, pp. 23–24 of arXiv v2](https://arxiv.org/pdf/2501.04786v2#page=23).

Take a real circulant matrix with first row $a=(1,a_1,\ldots,a_{d-1})$. Each row is a cyclic shift of the previous row. Suppose the matrix is **doubly nonnegative** (positive semidefinite and entrywise nonnegative). How close must $a$ be to $\mathbf{1}$ to guarantee that the matrix is **completely positive**, meaning it can be written as $BB^\mathsf{T}$ with $B$ entrywise nonnegative?

The distance here is the Euclidean distance of the entire first row. The center, the fixed diagonal and the restriction to doubly nonnegative circulants all matter. In the quantum setting of the paper, the guarantee certifies separability for the corresponding cyclic mixtures of Dicke states.

## Answer

For $d\ge 5$, let $L_d$ be the finite maximum defined below. Then the largest radius is

$$
R_d=\sqrt{d/L_d}.
$$

If $\lVert a-\mathbf{1}\rVert_2\le R_d$, the matrix is completely positive. For every $s>R_d$ there is a doubly nonnegative example within distance $s$ that fails complete positivity. This is [`QI1.solves_rho`](../../lean/circulant-cp-radius/QI1/Main.lean#L10). For $d\le4$ the two cones already agree by [Gulati, Nechita and Singh, Proposition V.6](https://arxiv.org/pdf/2501.04786v2#page=18), so every radius works.

### Earlier results and the contribution here

Yitzchak Shmalo, [*How far the all-ones circulant is from the boundary of the completely positive cone*](https://zenodo.org/records/24774886) (3 December 2026), obtained exact values through dimension 16 and the limit $R_d/\sqrt d\to 1/3$. His Proposition 2.3 describes the convex hull of power spectra. Lemma 3.1 uses tangency to test lower bounds. Lemma 6.1 checks a convex quadratic at vertices on the critical face in dimension 16, and §9 explicitly proposes vertex enumeration on each face in general. See also his [paper and certificate code](https://github.com/yspennstate/circulant-completely-positive-ball/tree/fb4d8ae92d8232f5b6809fe0b5430540ed581944).

The contribution here is a **specific pair of finite selections and a proof that they suffice in every dimension**. The second selection recovers the supporting inequality at the critical distance. The rule can require exponentially many supports. It leaves open Shmalo's separate questions about a simple closed form in large dimensions and the sharp asymptotic correction.

## The finite formula

The [Lean definitions](../../lean/circulant-cp-radius/QI1/Formula.lean) use classical choice to specify unique solutions of linear systems. The following three steps describe the same finite rule.

**1. List the possible factor vertices.** Take each nonempty subset $S$ of the frequencies $1,\ldots,\lfloor d/2\rfloor$. Give each frequency multiplicity $m_i=2$, except $m_i=1$ when $2i=d$. Write $n=\sum_{i\in S}m_i$. Form the $d\times n$ matrix $B$ whose columns for $i$ are $\cos(2\pi ij/d)$ and $\sin(2\pi ij/d)$ for $j=0,\ldots,d-1$, omitting the sine when $m_i=1$. For each invertible selection of $n$ rows $I$, solve $B_I z=-\mathbf{1}$. Keep the solutions with $\mathbf{1}+Bz\ge0$. For each, put $e_i=\lVert z_i\rVert^2/m_i$, where $z_i$ is the block of coefficients for frequency $i$. Call the resulting list of power vectors $E_S$.

**2. List the supporting inequalities.** Choose $|S|$ linearly independent vectors from $E_S$ and solve $e\cdot w=1$ on those vectors. Keep $w$ only if $w_i>0$ for every $i\in S$ and $e\cdot w\le 1$ on all of $E_S$. Put $b_i=1+w_i$ and $\lambda=(\sum_{i\in S}m_i b_i)/(1+n)$. Retain the selection only if $b_i>\lambda$ throughout $S$. Record the number

$$
D=\sum_{i\in S}m_i b_i^2-\frac{(\sum_{i\in S}m_i b_i)^2}{1+n}.
$$

**3. Take the maximum.** Let $L_d$ be the largest recorded $D$ over all the supports and selections. A single frequency of order $d$ guarantees that the list is nonempty.

## Why this gives the exact answer

The [Fourier transform](../../lean/circulant-cp-radius/QI1/Fourier.lean) turns the row into a symmetric probability distribution. Group opposite frequencies and write $x_i$ for their combined masses away from zero. The squared distance becomes $dQ(x)$ with

$$
Q(x)=\left(\sum_i x_i\right)^2+\sum_i x_i^2/m_i.
$$

Complete positivity corresponds to mixtures of normalized power spectra of nonnegative factors. A supporting inequality $b\cdot x\le 1$ on one support reduces to $(b-\mathbf{1})\cdot e\le 1$ for each factor. With positive weights this is a convex quadratic test, so checking [factor vertices](../../lean/circulant-cp-radius/QI1/Polytope.lean) suffices.

* **Inside the ball.** The proof considers a closest separating inequality and minimizes the support in case of ties. Tangency and the distance bound force every active $b_i$ to exceed one. Strict convexity forces the tight factors to be vertices, and enough independent tight rows exist to recover the inequality in step 2. A failure inside the claimed ball would therefore give a record larger than $L_d$. See [`QI1.A_admissible`](../../lean/circulant-cp-radius/QI1/Lower.lean#L224).
* **Sharpness.** A winning record gives the contact masses $x_i=m_i(b_i-\lambda)/L_d$ on its support. Increasing them slightly in the same proportions preserves double nonnegativity and violates the supporting inequality. This produces examples arbitrarily close outside the ball. See [`QI1.U_sharp`](../../lean/circulant-cp-radius/QI1/Upper.lean#L96).

## Lean verification and contributions

Compare [the hypotheses and the two conclusions](../../lean/circulant-cp-radius/QI1/Statement.lean#L29) with [the theorem](../../lean/circulant-cp-radius/QI1/Main.lean#L10). The formalization uses the nonnegative Fourier and autocorrelation descriptions in [Gulati, Nechita and Singh, §V](https://arxiv.org/pdf/2501.04786v2#page=16). The verified result is a mathematical formula. The Lean definitions are noncomputable.

From the repository root, with Lean 4.33.1 and Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
cd lean/circulant-cp-radius
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verification receipt](../../lean/circulant-cp-radius/verification.txt). The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

Pietro Bogani initiated and directed the project. OpenAI Codex developed the mathematical argument. Claude Code formalized and checked it in Lean using Mathlib.
