import HJS.NotQuestion
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Statement of Theorem C (a), (b), Lemma 8, Lemma 9 and the exact minimum, as propositions.
`H = ℝ³` is `E3`, `Γ(ℝ³)` is `Unigroup E3`, `[S]` is `Unigroup.of S`, `⟨v⟩` is
`Unigroup.of (ray v)`, `π` is `naturalMap E3`. The minimum is deduced from (a) and (b). -/

namespace HJS.SixRays

universe u

/-! ## The values of `π` are self-adjoint -/

section SelfAdjoint
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every value of the natural map is a self-adjoint operator. -/
theorem isSelfAdjoint_naturalMap (x : Unigroup H) : IsSelfAdjoint (naturalMap H x) := by
  have h : (naturalMap H).range ≤ selfAdjoint (H →L[ℝ] H) := by
    rw [range_naturalMap, AddSubgroup.closure_le]
    rintro _ ⟨S, rfl⟩
    exact isSelfAdjoint_starProjection S.toSubmodule
  exact h ⟨x, rfl⟩

variable (H) in
/-- The natural map with values in the additive group of self-adjoint operators. -/
noncomputable def piSA : Unigroup H →+ selfAdjoint (H →L[ℝ] H) :=
  (naturalMap H).codRestrict _ isSelfAdjoint_naturalMap

/-- Being in the kernel means the same for both codomains. -/
theorem piSA_eq_zero_iff (x : Unigroup H) : piSA H x = 0 ↔ naturalMap H x = 0 :=
  Subtype.ext_iff

end SelfAdjoint

/-! ## Definitions -/

/-- `𝟏 = [ℝ³]`. -/
noncomputable def one : Unigroup E3 := Unigroup.of ⊤

/-- `S` is a line or a plane: dimension 1 or 2, so `⊥` and `ℝ³` are excluded. -/
def IsLineOrPlane (S : ClosedSubmodule ℝ E3) : Prop :=
  Module.finrank ℝ S.toSubmodule = 1 ∨ Module.finrank ℝ S.toSubmodule = 2

/-- Every `ε i` is `1` or `-1`. -/
def IsSigns {m : ℕ} (ε : Fin m → ℤ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

/-- The explicit signed sum of six rays in (a). -/
noncomputable def k : Unigroup E3 :=
  Unigroup.of (ray !₂[2, √11, 2 * √3]) + Unigroup.of (ray !₂[2, √11, -(2 * √3)])
    + Unigroup.of (ray !₂[4, -√11, 0])
    - Unigroup.of (ray !₂[2, -√11, 2 * √3]) - Unigroup.of (ray !₂[2, -√11, -(2 * √3)])
    - Unigroup.of (ray !₂[4, √11, 0])

/-- The matrix `p pᵀ`. -/
def outer {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => p i * p j

/-- The line spanned by `p` in `ℝᵈ`. -/
noncomputable def rayD {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨ℝ ∙ p, Submodule.closed_of_finiteDimensional _⟩

/-- The numbers `m` of rays, counted with multiplicity, in signed sums that are nonzero elements
of `ker π`. -/
def rayLengths : Set ℕ :=
  {m | ∃ (v : Fin m → E3) (ε : Fin m → ℤ), (∀ i, v i ≠ 0) ∧ IsSigns ε ∧
    ∑ i, ε i • Unigroup.of (ray (v i)) ≠ 0 ∧
    naturalMap E3 (∑ i, ε i • Unigroup.of (ray (v i))) = 0}

/-- The numbers `m` of lines or planes, counted with multiplicity, in expressions
`Σ εᵢ[Sᵢ] + n𝟏` that are nonzero elements of `ker π`; the integer `n` is arbitrary and is not
counted. -/
def linePlaneLengths : Set ℕ :=
  {m | ∃ (S : Fin m → ClosedSubmodule ℝ E3) (ε : Fin m → ℤ) (n : ℤ),
    (∀ i, IsLineOrPlane (S i)) ∧ IsSigns ε ∧
    ∑ i, ε i • Unigroup.of (S i) + n • one ≠ 0 ∧
    naturalMap E3 (∑ i, ε i • Unigroup.of (S i) + n • one) = 0}

/-! ## Targets -/

/-- Theorem C (a): `k` is a nonzero element of `ker π`. -/
def TheoremCa : Prop := k ≠ 0 ∧ naturalMap E3 k = 0

/-- Theorem C (b): a signed sum of at most five lines or planes, repetitions allowed, plus any
integer multiple of `𝟏`, is zero if it is in `ker π`. -/
def TheoremCb : Prop :=
  ∀ {m : ℕ}, m ≤ 5 → ∀ S : Fin m → ClosedSubmodule ℝ E3, (∀ i, IsLineOrPlane (S i)) →
    ∀ ε : Fin m → ℤ, IsSigns ε → ∀ n : ℤ,
    naturalMap E3 (∑ i, ε i • Unigroup.of (S i) + n • one) = 0 →
    ∑ i, ε i • Unigroup.of (S i) + n • one = 0

/-- Theorem C (b) for rays: a signed sum of fewer than six rays, counted with multiplicity, is
zero if it is in `ker π`. -/
def TheoremCbRays : Prop :=
  ∀ {m : ℕ}, m < 6 → ∀ v : Fin m → E3, (∀ i, v i ≠ 0) → ∀ ε : Fin m → ℤ, IsSigns ε →
    naturalMap E3 (∑ i, ε i • Unigroup.of (ray (v i))) = 0 →
    ∑ i, ε i • Unigroup.of (ray (v i)) = 0

/-- Lemma 8: for unit vectors of `ℝᵈ`, `ppᵀ + qqᵀ = p'p'ᵀ + q'q'ᵀ` implies
`[p] + [q] = [p'] + [q']`. -/
def Lemma8 : Prop :=
  ∀ {d : ℕ} (p q p' q' : EuclideanSpace ℝ (Fin d)),
    ‖p‖ = 1 → ‖q‖ = 1 → ‖p'‖ = 1 → ‖q'‖ = 1 →
    outer p + outer q = outer p' + outer q' →
    Unigroup.of (rayD p) + Unigroup.of (rayD q) = Unigroup.of (rayD p') + Unigroup.of (rayD q')

/-- Lemma 9: for unit vectors of `ℝ³`, `Σ pᵢpᵢᵀ = I + ttᵀ` implies `Σ [pᵢ] = 𝟏 + [t]`. -/
def Lemma9 : Prop :=
  ∀ (p : Fin 4 → E3) (t : E3), (∀ i, ‖p i‖ = 1) → ‖t‖ = 1 →
    ∑ i, outer (p i) = 1 + outer t →
    ∑ i, Unigroup.of (ray (p i)) = one + Unigroup.of (ray t)

/-- Six is the least number of rays in a signed sum that is a nonzero element of `ker π`. -/
def MinRays : Prop := IsLeast rayLengths 6

/-- Six is the least number of lines or planes in an expression `Σ εᵢ[Sᵢ] + n𝟏` that is a nonzero
element of `ker π`. -/
def MinLinesPlanes : Prop := IsLeast linePlaneLengths 6

/-! ## The minimum follows from (a) and (b) -/

theorem isLineOrPlane_ray {v : E3} (hv : v ≠ 0) : IsLineOrPlane (ray v) :=
  .inl (finrank_span_singleton hv)

/-- `k` is an expression of six rays. -/
theorem six_mem_rayLengths (h : TheoremCa) : 6 ∈ rayLengths := by
  have e : ∑ i, (![1, 1, 1, -1, -1, -1] : Fin 6 → ℤ) i •
      Unigroup.of (ray ((![!₂[2, √11, 2 * √3], !₂[2, √11, -(2 * √3)], !₂[4, -√11, 0],
        !₂[2, -√11, 2 * √3], !₂[2, -√11, -(2 * √3)], !₂[4, √11, 0]] : Fin 6 → E3) i)) = k := by
    simp [Fin.sum_univ_six, k, sub_eq_add_neg]
  refine ⟨_, _, ?_, ?_, e ▸ h.1, e ▸ h.2⟩
  · intro i h0
    have := congrArg (fun w : E3 => w 0) h0
    fin_cases i <;> simp at this
  · intro i
    fin_cases i <;> simp

/-- A sum of rays is an expression in lines or planes with `n = 0`. -/
theorem rayLengths_subset : rayLengths ⊆ linePlaneLengths := by
  rintro m ⟨v, ε, hv, hε, h, h'⟩
  exact ⟨fun i => ray (v i), ε, 0, fun i => isLineOrPlane_ray (hv i), hε, by simpa using h,
    by simpa using h'⟩

/-- (a) and (b) give the statement for rays and both minima. -/
theorem minimum_of (ha : TheoremCa) (hb : TheoremCb) :
    TheoremCbRays ∧ MinRays ∧ MinLinesPlanes := by
  have h6 := six_mem_rayLengths ha
  have hl : 6 ∈ lowerBounds linePlaneLengths := by
    rintro m ⟨S, ε, n, hS, hε, h, h'⟩
    by_contra hm
    exact h (hb (by omega) S hS ε hε n h')
  refine ⟨fun {m} hm v hv ε hε hx => ?_, ⟨h6, fun m hm => hl (rayLengths_subset hm)⟩,
    rayLengths_subset h6, hl⟩
  by_contra h
  exact absurd (hl (rayLengths_subset ⟨v, ε, hv, hε, h, hx⟩)) (by omega)

end HJS.SixRays
