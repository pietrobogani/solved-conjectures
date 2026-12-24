import Hmps.Universal
import Hmps.Readout
import Hmps.Model
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
Obligation O7: `I^c ≠ I^h` for the 3-colouring game of the graph with 99 vertices
(HMPS Problem 3.14 has a negative answer).
-/

namespace Hmps.Published

universe v

/-- The representation of the game by the dimension-8 model over dual numbers. -/
theorem exists_model_hom : ∃ ρ : Alg (Fin 99) 3 →⋆ₐ[ℂ] DualNumber (Matrix (Fin 8) (Fin 8) ℂ),
    (∀ x ∈ game.ideal, ρ x = 0) ∧ ρ w ≠ 0 := by
  obtain ⟨ρ, hρ, h0⟩ := exists_hom_of_colouring Hmps.Model.pModel
    Hmps.Model.pModel_isQuantumColouring Hmps.Model.pModel_star
  refine ⟨ρ, h0, ?_⟩
  rw [w, map_mul, map_mul, hρ, hρ, hρ]
  exact Hmps.Model.pModel_word_ne_zero

theorem w_not_mem_Ih : w ∉ game.Ih := by
  obtain ⟨ρ, h0, hw⟩ := exists_model_hom
  have hle : game.Ih ≤ TwoSidedIdeal.ker ρ := by
    refine (isLeast_hereditaryIdeal game.ideal).2
      ⟨fun x hx => (TwoSidedIdeal.mem_ker ρ).2 (h0 x hx), fun x hx => ?_,
        isHereditary_iff.2 fun f h hf hh hV => ?_⟩
    · have hx : ρ x = 0 := (TwoSidedIdeal.mem_ker ρ).1 hx
      exact (TwoSidedIdeal.mem_ker ρ).2 (by rw [map_star, hx, star_zero])
    · exact (TwoSidedIdeal.mem_ker ρ).2
        (Hmps.ker_hereditary ρ hf hh ((TwoSidedIdeal.mem_ker ρ).1 hV))
  exact fun h => hw ((TwoSidedIdeal.mem_ker ρ).1 (hle h))

/-- The adjoint of a word in three self-adjoint letters is the reversed word. Stated for any
`*`-ring, because `Alg` carries two syntactically different multiplication instances. -/
theorem star_word {R : Type*} [Semiring R] [StarRing R] {a b c : R} (ha : star a = a)
    (hb : star b = b) (hc : star c = c) : star (a * b * c) = c * b * a := by
  rw [star_mul, star_mul, ha, hb, hc, mul_assoc]

/-- **Further claim 1**, first part: `w w* ∈ I(G)`. -/
theorem w_mul_star_w_mem : w * star w ∈ game.ideal := by
  let c := game.ideal.ringCon
  let π : Alg (Fin 99) 3 →+* c.Quotient := c.mk'
  have hπ (x : Alg (Fin 99) 3) : π x = 0 ↔ x ∈ game.ideal := by
    rw [TwoSidedIdeal.mem_iff]
    exact c.eq
  have h2 : ∀ a : c.Quotient, a + a = 0 → a = 0 := by
    intro a ha
    obtain ⟨x, rfl⟩ : ∃ x, π x = a := c.mk'_surjective a
    rw [← map_add, hπ] at ha
    rw [hπ]
    have : algebraMap ℂ (Alg (Fin 99) 3) (1 / 2) * (x + x) = x := by
      rw [← Algebra.smul_def, ← two_smul ℂ x, smul_smul]
      norm_num
    rw [← this]
    exact game.ideal.mul_mem_left _ _ ha
  have gen0 (v z : Fin 99) (a b : Fin 3) (h : game.rule v z a b = false) :
      π (e v a) * π (e z b) = 0 := by
    rw [← map_mul, hπ]
    exact game.isLeast_ideal.1.1 ⟨v, z, a, b, h, rfl⟩
  have hp : IsQuantumColouring Hmps.graph fun v a => π (e v a) := by
    constructor
    · intro v a
      rw [← map_mul, (isStarProjection_e v a).isIdempotentElem.eq]
    · intro v a b hab
      exact gen0 v v a b (by simp [game, colouringGame, hab])
    · intro v
      rw [← map_sum, sum_e, map_one]
    · intro v z a hadj
      exact gen0 v z a a (by simp [game, colouringGame, hadj])
  have h := Hmps.readout h2 hp
  have hs : star w = e 64 2 * e 83 1 * e 1 1 :=
    star_word (isStarProjection_e 1 1).isSelfAdjoint.star_eq
      (isStarProjection_e 83 1).isSelfAdjoint.star_eq
      (isStarProjection_e 64 2).isSelfAdjoint.star_eq
  rw [← hπ, hs, w]
  simpa only [map_mul] using h

theorem w_mem_Ic : w ∈ SynchronousGame.Ic.{v} game := by
  refine mem_representationIdeal.2 fun H _ _ _ π hπ => ?_
  have h := hπ _ w_mul_star_w_mem
  rw [map_mul, map_star] at h
  exact (CStarRing.mul_star_self_eq_zero_iff _).1 h

/-- **Main theorem.** `w` lies in `I^c` (over the Hilbert spaces of any universe) and not in
`I^h`. -/
theorem main : w ∈ SynchronousGame.Ic.{v} game ∧ w ∉ game.Ih :=
  ⟨w_mem_Ic, w_not_mem_Ih⟩

theorem Ic_ne_Ih : SynchronousGame.Ic.{v} game ≠ game.Ih := fun h =>
  main.{v}.2 (h ▸ main.{v}.1)

/-- **Problem 3.14** has a negative answer. -/
theorem problem_3_14 : ¬ ∀ (I : Type) [Fintype I] (m : ℕ) [NeZero m] (G : SynchronousGame I m),
    SynchronousGame.Ic.{v} G = G.Ih := fun h => Ic_ne_Ih.{v} (h (Fin 99) 3 game)

/-- **Further claim 1**: `I^h` is not real radical. With `a = w*`, `a*a ∈ I^h` and `a ∉ I^h`. -/
theorem star_w_not_realRadical :
    star (star w) * star w ∈ game.Ih ∧ star w ∉ game.Ih := by
  refine ⟨by rw [star_star]; exact game.ideal_le_Ih w_mul_star_w_mem, fun h => w_not_mem_Ih ?_⟩
  have h' : star (star w) ∈ game.Ih := (isLeast_hereditaryIdeal game.ideal).1.2.1 _ h
  rwa [star_star] at h'

/-- **Further claim 2**: `w` is outside the smallest hereditary self-adjoint subspace. -/
theorem w_not_mem_hereditarySubspace : w ∉ hereditarySubspace game.ideal := fun h =>
  w_not_mem_Ih (hereditarySubspace_subset _ h)

/-- **Further claim 3**, representation: a unital *-homomorphism into a nonzero full matrix
algebra that kills `I(G)`. -/
theorem exists_matrix_hom : ∃ n : ℕ, 0 < n ∧
    ∃ π : Alg (Fin 99) 3 →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x ∈ game.ideal, π x = 0 := by
  obtain ⟨ρ, h0, -⟩ := exists_model_hom
  exact ⟨8, by norm_num, Hmps.dualFst.comp ρ, fun x hx => by simp [h0 x hx]⟩

/-- **Further claim 3**: both ideals are proper. -/
theorem ideals_proper : game.Ih ≠ ⊤ ∧ SynchronousGame.Ic.{v} game ≠ ⊤ := by
  refine ⟨fun h => w_not_mem_Ih (h ▸ trivial), fun h => ?_⟩
  obtain ⟨ρ, h0, -⟩ := exists_model_hom
  let J := ULift.{v} (Fin 8)
  let f : Fin 8 ≃ J := Equiv.ulift.symm
  let r : Matrix (Fin 8) (Fin 8) ℂ →⋆ₐ[ℂ] Matrix J J ℂ :=
    { (Matrix.reindexAlgEquiv ℂ ℂ f).toAlgHom with
      map_star' := fun M => (Matrix.conjTranspose_reindex f f M).symm }
  let t : Matrix J J ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J) :=
    (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ)).toStarAlgHom
  let σ := t.comp (r.comp (Hmps.dualFst.comp ρ))
  have h1 : (1 : Alg (Fin 99) 3) ∈ SynchronousGame.Ic.{v} game := h ▸ trivial
  have h2 := mem_representationIdeal.1 h1 (EuclideanSpace ℂ J) σ fun x hx => by
    change t (r (Hmps.dualFst (ρ x))) = 0
    rw [h0 x hx, map_zero, map_zero, map_zero]
  rw [map_one] at h2
  have : Nonempty J := ⟨⟨0⟩⟩
  exact one_ne_zero h2

end Hmps.Published
