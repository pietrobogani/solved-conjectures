import Hmps.Universal
import Hmps.Dual
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
General criteria for `I^c` and `I^h` of a synchronous game. These are the steps of the argument
for the 3-colouring game of `Hmps.Main`, stated for any `G : SynchronousGame I m`.
-/

namespace Hmps.Published

universe u v

variable {I : Type u} {m : ℕ}

/-- Operators respecting the rule of `G`: in each row idempotents summing to `1`, and a product
vanishes where the rule is false. -/
structure IsStrategy {R : Type*} [Ring R] (G : SynchronousGame I m) (p : I → Fin m → R) :
    Prop where
  idem : ∀ v a, p v a * p v a = p v a
  sum_one : ∀ v, ∑ a, p v a = 1
  zero : ∀ v w a b, G.rule v w a b = false → p v a * p w b = 0

/-- The projections of one question are orthogonal, since `G` is synchronous. -/
theorem IsStrategy.orth {R : Type*} [Ring R] {G : SynchronousGame I m} {p : I → Fin m → R}
    (hp : IsStrategy G p) (v : I) (a b : Fin m) (hab : a ≠ b) : p v a * p v b = 0 :=
  hp.zero v v a b (G.sync v a b hab)

variable (G : SynchronousGame I m)

/-! ## `I^c` -/

/-- If `w w* ∈ I(G)` then `w ∈ I^c(G)`. -/
theorem mem_Ic_of_mul_star_self_mem {w : Alg I m} (hw : w * star w ∈ G.ideal) :
    w ∈ SynchronousGame.Ic.{v} G := by
  refine mem_representationIdeal.2 fun H _ _ _ π hπ => ?_
  have h := hπ _ hw
  rw [map_mul, map_star] at h
  exact (CStarRing.mul_star_self_eq_zero_iff _).1 h

/-! ## `I^h`, through representations over the dual numbers -/

section Dual

variable {n : Type*} [Fintype n] [DecidableEq n]
  (ρ : Alg I m →⋆ₐ[ℂ] DualNumber (Matrix n n ℂ))

/-- A representation over dual matrices that kills `I(G)` also kills `I^h(G)`. -/
theorem Ih_le_ker (h0 : ∀ x ∈ G.ideal, ρ x = 0) : G.Ih ≤ TwoSidedIdeal.ker ρ := by
  refine (isLeast_hereditaryIdeal G.ideal).2
    ⟨fun x hx => (TwoSidedIdeal.mem_ker ρ).2 (h0 x hx), fun x hx => ?_,
      isHereditary_iff.2 fun f h hf hh hV => ?_⟩
  · have hx : ρ x = 0 := (TwoSidedIdeal.mem_ker ρ).1 hx
    exact (TwoSidedIdeal.mem_ker ρ).2 (by rw [map_star, hx, star_zero])
  · exact (TwoSidedIdeal.mem_ker ρ).2
      (Hmps.ker_hereditary ρ hf hh ((TwoSidedIdeal.mem_ker ρ).1 hV))

/-- An element not killed by such a representation is outside `I^h(G)`. -/
theorem not_mem_Ih_of_dual_hom (h0 : ∀ x ∈ G.ideal, ρ x = 0) {w : Alg I m} (hw : ρ w ≠ 0) :
    w ∉ G.Ih :=
  fun h => hw ((TwoSidedIdeal.mem_ker ρ).1 (Ih_le_ker G ρ h0 h))

/-- It is also outside the smallest hereditary self-adjoint subspace containing `I(G)`. -/
theorem not_mem_hereditarySubspace_of_dual_hom (h0 : ∀ x ∈ G.ideal, ρ x = 0) {w : Alg I m}
    (hw : ρ w ≠ 0) : w ∉ hereditarySubspace G.ideal :=
  fun h => not_mem_Ih_of_dual_hom G ρ h0 hw (hereditarySubspace_subset _ h)

/-- The constant part of such a representation is a matrix representation that kills `I(G)`. -/
theorem exists_matrix_hom_of_dual_hom (h0 : ∀ x ∈ G.ideal, ρ x = 0) :
    ∃ π : Alg I m →⋆ₐ[ℂ] Matrix n n ℂ, ∀ x ∈ G.ideal, π x = 0 :=
  ⟨Hmps.dualFst.comp ρ, fun x hx => by simp [h0 x hx]⟩

end Dual

/-- A matrix representation of positive dimension that kills `I(G)` makes both ideals proper. -/
theorem ideals_ne_top_of_matrix_hom {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (π : Alg I m →⋆ₐ[ℂ] Matrix n n ℂ) (h0 : ∀ x ∈ G.ideal, π x = 0) :
    G.Ih ≠ ⊤ ∧ SynchronousGame.Ic.{v} G ≠ ⊤ := by
  have hc : SynchronousGame.Ic.{v} G ≠ ⊤ := by
    intro h
    let J := ULift.{v} (Fin (Fintype.card n))
    let f : n ≃ J := (Fintype.equivFin n).trans Equiv.ulift.symm
    let r : Matrix n n ℂ →⋆ₐ[ℂ] Matrix J J ℂ :=
      { (Matrix.reindexAlgEquiv ℂ ℂ f).toAlgHom with
        map_star' := fun M => (Matrix.conjTranspose_reindex f f M).symm }
    let t : Matrix J J ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J) :=
      (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ)).toStarAlgHom
    let σ := t.comp (r.comp π)
    have h1 : (1 : Alg I m) ∈ SynchronousGame.Ic.{v} G := h ▸ trivial
    have h2 := mem_representationIdeal.1 h1 (EuclideanSpace ℂ J) σ fun x hx => by
      change t (r (π x)) = 0
      rw [h0 x hx, map_zero, map_zero]
    rw [map_one] at h2
    have : Nonempty J := ⟨f (Classical.arbitrary n)⟩
    exact one_ne_zero h2
  refine ⟨fun h => hc (top_le_iff.1 ?_), hc⟩
  rw [← h]
  exact G.Ih_le_Ic

/-- A representation over dual matrices of positive dimension that kills `I(G)` makes both ideals
proper. -/
theorem ideals_ne_top_of_dual_hom {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ : Alg I m →⋆ₐ[ℂ] DualNumber (Matrix n n ℂ)) (h0 : ∀ x ∈ G.ideal, ρ x = 0) :
    G.Ih ≠ ⊤ ∧ SynchronousGame.Ic.{v} G ≠ ⊤ := by
  obtain ⟨π, hπ⟩ := exists_matrix_hom_of_dual_hom G ρ h0
  exact ideals_ne_top_of_matrix_hom G π hπ

/-! ## From strategies to `I(G)` -/

/-- The quotient map `ℂ[F(I, m)] → ℂ[F(I, m)] / I(G)`. -/
noncomputable def quotientHom : Alg I m →+* G.ideal.ringCon.Quotient := G.ideal.ringCon.mk'

theorem quotientHom_surjective : Function.Surjective (quotientHom G) :=
  G.ideal.ringCon.mk'_surjective

theorem quotientHom_eq_zero (x : Alg I m) : quotientHom G x = 0 ↔ x ∈ G.ideal := by
  rw [TwoSidedIdeal.mem_iff]
  exact G.ideal.ringCon.eq

/-- The quotient by `I(G)` has no 2-torsion. -/
theorem quotient_two_torsion_free (a : G.ideal.ringCon.Quotient) (ha : a + a = 0) : a = 0 := by
  obtain ⟨x, rfl⟩ := quotientHom_surjective G a
  rw [← map_add, quotientHom_eq_zero] at ha
  rw [quotientHom_eq_zero]
  have : algebraMap ℂ (Alg I m) (1 / 2) * (x + x) = x := by
    rw [← Algebra.smul_def, ← two_smul ℂ x, smul_smul]
    norm_num
  rw [← this]
  exact G.ideal.mul_mem_left _ _ ha

/-- The classes of the `e_{v,a}` modulo `I(G)` form a strategy. -/
theorem isStrategy_quotientHom [NeZero m] :
    IsStrategy G fun v a => quotientHom G (e v a) where
  idem v a := by rw [← map_mul, (isStarProjection_e v a).isIdempotentElem.eq]
  sum_one v := by rw [← map_sum, sum_e, map_one]
  zero v w a b h := by
    rw [← map_mul, quotientHom_eq_zero]
    exact G.isLeast_ideal.1.1 ⟨v, w, a, b, h, rfl⟩

/-- Transfer: what vanishes for all strategies in rings without 2-torsion lies in `I(G)`. -/
theorem mem_ideal_of_forall_strategy [NeZero m] {x : Alg I m}
    (h : ∀ (R : Type u) [Ring R] (π : Alg I m →+* R), (∀ a : R, a + a = 0 → a = 0) →
      IsStrategy G (fun v a => π (e v a)) → π x = 0) : x ∈ G.ideal :=
  (quotientHom_eq_zero G x).1
    (h _ (quotientHom G) (quotient_two_torsion_free G) (isStrategy_quotientHom G))

/-! ## From self-adjoint strategies to representations -/

/-- A self-adjoint strategy in a complex `*`-algebra gives a representation that kills `I(G)`. -/
theorem exists_hom_of_strategy [NeZero m] {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {p : I → Fin m → B} (hp : IsStrategy G p)
    (hsa : ∀ v a, star (p v a) = p v a) :
    ∃ ρ : Alg I m →⋆ₐ[ℂ] B, (∀ v a, ρ (e v a) = p v a) ∧ ∀ x ∈ G.ideal, ρ x = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_starAlgHom p hsa hp.idem hp.orth hp.sum_one
  refine ⟨ρ, hρ, G.map_eq_zero ρ fun v w a b h => ?_⟩
  rw [map_mul, hρ, hρ]
  exact hp.zero v w a b h

end Hmps.Published
