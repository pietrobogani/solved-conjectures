import Faross.Defs
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.CStarAlgebra.Spectrum

open scoped ENNReal Pointwise

set_option autoImplicit false

/-! Existence of the universal C⋆-algebras of Def. 3.5 and Def. 2.22.
The generators are taken in the bounded product over all norm profiles `x ↦ ‖x(q)‖` of solutions
`q` on the free algebra; their closed star subalgebra has the universal property. -/

namespace Faross

noncomputable section

private def generated {J D : Type*} [CStarAlgebra D] (g : J → D) :
    StarSubalgebra ℂ D :=
  (StarAlgebra.adjoin ℂ (Set.range g)).topologicalClosure

local instance generatedClosed {J D : Type*} [CStarAlgebra D] (g : J → D) :
    IsClosed (generated g : Set D) :=
  StarSubalgebra.isClosed_topologicalClosure _

local instance generatedCStar {J D : Type*} [CStarAlgebra D] (g : J → D) :
    CStarAlgebra (generated g) :=
  StarSubalgebra.cstarAlgebra _

private def generator {J D : Type*} [CStarAlgebra D] (g : J → D) (j : J) :
    generated g :=
  ⟨g j, (StarAlgebra.adjoin ℂ (Set.range g)).le_topologicalClosure
    (StarAlgebra.subset_adjoin ℂ _ ⟨j, rfl⟩)⟩

private theorem free_ext {J D : Type*} [CStarAlgebra D]
    {f k : FreeAlgebra ℂ J →ₐ[ℂ] D}
    (h : ∀ j, f (FreeAlgebra.ι ℂ j) = k (FreeAlgebra.ι ℂ j)) : f = k := by
  apply FreeAlgebra.hom_ext
  funext j
  exact h j

private theorem lift_natural {J D D' : Type*} [CStarAlgebra D] [CStarAlgebra D']
    (f : D →ₐ[ℂ] D') (g : J → D) (x : FreeAlgebra ℂ J) :
    f (FreeAlgebra.lift ℂ g x) = FreeAlgebra.lift ℂ (fun j => f (g j)) x := by
  have h : f.comp (FreeAlgebra.lift ℂ g) =
      FreeAlgebra.lift ℂ (fun j => f (g j)) := by
    apply free_ext
    intro j
    simp
  exact DFunLike.congr_fun h x

private theorem lift_range_selfAdjoint {J D : Type*} [CStarAlgebra D]
    (g : J → D) (hg : ∀ j, star (g j) = g j) :
    Set.range (FreeAlgebra.lift ℂ g) =
      (StarAlgebra.adjoin ℂ (Set.range g) : Set D) := by
  have hs : star (Set.range g) ⊆ Set.range g := by
    intro a ha
    change star a ∈ Set.range g at ha
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, calc
      g j = star (g j) := (hg j).symm
      _ = a := by rw [hj, star_star]⟩
  have h : (StarAlgebra.adjoin ℂ (Set.range g)).toSubalgebra =
      (FreeAlgebra.lift ℂ g).range := by
    rw [StarAlgebra.adjoin_toSubalgebra, Set.union_eq_left.mpr hs,
      Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  exact (congrArg (fun S : Subalgebra ℂ D => (S : Set D)) h).symm

private def genEval {J D : Type*} [CStarAlgebra D] (g : J → D) :
    FreeAlgebra ℂ J →ₐ[ℂ] generated g :=
  FreeAlgebra.lift ℂ (generator g)

private theorem genEval_coe {J D : Type*} [CStarAlgebra D] (g : J → D)
    (x : FreeAlgebra ℂ J) :
    (genEval g x : D) = FreeAlgebra.lift ℂ g x :=
  lift_natural (generated g).subtype.toAlgHom (generator g) x

private theorem genEval_dense {J D : Type*} [CStarAlgebra D]
    (g : J → D) (hg : ∀ j, star (g j) = g j) :
    DenseRange (genEval g) := by
  have hr :
      (Subtype.val : generated g → D) '' Set.range (genEval g) =
        Set.range (FreeAlgebra.lift ℂ g) := by
    ext d
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (genEval_coe g x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨genEval g x, ⟨x, rfl⟩, genEval_coe g x⟩
  have hc : closure (Set.range (genEval g)) =
      (Subtype.val : generated g → D) ⁻¹'
        closure ((Subtype.val : generated g → D) '' Set.range (genEval g)) := by
    exact Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image _
  intro a
  rw [hc, hr, lift_range_selfAdjoint g hg]
  change (a : D) ∈ closure (StarAlgebra.adjoin ℂ (Set.range g) : Set D)
  rw [← StarSubalgebra.topologicalClosure_coe]
  exact a.property

private theorem hom_continuous {D D' : Type*} [CStarAlgebra D] [CStarAlgebra D']
    (f : D →⋆ₐ[ℂ] D') : Continuous f := by
  have h : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hb : ‖f (x - y)‖ ≤ ‖x - y‖ :=
      NonUnitalStarAlgHom.norm_apply_le f.toNonUnitalStarAlgHom (x - y)
    simpa only [map_sub, dist_eq_norm, NNReal.coe_one, one_mul] using hb
  exact h.continuous

private theorem hom_ext_generators {J D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (g : J → D) (hg : ∀ j, star (g j) = g j)
    {f k : generated g →⋆ₐ[ℂ] B}
    (h : ∀ j, f (generator g j) = k (generator g j)) : f = k := by
  have hh : f.toAlgHom.comp (genEval g) = k.toAlgHom.comp (genEval g) := by
    apply free_ext
    intro j
    simpa [genEval] using h j
  have hc : IsClosed {a : generated g | f a = k a} :=
    isClosed_eq (hom_continuous f) (hom_continuous k)
  have hs : Set.range (genEval g) ⊆ {a : generated g | f a = k a} := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hh x
  ext a
  exact closure_minimal hs hc (genEval_dense g hg a)

local instance lpCStar {I : Type*} (D : I → Type*)
    [∀ i, CStarAlgebra (D i)] [∀ i, Nontrivial (D i)] :
    CStarAlgebra (lp D ∞) where

private def boundedFamily {I : Type*} {D : I → Type*} [∀ i, CStarAlgebra (D i)]
    (a : ∀ i, D i) (ha : ∀ i, ‖a i‖ ≤ 1) : lp D ∞ := by
  refine ⟨a, ?_⟩
  have hb : BddAbove (Set.range (fun i => ‖a i‖)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ha i
  exact memℓp_infty_iff.mpr hb

private def lpCoordinate {I : Type*} {D : I → Type*}
    [∀ i, CStarAlgebra (D i)] [∀ i, Nontrivial (D i)] (i : I) :
    lp D ∞ →⋆ₐ[ℂ] D i where
  toFun a := a i
  map_one' := rfl
  map_mul' a b := rfl
  map_zero' := by rfl
  map_add' a b := rfl
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' a := rfl

private theorem magic_of_coordinates {X D I : Type*} {T : I → Type*} [Fintype X] [CStarAlgebra D]
    [∀ i, CStarAlgebra (T i)] (f : ∀ i, D →⋆ₐ[ℂ] T i)
    (hf : ∀ a b : D, (∀ i, f i a = f i b) → a = b) (p : Matrix X X D)
    (hp : ∀ i, IsMagicUnitary (p.map (f i))) : IsMagicUnitary p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    apply hf
    intro i
    simpa only [map_mul, Matrix.map_apply] using (hp i).idem x y
  · intro x y
    apply hf
    intro i
    simpa only [map_star, Matrix.map_apply] using (hp i).selfAdjoint x y
  · intro x
    apply hf
    intro i
    simpa only [map_sum, map_one, Matrix.map_apply] using (hp i).row_sum x
  · intro y
    apply hf
    intro i
    simpa only [map_sum, map_one, Matrix.map_apply] using (hp i).col_sum y

private theorem rel_of_coordinates {V E D I : Type*} {T : I → Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [CStarAlgebra D]
    [∀ i, CStarAlgebra (T i)] (Γ : Hypergraph V E)
    (f : ∀ i, D →⋆ₐ[ℂ] T i)
    (hf : ∀ a b : D, (∀ i, f i a = f i b) → a = b)
    (v : Matrix V V D) (e : Matrix E E D)
    (h : ∀ i, Γ.Rel (v.map (f i)) (e.map (f i))) : Γ.Rel v e := by
  have intertwine (m : Matrix V E ℂ)
      (hm : ∀ i, m.map (algebraMap ℂ (T i)) * e.map (f i) =
        v.map (f i) * m.map (algebraMap ℂ (T i))) :
      m.map (algebraMap ℂ D) * e = v * m.map (algebraMap ℂ D) := by
    ext x y
    apply hf
    intro i
    have hi := congrArg (fun M : Matrix V E (T i) => M x y) (hm i)
    change
      (m.map (algebraMap ℂ (T i)) * e.map (f i)) x y =
        (v.map (f i) * m.map (algebraMap ℂ (T i))) x y at hi
    simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
      AlgHomClass.commutes] using hi
  exact ⟨magic_of_coordinates f hf v (fun i => (h i).vertex),
    magic_of_coordinates f hf e (fun i => (h i).edge),
    intertwine Γ.sourceMatrix (fun i => (h i).source),
    intertwine Γ.rangeMatrix (fun i => (h i).range)⟩

private def firstHom (D B : Type*) [CStarAlgebra D] [CStarAlgebra B] :
    D × B →⋆ₐ[ℂ] D where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private def secondHom (D B : Type*) [CStarAlgebra D] [CStarAlgebra B] :
    D × B →⋆ₐ[ℂ] B where
  toFun := Prod.snd
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private theorem pair_first_eval {J D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (g : J → D) (b : J → B) (x : FreeAlgebra ℂ J) :
    (genEval (fun j => (g j, b j)) x : D × B).1 = (genEval g x : D) := by
  rw [genEval_coe, genEval_coe]
  exact lift_natural (firstHom D B).toAlgHom (fun j => (g j, b j)) x

private theorem pair_second_eval {J D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (g : J → D) (b : J → B) (x : FreeAlgebra ℂ J) :
    (genEval (fun j => (g j, b j)) x : D × B).2 = FreeAlgebra.lift ℂ b x := by
  rw [genEval_coe]
  exact lift_natural (secondHom D B).toAlgHom (fun j => (g j, b j)) x

private def firstProjection {J D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (g : J → D) (b : J → B)
    (hp : ∀ j, star (g j, b j) = (g j, b j)) :
    generated (fun j => (g j, b j)) →⋆ₐ[ℂ] generated g := by
  let f := (firstHom D B).comp (generated (fun j => (g j, b j))).subtype
  refine f.codRestrict (generated g) ?_
  have hc : IsClosed {a | f a ∈ (generated g : Set D)} :=
    (generatedClosed g).preimage (hom_continuous f)
  have hs : Set.range (genEval (fun j => (g j, b j))) ⊆
      {a | f a ∈ (generated g : Set D)} := by
    rintro _ ⟨x, rfl⟩
    change (genEval (fun j => (g j, b j)) x : D × B).1 ∈ (generated g : Set D)
    rw [pair_first_eval]
    exact (genEval g x).property
  intro a
  exact closure_minimal hs hc (genEval_dense (fun j => (g j, b j)) hp a)

private theorem firstProjection_eval {J D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (g : J → D) (b : J → B) (hp : ∀ j, star (g j, b j) = (g j, b j))
    (x : FreeAlgebra ℂ J) :
    firstProjection g b hp (genEval (fun j => (g j, b j)) x) = genEval g x :=
  Subtype.ext (pair_first_eval g b x)

private theorem firstProjection_isometry {J D B : Type*}
    [CStarAlgebra D] [CStarAlgebra B] (g : J → D) (b : J → B)
    (hp : ∀ j, star (g j, b j) = (g j, b j))
    (hbound : ∀ x : FreeAlgebra ℂ J,
      ‖FreeAlgebra.lift ℂ b x‖ ≤ ‖FreeAlgebra.lift ℂ g x‖) :
    Isometry (firstProjection g b hp) := by
  let π := firstProjection g b hp
  have hc : IsClosed {a | ‖π a‖ = ‖a‖} :=
    isClosed_eq (hom_continuous π).norm continuous_norm
  have hs : Set.range (genEval (fun j => (g j, b j))) ⊆ {a | ‖π a‖ = ‖a‖} := by
    rintro _ ⟨x, rfl⟩
    change ‖firstProjection g b hp (genEval (fun j => (g j, b j)) x)‖ =
      ‖genEval (fun j => (g j, b j)) x‖
    rw [firstProjection_eval]
    change ‖(genEval g x : D)‖ =
      max ‖(genEval (fun j => (g j, b j)) x : D × B).1‖
          ‖(genEval (fun j => (g j, b j)) x : D × B).2‖
    rw [pair_first_eval, pair_second_eval, genEval_coe]
    exact (max_eq_left (hbound x)).symm
  have hn : ∀ a, ‖π a‖ = ‖a‖ := fun a =>
    closure_minimal hs hc (genEval_dense (fun j => (g j, b j)) hp a)
  refine Isometry.of_dist_eq (fun x y => ?_)
  change dist (π x) (π y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]

private theorem firstProjection_surjective {J D B : Type*}
    [CStarAlgebra D] [CStarAlgebra B] (g : J → D) (b : J → B)
    (hg : ∀ j, star (g j) = g j)
    (hp : ∀ j, star (g j, b j) = (g j, b j))
    (hi : Isometry (firstProjection g b hp)) :
    Function.Surjective (firstProjection g b hp) := by
  have hc : IsClosed (Set.range (firstProjection g b hp)) :=
    hi.isClosedEmbedding.isClosed_range
  have hs : Set.range (genEval g) ⊆ Set.range (firstProjection g b hp) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨genEval (fun j => (g j, b j)) x, firstProjection_eval g b hp x⟩
  intro a
  exact closure_minimal hs hc (genEval_dense g hg a)

private abbrev Labels (V E : Type*) := (V × V) ⊕ (E × E)

private def entries {V E B : Type*} (v : Matrix V V B) (e : Matrix E E B) :
    Labels V E → B :=
  Sum.elim (fun p => v p.1 p.2) (fun p => e p.1 p.2)

private theorem entries_selfAdjoint {V E B : Type*}
    [Fintype V] [Fintype E] [CStarAlgebra B]
    {v : Matrix V V B} {e : Matrix E E B}
    (hv : IsMagicUnitary v) (he : IsMagicUnitary e) (j : Labels V E) :
    star (entries v e j) = entries v e j := by
  cases j with
  | inl p => exact hv.selfAdjoint p.1 p.2
  | inr p => exact he.selfAdjoint p.1 p.2

private theorem entries_norm_le {V E B : Type*}
    [Fintype V] [Fintype E] [CStarAlgebra B]
    {v : Matrix V V B} {e : Matrix E E B}
    (hv : IsMagicUnitary v) (he : IsMagicUnitary e) (j : Labels V E) :
    ‖entries v e j‖ ≤ 1 := by
  have hi : entries v e j * entries v e j = entries v e j := by
    cases j with
    | inl p => exact hv.idem p.1 p.2
    | inr p => exact he.idem p.1 p.2
  have hs := entries_selfAdjoint hv he j
  apply IsStarProjection.norm_le
  exact ⟨hi, hs⟩

universe w

private structure Solution {V E : Type w} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : Hypergraph V E) where
  carrier : Type w
  cstar : CStarAlgebra carrier
  nontrivial : Nontrivial carrier
  vertex : Matrix V V carrier
  edge : Matrix E E carrier
  rel : letI := cstar; Γ.Rel vertex edge

private def solutionNorm {V E : Type w} [Fintype V] [DecidableEq V] [Fintype E]
    {Γ : Hypergraph V E} (s : Solution Γ) : FreeAlgebra ℂ (Labels V E) → ℝ :=
  letI := s.cstar
  fun x => ‖FreeAlgebra.lift ℂ (entries s.vertex s.edge) x‖

theorem exists_isUniversal.{u} {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : Hypergraph V E) : ∃ (A : Type u) (_ : CStarAlgebra A) (uV : Matrix V V A) (uE : Matrix E E A),
      Γ.IsUniversal.{u, u} uV uE := by
  classical
  let J := Labels V E
  let F := FreeAlgebra ℂ J
  let I : Type u := {N : F → ℝ // ∃ s : Solution Γ, N = solutionNorm s}
  let s (i : I) : Solution Γ := Classical.choose i.property
  have hs (i : I) : i.val = solutionNorm (s i) :=
    Classical.choose_spec i.property
  let D (i : I) := (s i).carrier
  let (i : I) : CStarAlgebra (D i) := (s i).cstar
  let (i : I) : Nontrivial (D i) := (s i).nontrivial
  let L := lp D ∞
  let a (j : J) (i : I) : D i := entries (s i).vertex (s i).edge j
  let g (j : J) : L := boundedFamily (a j) (fun i =>
    entries_norm_le (s i).rel.vertex (s i).rel.edge j)
  have hg (j : J) : star (g j) = g j := by
    apply Subtype.ext
    funext i
    change star (a j i) = a j i
    exact entries_selfAdjoint (s i).rel.vertex (s i).rel.edge j
  let A := generated g
  let uV : Matrix V V A := fun x y => generator g (Sum.inl (x, y))
  let uE : Matrix E E A := fun x y => generator g (Sum.inr (x, y))
  have hL : Γ.Rel (fun x y => g (Sum.inl (x, y)))
      (fun x y => g (Sum.inr (x, y))) := by
    refine rel_of_coordinates Γ (lpCoordinate (D := D)) ?_ _ _ ?_
    · intro x y h
      apply Subtype.ext
      funext i
      exact h i
    · intro i
      exact (s i).rel
  refine ⟨A, inferInstance, uV, uE, ?_, ?_⟩
  · refine rel_of_coordinates Γ (fun _ : Unit => (generated g).subtype)
      ?_ uV uE ?_
    · intro x y h
      exact Subtype.ext (h ())
    · intro _
      exact hL
  · intro B _ qV qE hq
    rcases subsingleton_or_nontrivial B with hB | hB
    · let : Subsingleton B := hB
      let f : A →⋆ₐ[ℂ] B :=
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _
          map_star' := fun _ => Subsingleton.elim _ _ }
      refine ⟨f, ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩, ?_⟩
      intro k _
      ext x
      exact Subsingleton.elim _ _
    · let : Nontrivial B := hB
      let t : Solution Γ := ⟨B, inferInstance, hB, qV, qE, hq⟩
      let b : J → B := entries qV qE
      let i₀ : I := ⟨solutionNorm t, ⟨t, rfl⟩⟩
      have hb (x : F) : ‖FreeAlgebra.lift ℂ b x‖ ≤ ‖FreeAlgebra.lift ℂ g x‖ := by
        have he :
            (FreeAlgebra.lift ℂ g x : L) i₀ =
              FreeAlgebra.lift ℂ (entries (s i₀).vertex (s i₀).edge) x :=
          lift_natural (lpCoordinate (D := D) i₀).toAlgHom g x
        have hn : ‖FreeAlgebra.lift ℂ b x‖ =
            ‖(FreeAlgebra.lift ℂ g x : L) i₀‖ := by
          rw [he]
          exact congrFun (hs i₀) x
        rw [hn]
        exact lp.norm_apply_le_norm (by simp) _ _
      have hp (j : J) : star (g j, b j) = (g j, b j) :=
        Prod.ext (hg j) (entries_selfAdjoint hq.vertex hq.edge j)
      let C := generated (fun j => (g j, b j))
      let π : C →⋆ₐ[ℂ] A := firstProjection g b hp
      have hi : Isometry π := firstProjection_isometry g b hp hb
      let e := StarAlgEquiv.ofBijective π
        ⟨hi.injective, firstProjection_surjective g b hg hp hi⟩
      let f : A →⋆ₐ[ℂ] B :=
        ((secondHom L B).comp (generated (fun j => (g j, b j))).subtype).comp
          e.symm.toStarAlgHom
      have hf (j : J) : f (generator g j) = b j := by
        have hinv : e.symm (generator g j) = generator (fun j => (g j, b j)) j := by
          apply e.injective
          refine (e.apply_symm_apply _).trans ?_
          exact Subtype.ext rfl
        change (e.symm (generator g j) : L × B).2 = b j
        rw [hinv]
        rfl
      refine ⟨f, ⟨fun x y => hf (Sum.inl (x, y)), fun x y => hf (Sum.inr (x, y))⟩, ?_⟩
      intro k hk
      apply hom_ext_generators g hg
      intro j
      rw [hf]
      cases j with
      | inl p => exact hk.1 p.1 p.2
      | inr p => exact hk.2 p.1 p.2

theorem exists_isUniversalMagic.{u} (X : Type u) [Fintype X] [DecidableEq X] :
    ∃ (A : Type u) (_ : CStarAlgebra A) (p : Matrix X X A), IsUniversalMagic.{u, u} p := by
  classical
  let Γ : Hypergraph X PEmpty.{u+1} := ⟨PEmpty.elim, PEmpty.elim⟩
  obtain ⟨A, hA, p, e, h⟩ := exists_isUniversal Γ
  let : CStarAlgebra A := hA
  refine ⟨A, hA, p, h.1.vertex, ?_⟩
  intro B _ q hq
  let d : Matrix PEmpty.{u+1} PEmpty.{u+1} B := fun i _ => PEmpty.elim i
  have hd : IsMagicUnitary d :=
    ⟨fun i _ => PEmpty.elim i, fun i _ => PEmpty.elim i,
      fun i => PEmpty.elim i, fun i => PEmpty.elim i⟩
  have hr : Γ.Rel q d := by
    refine ⟨hq, hd, ?_, ?_⟩
    · exact Matrix.ext (fun _ j => PEmpty.elim j)
    · exact Matrix.ext (fun _ j => PEmpty.elim j)
  obtain ⟨f, hf, hu⟩ := h.2 B q d hr
  exact ⟨f, hf.1, fun k hk => hu k ⟨hk, fun i _ => PEmpty.elim i⟩⟩

end

end Faross
