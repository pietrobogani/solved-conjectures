import Faross.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Finite permutation groups as compact matrix quantum groups

For a finite group `G` the algebra `C(G)` is `G → ℂ`. This file gives the canonical matrices over
`C(G)`, shows that they satisfy the relations of Def. 3.5 for classical automorphisms, and builds
the quantum groups `S_V` (`symmetricQG`) and `Aut(Γ)` (`Hypergraph.autQG`).
Source: N. Faross, arXiv:2405.09894v2.
-/

open scoped TensorProduct

namespace Faross

section Classical

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Evaluation of `t ∈ C(G) ⊗ C(G)` at a point `(g, h)` of `G × G`. -/
noncomputable def evalPair (g h : G) : (G → ℂ) ⊗[ℂ] (G → ℂ) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.productMap (Pi.evalAlgHom ℂ (fun _ : G => ℂ) g)
    (Pi.evalAlgHom ℂ (fun _ : G => ℂ) h)

omit [Group G] [Fintype G] [DecidableEq G] in
@[simp] lemma evalPair_tmul (g h : G) (a b : G → ℂ) :
    evalPair g h (a ⊗ₜ[ℂ] b) = a g * b h := by
  simp [evalPair]

omit [Group G] [DecidableEq G] in
lemma evalPair_star (g h : G) (t : (G → ℂ) ⊗[ℂ] (G → ℂ)) :
    evalPair g h (star t) = star (evalPair g h t) := by
  induction t with
  | zero => simp
  | tmul a b => simp [TensorProduct.star_tmul]
  | add a b ha hb => rw [star_add, map_add, map_add, star_add, ha, hb]

omit [Group G] in
/-- `C(G) ⊗ C(G)` is the algebra of functions on `G × G`: point evaluations separate tensors. -/
lemma evalPair_expand (t : (G → ℂ) ⊗[ℂ] (G → ℂ)) :
    t = ∑ g, ∑ h, evalPair g h t • (Pi.single g (1 : ℂ) ⊗ₜ[ℂ] Pi.single h (1 : ℂ)) := by
  induction t with
  | zero => simp
  | tmul a b =>
    have ha : a = ∑ g, a g • Pi.single g (1 : ℂ) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    have hb : b = ∑ g, b g • Pi.single g (1 : ℂ) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha, hb, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [TensorProduct.smul_tmul_smul, evalPair_tmul]
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

omit [Group G] in
lemma evalPair_ext {s t : (G → ℂ) ⊗[ℂ] (G → ℂ)} (h : ∀ g k, evalPair g k s = evalPair g k t) :
    s = t := by
  rw [evalPair_expand s, evalPair_expand t]; simp only [h]

/-- The function `(g, h) ↦ f (g * h)` as an element of `C(G) ⊗ C(G)`. -/
noncomputable def groupComulFun (f : G → ℂ) : (G → ℂ) ⊗[ℂ] (G → ℂ) :=
  ∑ g, ∑ h, f (g * h) • (Pi.single g (1 : ℂ) ⊗ₜ[ℂ] Pi.single h (1 : ℂ))

lemma evalPair_groupComulFun (f : G → ℂ) (g h : G) :
    evalPair g h (groupComulFun f) = f (g * h) := by
  simp only [groupComulFun, map_sum, map_smul, evalPair_tmul, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single g (by intro b _ hb; simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single h (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp

/-- The comultiplication of `C(G)`: `Δ f (g, h) = f (g * h)`. -/
noncomputable def groupComul : (G → ℂ) →⋆ₐ[ℂ] (G → ℂ) ⊗[ℂ] (G → ℂ) where
  toFun := groupComulFun
  map_one' := evalPair_ext fun g h => by rw [evalPair_groupComulFun, map_one]; rfl
  map_mul' a b := evalPair_ext fun g h => by
    rw [map_mul]; simp only [evalPair_groupComulFun, Pi.mul_apply]
  map_zero' := evalPair_ext fun g h => by rw [evalPair_groupComulFun, map_zero]; rfl
  map_add' a b := evalPair_ext fun g h => by
    rw [map_add]; simp only [evalPair_groupComulFun, Pi.add_apply]
  commutes' c := evalPair_ext fun g h => by
    rw [evalPair_groupComulFun, AlgHom.commutes]; rfl
  map_star' a := evalPair_ext fun g h => by
    rw [evalPair_star]; simp only [evalPair_groupComulFun, Pi.star_apply]

@[simp] theorem evalPair_groupComul (f : G → ℂ) (g h : G) :
    evalPair g h (groupComul f) = f (g * h) := evalPair_groupComulFun f g h

/-- Def. 3.2, as functions of the group element: `(P_g)_{ij} = δ_{i, g j}`. -/
def permMat {n : Type*} [DecidableEq n] (ρ : G →* Equiv.Perm n) : Matrix n n (G → ℂ) :=
  fun i j g => if i = ρ g j then 1 else 0

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq G] in
lemma permMat_magic (ρ : G →* Equiv.Perm n) : IsMagicUnitary (permMat ρ) where
  idem i j := by ext g; simp [permMat]
  selfAdjoint i j := by ext g; simp [permMat, apply_ite]
  row_sum i := by
    ext g
    simp only [permMat, Finset.sum_apply, Pi.one_apply]
    simp_rw [show ∀ j, (i = ρ g j) = ((ρ g).symm i = j) from
      fun j => propext (Equiv.symm_apply_eq _).symm]
    simp
  col_sum j := by ext g; simp [permMat, Finset.sum_apply]

omit [Fintype G] [DecidableEq G] in
lemma permMat_unitary (ρ : G →* Equiv.Perm n) :
    star (permMat ρ) * permMat ρ = 1 ∧ permMat ρ * star (permMat ρ) = 1 := by
  constructor
  · ext i j g
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_apply, Pi.mul_apply, Pi.star_apply,
      permMat]
    simp [Matrix.one_apply, apply_ite, eq_comm, ite_apply]
  · ext i j g
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_apply, Pi.mul_apply, Pi.star_apply,
      permMat]
    simp_rw [show ∀ a b, (a = ρ g b) = ((ρ g).symm a = b) from
      fun a b => propext (Equiv.symm_apply_eq _).symm]
    simp [Matrix.one_apply, apply_ite, eq_comm, ite_apply]

/-- Index order: with `(P_g)_{ij} = δ_{i, g j}`, the formula `Δ u_ij = ∑ u_ik ⊗ u_kj` of
Remark 3.7 is the group law `(g, h) ↦ g * h`, not its opposite. -/
theorem groupComul_permMat (ρ : G →* Equiv.Perm n) (i j : n) :
    groupComul (permMat ρ i j) = ∑ k, permMat ρ i k ⊗ₜ[ℂ] permMat ρ k j := by
  refine evalPair_ext fun g h => ?_
  rw [evalPair_groupComul, map_sum]
  simp [permMat]

/-- A finite group `G` acting faithfully on `n`, as a compact matrix quantum group: the algebra
is all functions `G → ℂ`, the fundamental matrix is `(P_g)_{ij} = δ_{i, g j}`, and the
comultiplication is dual to the product of `G`. -/
noncomputable def classicalQG (ρ : G →* Equiv.Perm n) (hρ : Function.Injective ρ) :
    MatrixQG (G → ℂ) n where
  mat := permMat ρ
  generates := by
    refine top_le_iff.mp (le_trans ?_ (StarSubalgebra.le_topologicalClosure _))
    intro f _
    have hf : f = ∑ g, f g • ∏ j, permMat ρ (ρ g j) j := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, permMat, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp
      · intro g _ hg
        have : ∃ j, ρ g j ≠ ρ x j := by
          by_contra hcon
          push Not at hcon
          exact hg (hρ (Equiv.ext hcon))
        obtain ⟨j, hj⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
      · simp
    rw [hf]
    exact sum_mem fun g _ => SMulMemClass.smul_mem _ (prod_mem fun j _ =>
      StarAlgebra.subset_adjoin ℂ _ ⟨_, _, rfl⟩)
  unitary := Unitary.mem_iff.mpr (permMat_unitary ρ)
  conj_invertible := by
    have h : (permMat ρ).map star = permMat ρ := by
      ext1 i j; exact (permMat_magic ρ).selfAdjoint i j
    rw [h]
    exact ⟨⟨_, _, (permMat_unitary ρ).2, (permMat_unitary ρ).1⟩, rfl⟩
  Δ := groupComul
  Δ_mat := groupComul_permMat ρ

end Classical

/-! ## The symmetric group `S_V` -/

/-- The ordinary symmetric group `S_V` as a compact matrix quantum group:
`C(S_V)` with `u_vw(σ) = δ_{v, σ w}` and `Δ f (σ, τ) = f (σ * τ)`. -/
noncomputable def symmetricQG (V : Type*) [Fintype V] [DecidableEq V] :
    MatrixQG (Equiv.Perm V → ℂ) V :=
  classicalQG (MonoidHom.id (Equiv.Perm V)) Function.injective_id

/-- The usual generators `u_vw` of `C(S_V)`. -/
def symV (V : Type*) [DecidableEq V] : Matrix V V (Equiv.Perm V → ℂ) :=
  fun v w σ => if v = σ w then 1 else 0

/-- The edge matrix over `C(S_V)` for the complete hypergraph: `σ` sends the edge `(X, Y)` to
`(σ X, σ Y)`. -/
def symE (V : Type*) [DecidableEq V] :
    Matrix (Finset V × Finset V) (Finset V × Finset V) (Equiv.Perm V → ℂ) :=
  fun e f σ => if e = (f.1.image σ, f.2.image σ) then 1 else 0

theorem symmetricQG_mat (V : Type*) [Fintype V] [DecidableEq V] :
    (symmetricQG V).mat = symV V := rfl

/-- The action of `S_V` on the edges `(X, Y)` of the complete hypergraph. -/
def edgeHom (V : Type*) [DecidableEq V] :
    Equiv.Perm V →* Equiv.Perm (Finset V × Finset V) where
  toFun σ :=
    { toFun := fun e => (e.1.image σ, e.2.image σ)
      invFun := fun e => (e.1.image σ.symm, e.2.image σ.symm)
      left_inv := fun e => by simp [Finset.image_image]
      right_inv := fun e => by simp [Finset.image_image] }
  map_one' := Equiv.ext fun e => by simp
  map_mul' σ τ := Equiv.ext fun e => by simp [Finset.image_image]

/-! ## The classical automorphism group of a hypergraph -/

namespace Hypergraph

variable {V E : Type*} [DecidableEq V]

/-- The vertex matrix over `C(Aut(Γ))`. -/
def autV (Γ : Hypergraph V E) : Matrix V V (Γ.Aut → ℂ) :=
  fun v w g => if v = g.1.1 w then 1 else 0

/-- The edge matrix over `C(Aut(Γ))`. -/
def autE [DecidableEq E] (Γ : Hypergraph V E) : Matrix E E (Γ.Aut → ℂ) :=
  fun e f g => if e = g.1.2 f then 1 else 0

/-- The action of `Aut(Γ)` on the disjoint union of vertices and edges. -/
def autRep (Γ : Hypergraph V E) : Γ.Aut →* Equiv.Perm (V ⊕ E) :=
  (Equiv.Perm.sumCongrHom V E).comp Γ.Aut.subtype

lemma autRep_injective (Γ : Hypergraph V E) : Function.Injective Γ.autRep :=
  Equiv.Perm.sumCongrHom_injective.comp Subtype.val_injective

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- `Aut(Γ)` as a compact matrix quantum group, with fundamental matrix on `V ⊕ E`. -/
noncomputable def autQG (Γ : Hypergraph V E) : MatrixQG (Γ.Aut → ℂ) (V ⊕ E) :=
  classicalQG Γ.autRep Γ.autRep_injective

/-- `autQG` has fundamental matrix `u_V ⊕ u_E`. -/
theorem autQG_mat (Γ : Hypergraph V E) :
    Γ.autQG.mat = Matrix.fromBlocks Γ.autV 0 0 Γ.autE := by
  ext (i | i) (j | j) g <;>
    simp [autQG, classicalQG, permMat, autRep, autV, autE]

/-- A finite group acting by classical automorphisms satisfies the relations of Def. 3.5
(Props. 3.3 and 3.4). -/
theorem rel_permMat {G : Type*} [Group G] [Fintype G] (Γ : Hypergraph V E)
    (ρ : G →* Equiv.Perm V) (τ : G →* Equiv.Perm E) (h : ∀ g, (ρ g, τ g) ∈ Γ.Aut) :
    Γ.Rel (permMat ρ) (permMat τ) where
  vertex := permMat_magic ρ
  edge := permMat_magic τ
  source := by
    rw [source_relation_iff]
    intro v e
    ext g
    have hv : ((ρ g).symm v ∈ Γ.s e) ↔ v ∈ Γ.s (τ g e) := by
      rw [← (h g e).1, Finset.mem_image]
      exact ⟨fun hm => ⟨_, hm, (ρ g).apply_symm_apply v⟩,
        fun ⟨a, ha, hav⟩ => by rw [← hav, Equiv.symm_apply_apply]; exact ha⟩
    simp [permMat, Finset.sum_apply, ← Equiv.symm_apply_eq (ρ g), hv]
  range := by
    rw [range_relation_iff]
    intro v e
    ext g
    have hv : ((ρ g).symm v ∈ Γ.r e) ↔ v ∈ Γ.r (τ g e) := by
      rw [← (h g e).2, Finset.mem_image]
      exact ⟨fun hm => ⟨_, hm, (ρ g).apply_symm_apply v⟩,
        fun ⟨a, ha, hav⟩ => by rw [← hav, Equiv.symm_apply_apply]; exact ha⟩
    simp [permMat, Finset.sum_apply, ← Equiv.symm_apply_eq (ρ g), hv]

/-- The canonical matrices over `C(Aut(Γ))` satisfy the relations of Def. 3.5. -/
theorem rel_autV_autE (Γ : Hypergraph V E) : Γ.Rel Γ.autV Γ.autE :=
  Γ.rel_permMat ((MonoidHom.fst _ _).comp Γ.Aut.subtype) ((MonoidHom.snd _ _).comp Γ.Aut.subtype)
    fun g => g.2

/-- The canonical matrices over `C(S_V)` satisfy the relations of Def. 3.5 for the complete
hypergraph. -/
theorem rel_symV_symE (V : Type*) [Fintype V] [DecidableEq V] :
    (complete V).Rel (symV V) (symE V) :=
  (complete V).rel_permMat (MonoidHom.id (Equiv.Perm V)) (edgeHom V) fun _ _ => ⟨rfl, rfl⟩

end Hypergraph

/-! ## Compatibility of Def. 3.1 and Def. 3.5 -/

/-- Def. 3.2. The scalar permutation matrix `(P_σ)_{ij} = δ_{i, σ j}`. -/
def scalarPerm {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) : Matrix X X ℂ :=
  fun i j => if i = σ j then 1 else 0

/-- Scalar solutions of the vertex and edge relations given by a pair of permutations are exactly
the classical automorphisms, so Def. 3.5 and Def. 3.1 use matching conventions. -/
theorem Hypergraph.rel_perm_iff {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : Hypergraph V E) (g : Equiv.Perm V × Equiv.Perm E) :
    (Γ.sourceMatrix * scalarPerm g.2 = scalarPerm g.1 * Γ.sourceMatrix ∧
      Γ.rangeMatrix * scalarPerm g.2 = scalarPerm g.1 * Γ.rangeMatrix) ↔ g ∈ Γ.Aut := by
  have key : ∀ (S : E → Finset V),
      (Matrix.of (fun v e => if v ∈ S e then (1 : ℂ) else 0) * scalarPerm g.2 =
        scalarPerm g.1 * Matrix.of (fun v e => if v ∈ S e then (1 : ℂ) else 0) ↔
        ∀ e, (S e).image g.1 = S (g.2 e)) := by
    intro S
    rw [← Matrix.ext_iff, forall_comm]
    refine forall_congr' fun e => ?_
    rw [Finset.ext_iff]
    refine forall_congr' fun v => ?_
    obtain ⟨x, rfl⟩ := g.1.surjective v
    have hx : ∀ y, (g.1 x = g.1 y) = (x = y) := fun y => propext g.1.injective.eq_iff
    simp only [scalarPerm, Matrix.of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero, hx,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mem_image,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    by_cases h1 : g.1 x ∈ S (g.2 e) <;> by_cases h2 : x ∈ S e <;> simp [h1, h2]
  constructor
  · rintro ⟨h1, h2⟩ e
    exact ⟨(key Γ.s).1 h1 e, (key Γ.r).1 h2 e⟩
  · intro h
    exact ⟨(key Γ.s).2 fun e => (h e).1, (key Γ.r).2 fun e => (h e).2⟩

end Faross
