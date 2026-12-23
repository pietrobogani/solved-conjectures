import Faross.Statement
import Faross.Magic

/-!
# The edge matrix of a solution

Orthogonality in magic unitaries, images of solutions under ⋆-homomorphisms, and the facts that in
every solution of the relations of Def. 3.5 all generators commute and `u_V` determines `u_E`,
provided `Γ` has no multi-edges and contains every edge `({x}, {y})`.
-/

namespace Faross

universe u w

section Basic

variable {X A B : Type*} [Fintype X] [CStarAlgebra A] [CStarAlgebra B] {p : Matrix X X A}

theorem IsMagicUnitary.isStarProjection (hp : IsMagicUnitary p) (i j : X) :
    IsStarProjection (p i j) :=
  ⟨hp.idem i j, hp.selfAdjoint i j⟩

theorem IsMagicUnitary.row_orthogonal (hp : IsMagicUnitary p) (i : X) {j k : X} (h : j ≠ k) :
    p i j * p i k = 0 :=
  mul_eq_zero_of_sum_eq_one (fun j => hp.isStarProjection i j) (hp.row_sum i) h

theorem IsMagicUnitary.col_orthogonal (hp : IsMagicUnitary p) (j : X) {i k : X} (h : i ≠ k) :
    p i j * p k j = 0 :=
  mul_eq_zero_of_sum_eq_one (fun i => hp.isStarProjection i j) (hp.col_sum j) h

/-- A unital ⋆-homomorphism maps magic unitaries to magic unitaries. -/
theorem IsMagicUnitary.map (hp : IsMagicUnitary p) (φ : A →⋆ₐ[ℂ] B) :
    IsMagicUnitary (p.map φ) where
  idem i j := by simp only [Matrix.map_apply, ← map_mul, hp.idem]
  selfAdjoint i j := by simp only [Matrix.map_apply, ← map_star, hp.selfAdjoint]
  row_sum i := by simp only [Matrix.map_apply, ← map_sum, hp.row_sum, map_one]
  col_sum j := by simp only [Matrix.map_apply, ← map_sum, hp.col_sum, map_one]

end Basic

namespace Hypergraph

variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CStarAlgebra B]
  {Γ : Hypergraph V E} {qV : Matrix V V B} {qE qE' : Matrix E E B}

/-- A unital ⋆-homomorphism maps solutions of the relations to solutions. -/
theorem Rel.map {C : Type*} [CStarAlgebra C] (h : Γ.Rel qV qE) (φ : B →⋆ₐ[ℂ] C) :
    Γ.Rel (qV.map φ) (qE.map φ) where
  vertex := h.vertex.map φ
  edge := h.edge.map φ
  source := by
    rw [source_relation_iff]
    intro v e
    simpa only [Matrix.map_apply, map_sum] using
      congrArg φ ((source_relation_iff Γ qV qE).1 h.source v e)
  range := by
    rw [range_relation_iff]
    intro v e
    simpa only [Matrix.map_apply, map_sum] using
      congrArg φ ((range_relation_iff Γ qV qE).1 h.range v e)

/-! ### One edge column -/

theorem Rel.source_sum_mul_edge (h : Γ.Rel qV qE) (v : V) (g f : E) :
    (∑ g' with v ∈ Γ.s g', qE g' f) * qE g f =
      if v ∈ Γ.s g then qE g f else 0 := by
  classical
  rw [Finset.sum_mul, Finset.sum_filter]
  calc
    _ = (if v ∈ Γ.s g then qE g f * qE g f else 0) := by
      apply Finset.sum_eq_single g
      · intro i _ hi
        simp [h.edge.col_orthogonal f hi]
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    _ = _ := by rw [h.edge.idem g f]

theorem Rel.edge_mul_source_sum (h : Γ.Rel qV qE) (v : V) (g f : E) :
    qE g f * (∑ g' with v ∈ Γ.s g', qE g' f) =
      if v ∈ Γ.s g then qE g f else 0 := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter]
  calc
    _ = (if v ∈ Γ.s g then qE g f * qE g f else 0) := by
      apply Finset.sum_eq_single g
      · intro i _ hi
        simp [h.edge.col_orthogonal f hi.symm]
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    _ = _ := by rw [h.edge.idem g f]

theorem Rel.range_sum_mul_edge (h : Γ.Rel qV qE) (v : V) (g f : E) :
    (∑ g' with v ∈ Γ.r g', qE g' f) * qE g f =
      if v ∈ Γ.r g then qE g f else 0 := by
  classical
  rw [Finset.sum_mul, Finset.sum_filter]
  calc
    _ = (if v ∈ Γ.r g then qE g f * qE g f else 0) := by
      apply Finset.sum_eq_single g
      · intro i _ hi
        simp [h.edge.col_orthogonal f hi]
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    _ = _ := by rw [h.edge.idem g f]

theorem Rel.edge_mul_range_sum (h : Γ.Rel qV qE) (v : V) (g f : E) :
    qE g f * (∑ g' with v ∈ Γ.r g', qE g' f) =
      if v ∈ Γ.r g then qE g f else 0 := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter]
  calc
    _ = (if v ∈ Γ.r g then qE g f * qE g f else 0) := by
      apply Finset.sum_eq_single g
      · intro i _ hi
        simp [h.edge.col_orthogonal f hi.symm]
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    _ = _ := by rw [h.edge.idem g f]

/-- With an edge `({x}, {y})` for all vertices, the entries of `u_V` commute. -/
theorem Rel.commute_vertex (h : Γ.Rel qV qE)
    (hpairs : ∀ x y : V, ∃ e, Γ.s e = {x} ∧ Γ.r e = {y}) (x y x' y' : V) :
    Commute (qV x y) (qV x' y') := by
  classical
  obtain ⟨f, hs, hr⟩ := hpairs y y'
  have hsrc : (∑ a with x ∈ Γ.s a, qE a f) = qV x y := by
    simpa only [hs, Finset.sum_singleton] using
      (Hypergraph.source_relation_iff Γ qV qE).1 h.source x f
  have hrng : (∑ b with x' ∈ Γ.r b, qE b f) = qV x' y' := by
    simpa only [hr, Finset.sum_singleton] using
      (Hypergraph.range_relation_iff Γ qV qE).1 h.range x' f
  have hcol (a b : E) : Commute (qE a f) (qE b f) := by
    by_cases hab : a = b
    · subst b
      exact Commute.refl _
    · change qE a f * qE b f = qE b f * qE a f
      rw [h.edge.col_orthogonal f hab, h.edge.col_orthogonal f (Ne.symm hab)]
  rw [← hsrc, ← hrng]
  apply Commute.sum_left
  intro a ha
  apply Commute.sum_right
  intro b hb
  exact hcol a b

/-- Without multi-edges, whatever commutes with all of `u_V` commutes with all of `u_E`. -/
theorem Rel.commute_edge_of_commute (h : Γ.Rel qV qE)
    (hinj : Function.Injective fun e => (Γ.s e, Γ.r e)) {c : B}
    (hc : ∀ x y, Commute c (qV x y)) (g f : E) : Commute c (qE g f) := by
  classical
  have sum_comm (v : V) (u : Finset V) :
      Commute c (∑ w ∈ u, qV v w) := by
    change c * (∑ w ∈ u, qV v w) = (∑ w ∈ u, qV v w) * c
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun w _ => (hc v w).eq)

  have off_of_ne (i j : E) (t : E → Finset V) (ht : t i ≠ t j)
      (ha : ∀ v, Commute c (∑ k with v ∈ t k, qE k f))
      (hl : ∀ v, qE i f * (∑ k with v ∈ t k, qE k f) =
        if v ∈ t i then qE i f else 0)
      (hr : ∀ v, (∑ k with v ∈ t k, qE k f) * qE j f =
        if v ∈ t j then qE j f else 0) :
      qE i f * c * qE j f = 0 := by
    have hv_exists : ∃ v : V, ¬ (v ∈ t i ↔ v ∈ t j) := by
      by_contra hn
      apply ht
      apply Finset.ext
      intro v
      by_contra hv
      exact hn ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hv_exists
    have hm :
        (qE i f * (∑ k with v ∈ t k, qE k f)) * c * qE j f =
          qE i f * c * ((∑ k with v ∈ t k, qE k f) * qE j f) := by
      rw [mul_assoc (qE i f) _ c, ← (ha v).eq]
      simp only [mul_assoc]
    rw [hl v, hr v] at hm
    by_cases hi : v ∈ t i
    · have hj : v ∉ t j := fun hj => hv ⟨fun _ => hj, fun _ => hi⟩
      simpa only [if_pos hi, if_neg hj, mul_zero] using hm
    · have hj : v ∈ t j := by
        by_contra hj
        exact hv ⟨fun hvi => (hi hvi).elim, fun hvj => (hj hvj).elim⟩
      simpa only [if_neg hi, if_pos hj, zero_mul] using hm.symm

  have off (i j : E) (hij : i ≠ j) : qE i f * c * qE j f = 0 := by
    by_cases hs : Γ.s i = Γ.s j
    · have hr : Γ.r i ≠ Γ.r j := by
        intro hr
        exact hij (hinj (Prod.ext hs hr))
      apply off_of_ne i j Γ.r hr
      · intro v
        rw [(range_relation_iff Γ qV qE).1 h.range v f]
        exact sum_comm v (Γ.r f)
      · intro v
        exact h.edge_mul_range_sum v i f
      · intro v
        exact h.range_sum_mul_edge v j f
    · apply off_of_ne i j Γ.s hs
      · intro v
        rw [(source_relation_iff Γ qV qE).1 h.source v f]
        exact sum_comm v (Γ.s f)
      · intro v
        exact h.edge_mul_source_sum v i f
      · intro v
        exact h.source_sum_mul_edge v j f

  change c * qE g f = qE g f * c
  calc
    c * qE g f = (∑ i, qE i f) * c * qE g f := by
      rw [h.edge.col_sum f, one_mul]
    _ = ∑ i, qE i f * c * qE g f := by
      simp only [Finset.sum_mul]
    _ = qE g f * c * qE g f := by
      apply Finset.sum_eq_single g
      · intro i _ hi
        exact off i g hi
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    _ = ∑ j, qE g f * c * qE j f := by
      symm
      apply Finset.sum_eq_single g
      · intro j _ hj
        exact off g j (Ne.symm hj)
      · intro hg
        exact (hg (Finset.mem_univ g)).elim
    _ = qE g f * c * (∑ j, qE j f) := by
      rw [Finset.mul_sum]
    _ = qE g f * c := by
      rw [h.edge.col_sum f, mul_one]

/-- Without multi-edges, `u_V` determines `u_E`. -/
theorem Rel.edge_unique (h : Γ.Rel qV qE) (h' : Γ.Rel qV qE')
    (hinj : Function.Injective fun e => (Γ.s e, Γ.r e)) : qE' = qE := by
  classical
  have orth (g k f : E) (hgk : g ≠ k) : qE g f * qE' k f = 0 := by
    have separate (S : E → Finset V) (hne : S g ≠ S k)
        (hsame : ∀ v : V,
          (∑ i with v ∈ S i, qE i f) = ∑ i with v ∈ S i, qE' i f)
        (hleft : ∀ v : V,
          qE g f * (∑ i with v ∈ S i, qE i f) =
            if v ∈ S g then qE g f else 0)
        (hright : ∀ v : V,
          (∑ i with v ∈ S i, qE' i f) * qE' k f =
            if v ∈ S k then qE' k f else 0) :
        qE g f * qE' k f = 0 := by
      by_contra hn
      apply hne
      apply Finset.ext
      intro v
      let a : B := ∑ i with v ∈ S i, qE i f
      have hl : qE g f * a = if v ∈ S g then qE g f else 0 := hleft v
      have hr : a * qE' k f = if v ∈ S k then qE' k f else 0 := by
        change (∑ i with v ∈ S i, qE i f) * qE' k f = _
        rw [hsame v]
        exact hright v
      by_cases hg : v ∈ S g <;> by_cases hk : v ∈ S k
      · simp [hg, hk]
      · exfalso
        apply hn
        rw [if_pos hg] at hl
        rw [if_neg hk] at hr
        calc
          qE g f * qE' k f = (qE g f * a) * qE' k f :=
            congrArg (fun x : B => x * qE' k f) hl.symm
          _ = qE g f * (a * qE' k f) := mul_assoc _ _ _
          _ = 0 := by rw [hr, mul_zero]
      · exfalso
        apply hn
        rw [if_neg hg] at hl
        rw [if_pos hk] at hr
        calc
          qE g f * qE' k f = qE g f * (a * qE' k f) :=
            congrArg (fun x : B => qE g f * x) hr.symm
          _ = (qE g f * a) * qE' k f := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hl, zero_mul]
      · simp [hg, hk]
    by_cases hs : Γ.s g = Γ.s k
    · have hr : Γ.r g ≠ Γ.r k := by
        intro hr
        exact hgk (hinj (Prod.ext hs hr))
      exact separate Γ.r hr
        (fun v => ((range_relation_iff Γ qV qE).1 h.range v f).trans
          (((range_relation_iff Γ qV qE').1 h'.range v f).symm))
        (fun v => h.edge_mul_range_sum v g f)
        (fun v => h'.range_sum_mul_edge v k f)
    · exact separate Γ.s hs
        (fun v => ((source_relation_iff Γ qV qE).1 h.source v f).trans
          (((source_relation_iff Γ qV qE').1 h'.source v f).symm))
        (fun v => h.edge_mul_source_sum v g f)
        (fun v => h'.source_sum_mul_edge v k f)
  funext g f
  have hleft : qE g f = qE g f * qE' g f := calc
    qE g f = qE g f * (∑ k : E, qE' k f) := by
      rw [h'.edge.col_sum f, mul_one]
    _ = ∑ k : E, qE g f * qE' k f := by rw [Finset.mul_sum]
    _ = qE g f * qE' g f := by
      apply Finset.sum_eq_single g
      · intro k _ hkg
        exact orth g k f (Ne.symm hkg)
      · intro hnot
        exact (hnot (Finset.mem_univ g)).elim
  have hright : qE' g f = qE g f * qE' g f := calc
    qE' g f = (∑ k : E, qE k f) * qE' g f := by
      rw [h.edge.col_sum f, one_mul]
    _ = ∑ k : E, qE k f * qE' g f := by rw [Finset.sum_mul]
    _ = qE g f * qE' g f := by
      apply Finset.sum_eq_single g
      · intro k _ hkg
        exact orth k g f hkg
      · intro hnot
        exact (hnot (Finset.mem_univ g)).elim
  exact hright.trans hleft.symm

end Hypergraph

/-- The two hypotheses of `GeneralAnswer` give clause (iii). -/
theorem Hypergraph.classicalSolutions {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : Hypergraph V E) (hinj : Function.Injective fun e => (Γ.s e, Γ.r e))
    (hpairs : ∀ x y : V, ∃ e, Γ.s e = {x} ∧ Γ.r e = {y}) : Γ.ClassicalSolutions.{w} := by
  intro B _ qV qE h
  have hV := h.commute_vertex hpairs
  have hVE : ∀ x y e f, Commute (qV x y) (qE e f) := fun x y e f =>
    h.commute_edge_of_commute hinj (fun x' y' => hV x y x' y') e f
  refine ⟨hV, hVE, fun e f e' f' => ?_, fun qE' h' => h.edge_unique h' hinj⟩
  exact h.commute_edge_of_commute hinj (fun x y => (hVE x y e f).symm) e' f'

end Faross
