import HJS.NotQuestion

/-! Lines in a real Hilbert space: their projections and their classes in the unigroup. -/

namespace HJS.SixRays

open Submodule

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The line spanned by `v`, as a closed subspace. -/
def line (v : H) : ClosedSubmodule ℝ H :=
  ⟨ℝ ∙ v, Submodule.closed_of_finiteDimensional _⟩

/-- In `ℝ³`, `line` is `ray`. -/
theorem line_eq_ray (v : E3) : line v = ray v := rfl

/-- Lines spanned by orthogonal vectors are orthogonal. -/
theorem line_isOrtho {p q : H} (h : inner ℝ p q = 0) :
    (line p).toSubmodule ⟂ (line q).toSubmodule := by
  change (ℝ ∙ p) ⟂ (ℝ ∙ q)
  rw [Submodule.isOrtho_span]
  rintro u rfl v rfl
  exact h

/-- Two unit vectors with inner product `±1` span the same line. -/
theorem line_eq_of_sq {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v ^ 2 = 1) :
    line v = line u := by
  have h0 : ‖v - (inner ℝ u v : ℝ) • u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, hu, hv,
      Real.norm_eq_abs, sq_abs, real_inner_comm u v]
    linear_combination -h
  have h1 : v = (inner ℝ u v : ℝ) • u := by
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  have hc : (inner ℝ u v : ℝ) ≠ 0 := fun e => by rw [e] at h; norm_num at h
  apply ClosedSubmodule.toSubmodule_injective
  change (ℝ ∙ v) = (ℝ ∙ u)
  conv_lhs => rw [h1]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc) u

variable [CompleteSpace H]

/-- The projection onto the line of a unit vector. -/
theorem proj_line_apply {p : H} (hp : ‖p‖ = 1) (x : H) :
    proj (line p) x = (inner ℝ p x : ℝ) • p :=
  Submodule.starProjection_unit_singleton ℝ hp x

/-- A closed subspace is determined by its projection. -/
theorem proj_injective :
    Function.Injective (proj : ClosedSubmodule ℝ H → H →L[ℝ] H) := fun S T h =>
  ClosedSubmodule.toSubmodule_injective <| Submodule.ext fun x => by
    have e : S.toSubmodule.starProjection x = T.toSubmodule.starProjection x :=
      DFunLike.congr_fun h x
    rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, e]

/-- Orthogonal pairs with the same sum of projections have the same class. -/
theorem of_add_of_eq {S T S' T' : ClosedSubmodule ℝ H} (h : S.toSubmodule ⟂ T.toSubmodule)
    (h' : S'.toSubmodule ⟂ T'.toSubmodule) (e : proj S + proj T = proj S' + proj T') :
    Unigroup.of S + Unigroup.of T = Unigroup.of S' + Unigroup.of T' := by
  rw [← Unigroup.of_sup h, ← Unigroup.of_sup h']
  congr 1
  apply proj_injective
  rw [proj_sup h, proj_sup h', e]

/-- Two lines are determined, in the unigroup, by the sum of their projections. -/
theorem lemma8 {p q p' q' : H} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1)
    (h : proj (line p) + proj (line q) = proj (line p') + proj (line q')) :
    Unigroup.of (line p) + Unigroup.of (line q) =
      Unigroup.of (line p') + Unigroup.of (line q') := by
  have hx : ∀ x : H, (inner ℝ p x : ℝ) • p + (inner ℝ q x : ℝ) • q =
      (inner ℝ p' x : ℝ) • p' + (inner ℝ q' x : ℝ) • q' := fun x => by
    have := DFunLike.congr_fun h x
    rwa [add_apply, add_apply, proj_line_apply hp,
      proj_line_apply hq, proj_line_apply hp', proj_line_apply hq'] at this
  have hpp : inner ℝ p p = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : inner ℝ q q = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  -- vectors orthogonal to `p` and `q` are orthogonal to `p'` and `q'`
  have hperp : ∀ x : H, inner ℝ p x = (0 : ℝ) → inner ℝ q x = (0 : ℝ) →
      inner ℝ p' x = (0 : ℝ) ∧ inner ℝ q' x = (0 : ℝ) := fun x h1 h2 => by
    have := congrArg (fun y => (inner ℝ y x : ℝ)) (hx x)
    simp only [h1, h2, zero_smul, add_zero, inner_zero_left, inner_add_left,
      real_inner_smul_left] at this
    have a := mul_self_nonneg (inner ℝ p' x : ℝ)
    have b := mul_self_nonneg (inner ℝ q' x : ℝ)
    exact ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith)⟩
  set c : ℝ := inner ℝ p q with hc
  have hqp : inner ℝ q p = c := real_inner_comm _ _
  by_cases hdep : c ^ 2 = 1
  · have hl : line q = line p := line_eq_of_sq hp hq hdep
    have hq0 : ∀ x : H, inner ℝ p x = (0 : ℝ) → inner ℝ q x = (0 : ℝ) := fun x h1 => by
      have hm : q ∈ (ℝ ∙ p) := by
        change q ∈ (line p).toSubmodule
        rw [← hl]; exact Submodule.mem_span_singleton_self q
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [real_inner_smul_left, h1, mul_zero]
    have key : ∀ v : H, ‖v‖ = 1 →
        (∀ x : H, inner ℝ p x = (0 : ℝ) → inner ℝ v x = (0 : ℝ)) → line v = line p := by
      intro v hv hvx
      have h1 : inner ℝ p (v - (inner ℝ p v : ℝ) • p) = (0 : ℝ) := by
        rw [inner_sub_right, real_inner_smul_right, hpp, mul_one, sub_self]
      have h2 := hvx _ h1
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
        real_inner_comm p v] at h2
      exact line_eq_of_sq hp hv (by linear_combination -h2)
    rw [hl, key p' hp' fun x h1 => (hperp x h1 (hq0 x h1)).1,
      key q' hq' fun x h1 => (hperp x h1 (hq0 x h1)).2]
  · have hd : 1 - c ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hdep)
    -- hence `p'` and `q'` lie in the span of `p` and `q`
    have span2 : ∀ v : H, (∀ x : H, inner ℝ p x = (0 : ℝ) → inner ℝ q x = (0 : ℝ) →
        inner ℝ v x = (0 : ℝ)) → ∃ a b : ℝ, v = a • p + b • q := by
      intro v hv
      set a : ℝ := (inner ℝ p v - c * inner ℝ q v) / (1 - c ^ 2) with ha
      set b : ℝ := (inner ℝ q v - c * inner ℝ p v) / (1 - c ^ 2) with hb
      refine ⟨a, b, ?_⟩
      set x : H := v - (a • p + b • q) with hxdef
      have h1 : inner ℝ p x = (0 : ℝ) := by
        rw [hxdef, inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, hpp, ← hc, ha, hb]
        field_simp
        ring
      have h2 : inner ℝ q x = (0 : ℝ) := by
        rw [hxdef, inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, hqq, hqp, ha, hb]
        field_simp
        ring
      have h3 : inner ℝ x x = (0 : ℝ) := by
        nth_rw 1 [hxdef]
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hv x h1 h2, h1, h2]
        ring
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
    obtain ⟨α, β, hα⟩ := span2 p' fun x h1 h2 => (hperp x h1 h2).1
    obtain ⟨γ, δ, hγ⟩ := span2 q' fun x h1 h2 => (hperp x h1 h2).2
    -- vectors dual to `p` and `q`
    set x₁ : H := (1 - c ^ 2)⁻¹ • (p - c • q) with hx₁
    set x₂ : H := (1 - c ^ 2)⁻¹ • (q - c • p) with hx₂
    have p1 : inner ℝ p x₁ = (1 : ℝ) := by
      rw [hx₁, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hpp, ← hc]
      field_simp
    have q1 : inner ℝ q x₁ = (0 : ℝ) := by
      rw [hx₁, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hqq, hqp]
      ring
    have p2 : inner ℝ p x₂ = (0 : ℝ) := by
      rw [hx₂, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hpp, ← hc]
      ring
    have q2 : inner ℝ q x₂ = (1 : ℝ) := by
      rw [hx₂, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hqq, hqp]
      field_simp
    have indep : ∀ a b a' b' : ℝ, a • p + b • q = a' • p + b' • q → a = a' ∧ b = b' := by
      intro a b a' b' e
      have e1 := congrArg (fun y => (inner ℝ y x₁ : ℝ)) e
      have e2 := congrArg (fun y => (inner ℝ y x₂ : ℝ)) e
      simp only [inner_add_left, real_inner_smul_left, p1, q1, p2, q2, mul_one, mul_zero,
        add_zero, zero_add] at e1 e2
      exact ⟨e1, e2⟩
    have v1 : inner ℝ p' x₁ = α := by
      rw [hα, inner_add_left, real_inner_smul_left, real_inner_smul_left, p1, q1]; ring
    have w1 : inner ℝ q' x₁ = γ := by
      rw [hγ, inner_add_left, real_inner_smul_left, real_inner_smul_left, p1, q1]; ring
    have v2 : inner ℝ p' x₂ = β := by
      rw [hα, inner_add_left, real_inner_smul_left, real_inner_smul_left, p2, q2]; ring
    have w2 : inner ℝ q' x₂ = δ := by
      rw [hγ, inner_add_left, real_inner_smul_left, real_inner_smul_left, p2, q2]; ring
    have m1 := hx x₁
    rw [p1, q1, v1, w1, hα, hγ] at m1
    have m2 := hx x₂
    rw [p2, q2, v2, w2, hα, hγ] at m2
    have c1 := indep 1 0 (α * α + γ * γ) (α * β + γ * δ) (by
      linear_combination (norm := module) m1)
    have c2 := indep 0 1 (β * α + δ * γ) (β * β + δ * δ) (by
      linear_combination (norm := module) m2)
    have o1 : α * α + γ * γ = 1 := c1.1.symm
    have o2 : α * β + γ * δ = 0 := c1.2.symm
    have o3 : β * β + δ * δ = 1 := c2.2.symm
    -- the coefficient matrix is orthogonal, so its rows are orthonormal too
    set D : ℝ := α * δ - β * γ with hD
    have hD2 : D ^ 2 = 1 := by
      rw [hD]
      linear_combination (β * β + δ * δ) * o1 + o3 - (α * β + γ * δ) * o2
    have hδ : δ = D * α := by rw [hD]; linear_combination (-δ) * o1 + γ * o2
    have hγ' : γ = -(D * β) := by rw [hD]; linear_combination (-γ) * o3 + δ * o2
    have r1 : α * α + β * β = 1 := by
      have : γ * γ + δ * δ = α * α + β * β := by
        rw [hδ, hγ']; linear_combination (α * α + β * β) * hD2
      linarith
    have r3 : α * γ + β * δ = 0 := by rw [hδ, hγ']; ring
    have r2 : γ * γ + δ * δ = 1 := by linarith
    have norm2 : ∀ a b : ℝ, ‖a • p + b • q‖ ^ 2 = a * a + b * b + 2 * a * b * c := by
      intro a b
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hpp, hqq, hqp, ← hc]
      ring
    have n1 := norm2 α β
    rw [← hα, hp'] at n1
    have n2 := norm2 γ δ
    rw [← hγ, hq'] at n2
    by_cases hc0 : c = 0
    · have h' : inner ℝ p' q' = (0 : ℝ) := by
        rw [hα, hγ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hpp, hqq, hqp, ← hc, hc0]
        linear_combination r3
      exact of_add_of_eq (line_isOrtho (hc.symm.trans hc0)) (line_isOrtho h') h
    · have hab : α * β = 0 := by
        have : α * β * c = 0 := by linear_combination -n1 / 2 - r1 / 2
        exact (mul_eq_zero.1 this).resolve_right hc0
      rcases mul_eq_zero.1 hab with h0 | h0
      · have hβ : β * β = 1 := by rw [h0] at r1; linarith
        have hγ1 : γ * γ = 1 := by rw [h0] at o1; linarith
        have hδ0 : δ = 0 := by rw [hδ, h0, mul_zero]
        have e1 : line p' = line q := line_eq_of_sq hq hp' (by
          rw [hα, h0, zero_smul, zero_add, real_inner_smul_right, hqq, mul_one, pow_two, hβ])
        have e2 : line q' = line p := line_eq_of_sq hp hq' (by
          rw [hγ, hδ0, zero_smul, add_zero, real_inner_smul_right, hpp, mul_one, pow_two, hγ1])
        rw [e1, e2, add_comm]
      · have hα1 : α * α = 1 := by rw [h0] at r1; linarith
        have hγ0 : γ = 0 := by rw [hγ', h0, mul_zero, neg_zero]
        have hδ1 : δ * δ = 1 := by rw [hγ0] at r2; linarith
        have e1 : line p' = line p := line_eq_of_sq hp hp' (by
          rw [hα, h0, zero_smul, add_zero, real_inner_smul_right, hpp, mul_one, pow_two, hα1])
        have e2 : line q' = line q := line_eq_of_sq hq hq' (by
          rw [hγ, hγ0, zero_smul, zero_add, real_inner_smul_right, hqq, mul_one, pow_two, hδ1])
        rw [e1, e2]

end General

/-- Three pairwise orthogonal unit vectors of `ℝ³` give the unit of the unigroup. -/
theorem of_basis {p q r : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : inner ℝ p q = 0) (hpr : inner ℝ p r = 0) (hqr : inner ℝ q r = 0) :
    Unigroup.of (line p) + Unigroup.of (line q) + Unigroup.of (line r) =
      Unigroup.of (⊤ : ClosedSubmodule ℝ E3) := by
  have h1 := line_isOrtho hpq
  have h2 : (line p ⊔ line q).toSubmodule ⟂ (line r).toSubmodule := by
    rw [sup_eq_sum h1, Submodule.isOrtho_sup_left]
    exact ⟨line_isOrtho hpr, line_isOrtho hqr⟩
  rw [← Unigroup.of_sup h1, ← Unigroup.of_sup h2]
  congr 1
  have hv : Orthonormal ℝ ![p, q, r] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rw [real_inner_comm]; assumption)
  have hs := hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  apply ClosedSubmodule.toSubmodule_injective
  rw [sup_eq_sum h2, sup_eq_sum h1, ClosedSubmodule.toSubmodule_top, eq_top_iff, ← hs,
    Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self p))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self r)

/-- A unit vector of `ℝ³` extends to an orthonormal basis. -/
theorem exists_orthonormal_perp (t : E3) (ht : ‖t‖ = 1) :
    ∃ a b : E3, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧ inner ℝ t a = 0 ∧ inner ℝ t b = 0 ∧
      Unigroup.of (line t) + Unigroup.of (line a) + Unigroup.of (line b) =
        Unigroup.of (⊤ : ClosedSubmodule ℝ E3) := by
  have ht0 : t ≠ 0 := fun e => by simp [e] at ht
  have hd : Module.finrank ℝ (ℝ ∙ t)ᗮ = 2 := by
    have := (ℝ ∙ t).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton ht0, finrank_euclideanSpace_fin] at this
    omega
  let v := (stdOrthonormalBasis ℝ (ℝ ∙ t)ᗮ).reindex (finCongr hd)
  have hv : Orthonormal ℝ (fun i => (v i : E3)) :=
    v.orthonormal.comp_linearIsometry (ℝ ∙ t)ᗮ.subtypeₗᵢ
  have htv : ∀ i, inner ℝ t (v i : E3) = (0 : ℝ) := fun i =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self t) (v i).2
  have h01 : inner ℝ (v 0 : E3) (v 1 : E3) = (0 : ℝ) := hv.2 (by decide)
  exact ⟨v 0, v 1, hv.1 0, hv.1 1, h01, htv 0, htv 1,
    of_basis ht (hv.1 0) (hv.1 1) (htv 0) (htv 1) h01⟩

/-- Two vectors of `ℝ³` have a common unit normal. -/
theorem exists_normal {p q : E3} (_hp : ‖p‖ = 1) (_hq : ‖q‖ = 1) (_hpq : inner ℝ p q = 0) :
    ∃ m : E3, ‖m‖ = 1 ∧ inner ℝ p m = 0 ∧ inner ℝ q m = 0 := by
  classical
  have h2 : Module.finrank ℝ (span ℝ (({p, q} : Finset E3) : Set E3)) ≤ 2 :=
    (finrank_span_finset_le_card _).trans Finset.card_le_two
  have hne : (span ℝ (({p, q} : Finset E3) : Set E3))ᗮ ≠ ⊥ := by
    intro e
    rw [Submodule.orthogonal_eq_bot_iff] at e
    rw [e, finrank_top, finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, ?_, ?_⟩
  · rw [real_inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (subset_span (by simp)) hw, mul_zero]
  · rw [real_inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (subset_span (by simp)) hw, mul_zero]

/-- A one-dimensional subspace of `ℝ³` is the line of a unit vector. -/
theorem of_line (S : ClosedSubmodule ℝ E3) (hS : Module.finrank ℝ S.toSubmodule = 1) :
    ∃ u : E3, ‖u‖ = 1 ∧ S = line u := by
  have hne : S.toSubmodule ≠ ⊥ := fun e => by rw [e, finrank_bot] at hS; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw0
  have hu0 : ‖w‖⁻¹ • w ≠ 0 := fun e => by rw [e, norm_zero] at hu; exact zero_ne_one hu
  refine ⟨‖w‖⁻¹ • w, hu, ClosedSubmodule.toSubmodule_injective (Eq.symm ?_)⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_span_singleton hu0).trans hS.symm)
  exact (span_singleton_le_iff_mem _ _).2 (S.toSubmodule.smul_mem _ hw)

/-- A plane of `ℝ³` is the unit minus the line of its normal. -/
theorem of_plane (S : ClosedSubmodule ℝ E3) (hS : Module.finrank ℝ S.toSubmodule = 2) :
    ∃ u : E3, ‖u‖ = 1 ∧ Unigroup.of S =
      Unigroup.of (⊤ : ClosedSubmodule ℝ E3) - Unigroup.of (line u) := by
  let T : ClosedSubmodule ℝ E3 :=
    ⟨S.toSubmoduleᗮ, Submodule.closed_of_finiteDimensional _⟩
  have hT : Module.finrank ℝ T.toSubmodule = 1 := by
    change Module.finrank ℝ S.toSubmoduleᗮ = 1
    have := S.toSubmodule.finrank_add_finrank_orthogonal
    rw [hS, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨u, hu, e⟩ := of_line T hT
  refine ⟨u, hu, ?_⟩
  have ho : S.toSubmodule ⟂ T.toSubmodule := Submodule.isOrtho_orthogonal_right _
  have htop : S ⊔ T = ⊤ := by
    apply ClosedSubmodule.toSubmodule_injective
    rw [sup_eq_sum ho, ClosedSubmodule.toSubmodule_top]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  rw [← e, ← htop, Unigroup.of_sup ho, add_sub_cancel_right]

end HJS.SixRays
