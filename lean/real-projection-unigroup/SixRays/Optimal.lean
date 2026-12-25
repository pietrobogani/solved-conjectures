import SixRays.FourLines

/-! No signed sum of at most five lines or planes of `ℝ³`, plus an integer multiple of the unit,
is a nonzero element of the kernel of the natural map. -/

namespace HJS.SixRays

/-- The sum of the classes of the lines of a list of vectors. -/
noncomputable def lineSum (P : List E3) : Unigroup E3 :=
  (P.map fun p => Unigroup.of (line p)).sum

@[simp] theorem lineSum_nil : lineSum [] = 0 := rfl

@[simp] theorem lineSum_cons (p : E3) (P : List E3) :
    lineSum (p :: P) = Unigroup.of (line p) + lineSum P := rfl

theorem term_form (S : ClosedSubmodule ℝ E3)
    (hS : Module.finrank ℝ S.toSubmodule = 1 ∨ Module.finrank ℝ S.toSubmodule = 2)
    (e : ℤ) (he : e = 1 ∨ e = -1) : ∃ u : E3, ‖u‖ = 1 ∧ ∃ c : ℤ,
      e • Unigroup.of S = Unigroup.of (line u) + c • Unigroup.of ⊤ ∨
      e • Unigroup.of S = -Unigroup.of (line u) + c • Unigroup.of ⊤ := by
  rcases hS with h | h
  · obtain ⟨u, hu, rfl⟩ := of_line S h
    refine ⟨u, hu, 0, ?_⟩
    rcases he with rfl | rfl
    · left; simp
    · right; simp
  · obtain ⟨u, hu, e'⟩ := of_plane S h
    refine ⟨u, hu, e, ?_⟩
    rw [e']
    rcases he with rfl | rfl
    · right; rw [one_zsmul, one_zsmul]; abel
    · left; rw [neg_one_zsmul, neg_one_zsmul]; abel

theorem normal_form : ∀ (m : ℕ) (S : Fin m → ClosedSubmodule ℝ E3),
    (∀ i, Module.finrank ℝ (S i).toSubmodule = 1 ∨ Module.finrank ℝ (S i).toSubmodule = 2) →
    ∀ ε : Fin m → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) →
    ∃ P Q : List E3, (∀ p ∈ P, ‖p‖ = 1) ∧ (∀ q ∈ Q, ‖q‖ = 1) ∧ P.length + Q.length = m ∧
      ∃ n : ℤ, ∑ i, ε i • Unigroup.of (S i) = lineSum P - lineSum Q + n • Unigroup.of ⊤
  | 0, _, _, _, _ => ⟨[], [], by simp, by simp, rfl, 0, by simp⟩
  | m + 1, S, hS, ε, hε => by
    obtain ⟨P, Q, hP, hQ, hl, n, h⟩ := normal_form m (fun i => S i.succ) (fun i => hS i.succ)
      (fun i => ε i.succ) (fun i => hε i.succ)
    obtain ⟨u, hu, c, h0 | h0⟩ := term_form (S 0) (hS 0) (ε 0) (hε 0)
    · refine ⟨u :: P, Q, List.forall_mem_cons.2 ⟨hu, hP⟩, hQ, by simp; omega, c + n, ?_⟩
      rw [Fin.sum_univ_succ, h, h0, lineSum_cons, add_zsmul]; abel
    · refine ⟨P, u :: Q, hP, List.forall_mem_cons.2 ⟨hu, hQ⟩, by simp; omega, c + n, ?_⟩
      rw [Fin.sum_univ_succ, h, h0, lineSum_cons, add_zsmul]; abel

theorem proj_top_eq : proj (⊤ : ClosedSubmodule ℝ E3) = 1 := by
  ext1 x
  exact Submodule.starProjection_eq_self_iff.2 (by simp)

/-- The sum of the projections onto the lines of a list of vectors. -/
noncomputable def projSum (P : List E3) : E3 →L[ℝ] E3 :=
  (P.map fun p => proj (line p)).sum

theorem naturalMap_lineSum (P : List E3) : naturalMap E3 (lineSum P) = projSum P := by
  induction P with
  | nil => simp [projSum]
  | cons p P ih =>
    rw [lineSum_cons, map_add, ih, naturalMap_of]
    rfl

theorem naturalMap_form (P Q : List E3) (n : ℤ) :
    naturalMap E3 (lineSum P - lineSum Q + n • Unigroup.of ⊤)
      = projSum P - projSum Q + n • (1 : E3 →L[ℝ] E3) := by
  rw [map_add, map_sub, map_zsmul, naturalMap_lineSum, naturalMap_lineSum, naturalMap_of]
  change _ + n • proj (⊤ : ClosedSubmodule ℝ E3) = _
  rw [proj_top_eq]

/-- The trace in the standard basis. -/
noncomputable def tr (A : E3 →L[ℝ] E3) : ℝ :=
  ∑ j, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j) (A (EuclideanSpace.basisFun (Fin 3) ℝ j))

theorem tr_add (A B : E3 →L[ℝ] E3) : tr (A + B) = tr A + tr B := by
  simp only [tr, add_apply, inner_add_right, Finset.sum_add_distrib]

theorem tr_sub (A B : E3 →L[ℝ] E3) : tr (A - B) = tr A - tr B := by
  simp only [tr, sub_apply, inner_sub_right, Finset.sum_sub_distrib]

theorem tr_zsmul_one (n : ℤ) : tr (n • (1 : E3 →L[ℝ] E3)) = 3 * n := by
  have h : ∀ j, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)
      ((n • (1 : E3 →L[ℝ] E3)) (EuclideanSpace.basisFun (Fin 3) ℝ j)) = (n : ℝ) := fun j => by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_apply, one_apply_eq_self, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j]
    ring
  rw [tr, Finset.sum_congr rfl fun j _ => h j]
  simp

theorem tr_line {p : E3} (hp : ‖p‖ = 1) : tr (proj (line p)) = 1 := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner p p
  rw [real_inner_self_eq_norm_sq, hp, one_pow] at h
  rw [tr, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proj_line_apply hp, real_inner_smul_right, real_inner_comm p]

theorem tr_projSum (P : List E3) (hP : ∀ p ∈ P, ‖p‖ = 1) : tr (projSum P) = P.length := by
  induction P with
  | nil => simp [projSum, tr]
  | cons p P ih =>
    obtain ⟨hp, hP⟩ := List.forall_mem_cons.1 hP
    have e : projSum (p :: P) = proj (line p) + projSum P := rfl
    rw [e, tr_add, tr_line hp, ih hP, List.length_cons]
    push_cast; ring

theorem trace_eq (P Q : List E3) (hP : ∀ p ∈ P, ‖p‖ = 1) (hQ : ∀ q ∈ Q, ‖q‖ = 1) (n : ℤ)
    (h : projSum P - projSum Q + n • (1 : E3 →L[ℝ] E3) = 0) :
    (P.length : ℤ) - Q.length + 3 * n = 0 := by
  have := congrArg tr h
  rw [tr_add, tr_sub, tr_zsmul_one, tr_projSum P hP, tr_projSum Q hQ] at this
  have h0 : tr 0 = 0 := by simp [tr]
  rw [h0] at this
  exact_mod_cast this

/-- Three unit vectors whose projections sum to `1` are pairwise orthogonal. -/
theorem perp_of_sum_one {p q r : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h : proj (line p) + proj (line q) + proj (line r) = 1) :
    inner ℝ p q = 0 ∧ inner ℝ p r = 0 := by
  have := congrArg (fun A : E3 →L[ℝ] E3 => (inner ℝ p (A p) : ℝ)) h
  simp only [add_apply, one_apply_eq_self, proj_line_apply hp, proj_line_apply hq,
    proj_line_apply hr, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hp, one_pow, mul_one] at this
  rw [real_inner_comm p q, real_inner_comm p r] at this
  have a := mul_self_nonneg (inner ℝ p q : ℝ)
  have b := mul_self_nonneg (inner ℝ p r : ℝ)
  exact ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith)⟩

/-- The main case, when there are at least as many positive lines as negative ones. -/
theorem small
    (P Q : List E3) (hP : ∀ p ∈ P, ‖p‖ = 1) (hQ : ∀ q ∈ Q, ‖q‖ = 1) (n : ℤ)
    (hle : Q.length ≤ P.length) (h5 : P.length + Q.length ≤ 5)
    (h : projSum P - projSum Q + n • (1 : E3 →L[ℝ] E3) = 0) :
    lineSum P - lineSum Q + n • Unigroup.of ⊤ = 0 := by
  have ht := trace_eq P Q hP hQ n h
  have shapes : (P.length = 0 ∧ Q.length = 0 ∧ n = 0) ∨ (P.length = 1 ∧ Q.length = 1 ∧ n = 0) ∨
      (P.length = 2 ∧ Q.length = 2 ∧ n = 0) ∨ (P.length = 3 ∧ Q.length = 0 ∧ n = -1) ∨
      (P.length = 4 ∧ Q.length = 1 ∧ n = -1) := by omega
  rcases shapes with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · rw [List.length_eq_zero_iff] at a b
    subst a b
    simp
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 a
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 b
    simp only [projSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zero_zsmul, sub_eq_zero] at h
    simp only [lineSum_cons, lineSum_nil, add_zero, zero_zsmul]
    rw [proj_injective h, sub_self]
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 a
    obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 b
    simp only [projSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zero_zsmul, sub_eq_zero] at h
    have := lemma8 (hP p (by simp)) (hP q (by simp)) (hQ p' (by simp)) (hQ q' (by simp)) h
    simp only [lineSum_cons, lineSum_nil, add_zero, zero_zsmul, sub_eq_zero]
    exact this
  · obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 a
    rw [List.length_eq_zero_iff] at b
    subst b
    have hp := hP p (by simp)
    have hq := hP q (by simp)
    have hr := hP r (by simp)
    simp only [projSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sub_zero, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h
    rw [← add_assoc] at h
    obtain ⟨hpq, hpr⟩ := perp_of_sum_one hp hq hr h
    have h' : proj (line q) + proj (line p) + proj (line r) = 1 := by
      rw [add_comm (proj (line q))]; exact h
    have hqr := (perp_of_sum_one hq hp hr h').2
    simp only [lineSum_cons, lineSum_nil, add_zero, sub_zero, neg_one_zsmul, ← sub_eq_add_neg,
      sub_eq_zero]
    rw [← add_assoc]
    exact of_basis hp hq hr hpq hpr hqr
  · match P, a with
    | [p1, p2, p3, p4], _ =>
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 b
      have hp : ∀ i, ‖![p1, p2, p3, p4] i‖ = 1 := fun i => by
        fin_cases i <;> exact hP _ (by simp)
      have e : projSum [p1, p2, p3, p4] - projSum [t] + (-1 : ℤ) • (1 : E3 →L[ℝ] E3)
          = ∑ i, proj (line (![p1, p2, p3, p4] i)) - (1 + proj (line t)) := by
        simp only [projSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          neg_one_zsmul, Fin.sum_univ_four, Matrix.cons_val]
        abel
      rw [e, sub_eq_zero] at h
      have := lemma9 _ t hp (hQ t (by simp)) h
      simp only [Fin.sum_univ_four, Matrix.cons_val] at this
      have e' : lineSum [p1, p2, p3, p4] - lineSum [t] + (-1 : ℤ) • Unigroup.of ⊤
          = (Unigroup.of (line p1) + Unigroup.of (line p2) + Unigroup.of (line p3)
              + Unigroup.of (line p4))
            - (Unigroup.of (⊤ : ClosedSubmodule ℝ E3) + Unigroup.of (line t)) := by
        simp only [lineSum_cons, lineSum_nil, add_zero, neg_one_zsmul]
        abel
      rw [e', this, sub_self]

/-- A signed sum of at most five lines or planes, plus a multiple of the unit, which lies in the
kernel of the natural map is zero. -/
theorem optimal {m : ℕ} (hm : m ≤ 5) (S : Fin m → ClosedSubmodule ℝ E3)
    (hS : ∀ i, Module.finrank ℝ (S i).toSubmodule = 1 ∨ Module.finrank ℝ (S i).toSubmodule = 2)
    (ε : Fin m → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (n : ℤ)
    (hx : naturalMap E3 (∑ i, ε i • Unigroup.of (S i) + n • Unigroup.of ⊤) = 0) :
    ∑ i, ε i • Unigroup.of (S i) + n • Unigroup.of ⊤ = 0 := by
  obtain ⟨P, Q, hP, hQ, hl, c, h⟩ := normal_form m S hS ε hε
  have e : ∑ i, ε i • Unigroup.of (S i) + n • Unigroup.of ⊤
      = lineSum P - lineSum Q + (c + n) • Unigroup.of ⊤ := by
    rw [h, add_zsmul]; abel
  rw [e] at hx ⊢
  rw [naturalMap_form] at hx
  rcases le_total Q.length P.length with hle | hle
  · exact small P Q hP hQ _ hle (by omega) hx
  · have hx' : projSum Q - projSum P + (-(c + n)) • (1 : E3 →L[ℝ] E3) = 0 := by
      rw [← neg_eq_zero, ← hx, neg_zsmul]; abel
    have := small Q P hQ hP _ hle (by omega) hx'
    rw [← neg_eq_zero, ← this, neg_zsmul]; abel

end HJS.SixRays
