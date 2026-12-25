import SixRays.Lines
import SixRays.Gram

/-! Four lines of `ℝ³` whose projections sum to `1 + proj (line t)` have the class
`[ℝ³] + [line t]` in the unigroup. -/

namespace HJS.SixRays

private theorem proj_top :
    proj (⊤ : ClosedSubmodule ℝ E3) = 1 := by
  ext1 x
  exact Submodule.starProjection_eq_self_iff.2 (by simp)

/-- Three of the four lines are pairwise orthogonal. -/
private theorem case_three (p1 p2 p3 p4 t : E3) (h1 : ‖p1‖ = 1) (h2 : ‖p2‖ = 1) (h3 : ‖p3‖ = 1)
    (h12 : inner ℝ p1 p2 = 0) (h13 : inner ℝ p1 p3 = 0) (h23 : inner ℝ p2 p3 = 0)
    (h : proj (line p1) + proj (line p2) + proj (line p3) + proj (line p4)
      = 1 + proj (line t)) :
    Unigroup.of (line p1) + Unigroup.of (line p2) + Unigroup.of (line p3) + Unigroup.of (line p4)
      = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) + Unigroup.of (line t) := by
  have hb := of_basis h1 h2 h3 h12 h13 h23
  have hP := congrArg (naturalMap E3) hb
  simp only [map_add, naturalMap_of] at hP
  change proj (line p1) + proj (line p2) + proj (line p3) = proj (⊤ : ClosedSubmodule ℝ E3) at hP
  rw [proj_top] at hP
  rw [hP] at h
  rw [hb, proj_injective (add_left_cancel h)]

/-- The four lines form two orthogonal pairs. -/
private theorem case_pairs (p1 p2 p3 p4 t : E3) (h1 : ‖p1‖ = 1) (h2 : ‖p2‖ = 1) (h3 : ‖p3‖ = 1)
    (h4 : ‖p4‖ = 1) (ht : ‖t‖ = 1) (h12 : inner ℝ p1 p2 = 0) (h34 : inner ℝ p3 p4 = 0)
    (h : proj (line p1) + proj (line p2) + proj (line p3) + proj (line p4)
      = 1 + proj (line t)) :
    Unigroup.of (line p1) + Unigroup.of (line p2) + Unigroup.of (line p3) + Unigroup.of (line p4)
      = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) + Unigroup.of (line t) := by
  obtain ⟨m, hm, h1m, h2m⟩ := exists_normal h1 h2 h12
  obtain ⟨n, hn, h3n, h4n⟩ := exists_normal h3 h4 h34
  obtain ⟨a, b, ha, hb, -, -, -, hab⟩ := exists_orthonormal_perp t ht
  have hU := of_basis h1 h2 hm h12 h1m h2m
  have hV := of_basis h3 h4 hn h34 h3n h4n
  have hPU := congrArg (naturalMap E3) hU
  have hPV := congrArg (naturalMap E3) hV
  have hPt := congrArg (naturalMap E3) hab
  simp only [map_add, naturalMap_of] at hPU hPV hPt
  change proj (line p1) + proj (line p2) + proj (line m) = proj (⊤ : ClosedSubmodule ℝ E3) at hPU
  change proj (line p3) + proj (line p4) + proj (line n) = proj (⊤ : ClosedSubmodule ℝ E3) at hPV
  change proj (line t) + proj (line a) + proj (line b) = proj (⊤ : ClosedSubmodule ℝ E3) at hPt
  rw [proj_top] at hPU hPV hPt
  have hmn : proj (line m) + proj (line n) = proj (line a) + proj (line b) := by
    have e1 : proj (line m) = 1 - (proj (line p1) + proj (line p2)) :=
      eq_sub_of_add_eq' hPU
    have e2 : proj (line n) = 1 - (proj (line p3) + proj (line p4)) :=
      eq_sub_of_add_eq' hPV
    have e3 : proj (line a) + proj (line b) = 1 - proj (line t) :=
      eq_sub_of_add_eq' (by rwa [← add_assoc])
    have e4 : proj (line p3) + proj (line p4)
        = 1 + proj (line t) - (proj (line p1) + proj (line p2)) :=
      eq_sub_of_add_eq' (by rwa [← add_assoc])
    rw [e1, e2, e3, e4]
    abel
  have h8 := lemma8 hm hn ha hb hmn
  have eU := eq_sub_of_add_eq hU
  have eV := eq_sub_of_add_eq hV
  have eab : Unigroup.of (line a) + Unigroup.of (line b)
      = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) - Unigroup.of (line t) :=
    eq_sub_of_add_eq' (by rwa [← add_assoc])
  have emn : Unigroup.of (line n)
      = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) - Unigroup.of (line t)
        - Unigroup.of (line m) :=
    eq_sub_of_add_eq' (h8.trans eab)
  rw [add_assoc (Unigroup.of (line p1) + Unigroup.of (line p2)), eU, eV, emn]
  abel

/-- If the projections onto four lines of `ℝ³` sum to `1 + proj (line t)`, then the classes of the
four lines sum to `[ℝ³] + [line t]`. -/
theorem lemma9 (p : Fin 4 → E3) (t : E3) (hp : ∀ i, ‖p i‖ = 1) (ht : ‖t‖ = 1)
    (h : ∑ i, proj (line (p i)) = 1 + proj (line t)) :
    ∑ i, Unigroup.of (line (p i))
      = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) + Unigroup.of (line t) := by
  have hx : ∀ x : E3, ∑ i, inner ℝ (p i) x • p i = x + inner ℝ t x • t := fun x => by
    have := DFunLike.congr_fun h x
    simpa only [sum_apply, add_apply, one_apply_eq_self,
      proj_line_apply (hp _), proj_line_apply ht] using this
  have hsum : ∀ e : Equiv.Perm (Fin 4),
      proj (line (p (e 0))) + proj (line (p (e 1))) + proj (line (p (e 2)))
        + proj (line (p (e 3))) = 1 + proj (line t) := fun e => by
    rw [← h, ← Equiv.sum_comp e (fun i => proj (line (p i))), Fin.sum_univ_four]
  have hgoal : ∀ e : Equiv.Perm (Fin 4),
      Unigroup.of (line (p (e 0))) + Unigroup.of (line (p (e 1))) + Unigroup.of (line (p (e 2)))
        + Unigroup.of (line (p (e 3)))
        = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) + Unigroup.of (line t) →
      ∑ i, Unigroup.of (line (p i))
        = Unigroup.of (⊤ : ClosedSubmodule ℝ E3) + Unigroup.of (line t) := fun e he => by
    rw [← he, ← Equiv.sum_comp e (fun i => Unigroup.of (line (p i))), Fin.sum_univ_four]
  rcases four_lines_cases p t hp ht hx with ⟨e, h01, h02, h12⟩ | ⟨e, h01, h23⟩
  · exact hgoal e (case_three _ _ _ _ t (hp _) (hp _) (hp _) h01 h02 h12 (hsum e))
  · exact hgoal e (case_pairs _ _ _ _ t (hp _) (hp _) (hp _) (hp _) ht h01 h23 (hsum e))

end HJS.SixRays
