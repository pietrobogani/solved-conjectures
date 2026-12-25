import SixRays.Statement
import SixRays.Counterexample
import SixRays.Optimal
import SixRays.FourLines

/-! Proofs of the statements: Theorem C (a), (b), Lemma 8, Lemma 9 and the exact minimum. -/

namespace HJS.SixRays

/-- The coordinates of the projection onto a line, as a matrix product. -/
private theorem proj_line_coord {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    proj (line p) x i = ∑ j, outer p i j * x j := by
  rw [proj_line_apply hp]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    outer, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem theoremC_a : TheoremCa := ⟨k_ne_zero, naturalMap_k⟩

theorem theoremC_b : TheoremCb := fun hm S hS ε hε n h => optimal hm S hS ε hε n h

theorem theoremC_b_rays : TheoremCbRays := (minimum_of theoremC_a theoremC_b).1

theorem lemma_8 : Lemma8 := fun p q p' q' hp hq hp' hq' h => by
  refine lemma8 hp hq hp' hq' ?_
  ext x i
  simp only [add_apply, PiLp.add_apply, proj_line_coord hp, proj_line_coord hq,
    proj_line_coord hp', proj_line_coord hq', ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := congrFun (congrFun h i) j
  rw [Matrix.add_apply, Matrix.add_apply] at e
  rw [e]

theorem lemma_9 : Lemma9 := fun p t hp ht h => by
  refine lemma9 p t hp ht ?_
  ext x i
  have e : ∀ j, ∑ k, outer (p k) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + outer t i j :=
    fun j => by
      have := congrFun (congrFun h i) j
      rwa [Matrix.sum_apply, Matrix.add_apply] at this
  simp only [sum_apply, add_apply, one_apply_eq_self, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.add_apply, proj_line_coord (hp _), proj_line_coord ht]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e, add_mul, Finset.sum_add_distrib]
  simp [Matrix.one_apply]

theorem min_rays : MinRays := (minimum_of theoremC_a theoremC_b).2.1

theorem min_lines_planes : MinLinesPlanes := (minimum_of theoremC_a theoremC_b).2.2

end HJS.SixRays
