import QI1.Records
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Closed ball: separation and basic facts about gens (A1) -/

set_option linter.unusedSectionVars false

open Finset
noncomputable section
open scoped Classical
namespace QI1
variable {d : ℕ} [NeZero d]

theorem E_supp {S : Finset ℕ} {e : ℕ → ℝ} (he : e ∈ E d S) : ∀ i ∉ S, e i = 0 := by
  intro i hi
  simp only [E, Finset.mem_image] at he
  obtain ⟨I, -, rfl⟩ := he
  simp [evec, hi]

theorem E_nonneg {S : Finset ℕ} {e : ℕ → ℝ} (he : e ∈ E d S) : ∀ i, 0 ≤ e i := by
  intro i
  simp only [E, Finset.mem_image] at he
  obtain ⟨I, -, rfl⟩ := he
  unfold evec power
  split_ifs
  · positivity
  · exact le_rfl

theorem gens_finite : (gens d).Finite := by
  refine (Finset.finite_toSet ((orbits d).powerset.biUnion (fun S => (E d S).image (gen S)))).subset ?_
  rintro g ⟨S, hS, -, e, he, rfl⟩
  simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_powerset, Set.mem_iUnion, Finset.coe_image]
  exact ⟨S, hS, e, he, rfl⟩

theorem gen_supp {S : Finset ℕ} {e : ℕ → ℝ} (he : e ∈ E d S) : ∀ i ∉ S, gen S e i = 0 := by
  intro i hi; simp [gen, E_supp he i hi]

theorem gens_supp {g : ℕ → ℝ} (hg : g ∈ gens d) : ∀ i ∉ orbits d, g i = 0 := by
  obtain ⟨S, hS, -, e, he, rfl⟩ := hg
  intro i hi
  exact gen_supp he i (fun h => hi (hS h))

theorem gens_nonneg {g : ℕ → ℝ} (hg : g ∈ gens d) : ∀ i, 0 ≤ g i := by
  obtain ⟨S, hS, -, e, he, rfl⟩ := hg
  intro i
  have : 0 ≤ ∑ j ∈ S, e j := Finset.sum_nonneg (fun j _ => E_nonneg he j)
  exact div_nonneg (E_nonneg he i) (by linarith)

/-- pairing on `orbits d` of a linear functional with vectors supported on `orbits d`. -/
theorem sep_functional (f : (ℕ → ℝ) →L[ℝ] ℝ) {y : ℕ → ℝ} (hy : ∀ i ∉ orbits d, y i = 0) :
    f y = dot (orbits d) (fun i => f (Pi.single i 1)) y := by
  have : y = ∑ i ∈ orbits d, y i • (Pi.single i (1 : ℝ) : ℕ → ℝ) := by
    funext j
    by_cases hj : j ∈ orbits d
    · simp [Finset.sum_apply, Pi.single_apply, hj]
    · simp [Finset.sum_apply, Pi.single_apply, hy j hj]
  conv_lhs => rw [this]
  simp [dot, map_sum, mul_comm]

/-- A1: separation. -/
theorem separation {x : ℕ → ℝ} (hx : ∀ i ∉ orbits d, x i = 0)
    (hxG : x ∉ convexHull ℝ (insert (0 : ℕ → ℝ) (gens d))) :
    ∃ c : ℕ → ℝ, (∀ g ∈ gens d, dot (orbits d) c g ≤ 1) ∧ 1 < dot (orbits d) c x := by
  have hfin : (insert (0 : ℕ → ℝ) (gens d)).Finite := gens_finite.insert 0
  obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull ℝ).isClosed hxG
  have h0 : u < f 0 := hfb 0 (subset_convexHull ℝ _ (Set.mem_insert _ _))
  rw [map_zero] at h0
  have key : ∀ y, (∀ i ∉ orbits d, y i = 0) →
      dot (orbits d) (fun i => f (Pi.single i 1) / u) y = f y / u := by
    intro y hy
    rw [sep_functional f hy, dot, dot, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨fun i => f (Pi.single i 1) / u, fun g hg => ?_, ?_⟩
  · rw [key g (gens_supp hg)]
    have := hfb g (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hg))
    rw [div_le_one_of_neg h0]; exact this.le
  · rw [key x hx]
    rw [lt_div_iff_of_neg h0]; linarith

end QI1
