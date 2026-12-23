import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! General lemmas on families of projections, used for magic unitaries. -/

namespace Faross

/-- Projections summing to `1` in a unital C⋆-algebra are pairwise orthogonal. -/
theorem mul_eq_zero_of_sum_eq_one {A ι : Type*} [CStarAlgebra A] [Fintype ι] {p : ι → A}
    (hp : ∀ i, IsStarProjection (p i)) (hsum : ∑ i, p i = 1) {i j : ι} (hij : i ≠ j) :
    p i * p j = 0 := by
  classical
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have key : ∑ k ∈ Finset.univ.erase j, star (p k * p j) * (p k * p j) = 0 := by
    have h : ∀ k, star (p k * p j) * (p k * p j) = p j * p k * p j := fun k => by
      rw [star_mul, (hp k).isSelfAdjoint.star_eq, (hp j).isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (p k), (hp k).isIdempotentElem.eq, ← mul_assoc]
    have htot : ∑ k, p j * p k * p j = p j := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, (hp j).isIdempotentElem.eq]
    have hjj : p j * p j * p j = p j := by
      rw [(hp j).isIdempotentElem.eq, (hp j).isIdempotentElem.eq]
    rw [Finset.sum_congr rfl fun k _ => h k,
      Finset.sum_erase_eq_sub (Finset.mem_univ j), htot, hjj, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => star_mul_self_nonneg (p k * p j)).1
    key i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
  exact (CStarRing.star_mul_self_eq_zero_iff _).1 hzero

/-- Self-adjoint `p`, `q` with `p * q * p = p * q` commute. -/
theorem commute_of_mul_mul_eq {R : Type*} [Semigroup R] [StarMul R] {p q : R}
    (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) (h : p * q * p = p * q) : Commute p q := by
  have h' := congrArg star h
  simp only [star_mul, hp.star_eq, hq.star_eq, ← mul_assoc] at h'
  exact h.symm.trans h'

end Faross
