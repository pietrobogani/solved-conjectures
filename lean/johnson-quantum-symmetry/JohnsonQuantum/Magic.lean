import JohnsonQuantum.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

namespace JohnsonQuantum

open Finset Matrix

variable {V B ι α : Type*} [Fintype V] [CStarAlgebra B]

/-- **A1.** Star projections summing to one are pairwise orthogonal. -/
theorem mul_eq_zero_of_sum_eq_one [Fintype ι] {p : ι → B} (hp : ∀ i, IsStarProjection (p i))
    (hsum : ∑ i, p i = 1) {i j : ι} (hij : i ≠ j) : p i * p j = 0 := by
  classical
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  have hle : p j ≤ 1 - p i := by
    rw [le_sub_iff_add_le', ← hsum, ← sum_pair (f := p) hij]
    exact sum_le_univ_sum_of_nonneg fun k => (hp k).nonneg
  have hi : star (p i) = p i := (hp i).isSelfAdjoint.star_eq
  have hj : star (p j) = p j := (hp j).isSelfAdjoint.star_eq
  have h1 : star (p j * p i) * (p j * p i) = p i * p j * p i := by
    rw [star_mul, hi, hj, mul_assoc, ← mul_assoc (p j), (hp j).isIdempotentElem.eq, mul_assoc]
  have h2 : p i * p j * p i ≤ 0 := by
    have := star_left_conjugate_le_conjugate hle (p i)
    rwa [hi, mul_sub, mul_one, (hp i).isIdempotentElem.eq, sub_mul,
      (hp i).isIdempotentElem.eq, sub_self] at this
  have h3 : p j * p i = 0 := by
    rw [← CStarRing.star_mul_self_eq_zero_iff]
    exact le_antisymm (h1 ▸ h2) (star_mul_self_nonneg _)
  have := congrArg star h3
  rwa [star_mul, hi, hj, star_zero] at this

namespace IsMagicUnitary

variable {u : Matrix V V B}

theorem row_orth (hu : IsMagicUnitary u) (x : V) {y y' : V} (h : y ≠ y') :
    u x y * u x y' = 0 :=
  mul_eq_zero_of_sum_eq_one (hu.proj x) (hu.row_sum x) h

theorem col_orth (hu : IsMagicUnitary u) {x x' : V} (y : V) (h : x ≠ x') :
    u x y * u x' y = 0 :=
  mul_eq_zero_of_sum_eq_one (p := fun a => u a y) (fun a => hu.proj a y) (hu.col_sum y) h

theorem transpose (hu : IsMagicUnitary u) : IsMagicUnitary u.transpose where
  proj x y := hu.proj y x
  row_sum := hu.col_sum
  col_sum := hu.row_sum

end IsMagicUnitary

omit [Fintype V] in
theorem Loc.transpose {u : Matrix V V B} {f : V → V → α} (h : Loc u f) : Loc u.transpose f :=
  fun x y z w hne => h y x w z hne.symm

/-- **A2.** A magic unitary commuting with the adjacency matrix respects adjacency. -/
theorem loc_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u : Matrix V V B}
    (hu : IsMagicUnitary u) (h : u * G.adjMatrix B = G.adjMatrix B * u) :
    Loc u (fun x z => G.Adj x z) := by
  classical
  intro x y z w hne
  have key : u x y * (u * G.adjMatrix B) x w * u z w
      = u x y * (G.adjMatrix B * u) x w * u z w := by rw [h]
  have hL : u x y * (u * G.adjMatrix B) x w * u z w = u x y * G.adjMatrix B y w * u z w := by
    rw [mul_apply, mul_sum, sum_eq_single y]
    · rw [← mul_assoc (u x y), (hu.proj x y).isIdempotentElem.eq]
    · intro b _ hb
      rw [← mul_assoc (u x y), hu.row_orth x hb.symm, zero_mul]
    · simp
  have hR : u x y * (G.adjMatrix B * u) x w * u z w = u x y * G.adjMatrix B x z * u z w := by
    rw [mul_apply, mul_sum, sum_mul, sum_eq_single z]
    · rw [mul_assoc, mul_assoc (G.adjMatrix B x z), (hu.proj z w).isIdempotentElem.eq, ← mul_assoc]
    · intro b _ hb
      rw [mul_assoc, mul_assoc (G.adjMatrix B x b), hu.col_orth w hb, mul_zero, mul_zero]
    · simp
  rw [hL, hR] at key
  simp only [SimpleGraph.adjMatrix_apply] at key
  by_cases h1 : G.Adj x z <;> by_cases h2 : G.Adj y w
  · exact absurd (propext (iff_of_true h1 h2)) hne
  · simpa [h1, h2] using key.symm
  · simpa [h1, h2] using key
  · exact absurd (propext (iff_of_false h1 h2)) hne

/-- Adding the diagonal to a respected relation. -/
theorem Loc.eq_or {u : Matrix V V B} (hu : IsMagicUnitary u) {r : V → V → Prop}
    (h : Loc u r) : Loc u (fun x z => x = z ∨ r x z) := by
  intro x y z w hne
  by_cases h1 : x = z <;> by_cases h2 : y = w
  · exact absurd (propext (iff_of_true (Or.inl h1) (Or.inl h2))) hne
  · subst h1; exact hu.row_orth x h2
  · subst h2; exact hu.col_orth y h1
  · exact h x y z w fun e => hne (by simp only [h1, h2, false_or, e])

end JohnsonQuantum
