import JohnsonQuantum.Core
import JohnsonQuantum.Small
import JohnsonQuantum.Examples

namespace JohnsonQuantum

universe w

/-- No quantum symmetry for `J(n, k)` with `2 ≤ k ≤ n - 2` and `5 ≤ n`. -/
theorem not_hasQuantumSymmetry_of_middle {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hn : 5 ≤ n) :
    ¬ HasQuantumSymmetry.{w} (johnson n k) := by
  classical
  rintro ⟨B, _, u, hu, hcomm, x, y, z, t, hc⟩
  have hadj := loc_adj (johnson n k) hu hcomm
  exact hc (commute_of_loc_inter hk hkn hn hu (loc_inter hu (hadj.eq_or hu)) x y z t)

/-- `J(n, k)` has quantum symmetry exactly for the complete graphs on at least four vertices and
for the octahedron. -/
theorem hasQuantumSymmetry_johnson_iff (n k : ℕ) :
    HasQuantumSymmetry.{w} (johnson n k)
      ↔ (4 ≤ n ∧ (k = 1 ∨ k + 1 = n)) ∨ (n = 4 ∧ k = 2) := by
  constructor
  · intro h
    by_cases hs : n ≤ 3 ∨ k = 0 ∨ n ≤ k
    · exact absurd h (not_hasQuantumSymmetry_of_small hs)
    by_cases he : k = 1 ∨ k + 1 = n
    · exact Or.inl ⟨by omega, he⟩
    by_cases h4 : n = 4
    · exact Or.inr ⟨h4, by omega⟩
    exact absurd h (not_hasQuantumSymmetry_of_middle (by omega) (by omega) (by omega))
  · rintro (⟨hn, hk⟩ | ⟨rfl, rfl⟩)
    · exact hasQuantumSymmetry_johnson_one hn hk
    · exact hasQuantumSymmetry_johnson_four_two

/-- The classification of the Johnson graphs with quantum symmetry. -/
theorem classification : Classification.{w} :=
  fun n k _ _ => hasQuantumSymmetry_johnson_iff n k

theorem not_hasQuantumSymmetry_johnson_six_three :
    ¬ HasQuantumSymmetry.{w} (johnson 6 3) :=
  not_hasQuantumSymmetry_of_middle (by omega) (by omega) (by omega)

end JohnsonQuantum
