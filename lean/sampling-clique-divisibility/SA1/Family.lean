import SA1.Main
import SA1.Pull

namespace SA1

theorem family (m : ℕ) [NeZero m] :
    IsCircularIdempotent (idem (pull m mask)) ∧
    (∃ S, IsMaximumDifferenceClique (idem (pull m mask)) S) ∧
    (∀ S, IsMaximumDifferenceClique (idem (pull m mask)) S → S.card = 52 * m ∧ ¬ S.card ∣ 1800 * m) := by
  obtain ⟨S, hS, hcard⟩ := exists_pull_clique m mask witness witness_clique
  rw [witness_card] at hcard
  have hle : ∀ T, IsDifferenceClique (idem (pull m mask)) T → T.card ≤ 52 * m :=
    fun T hT => pull_card_le m mask card_le_52 T hT
  refine ⟨idem_isCircularIdempotent _, ⟨S, hS, fun T hT => hcard ▸ hle T hT⟩, fun S' hS' => ?_⟩
  have h1 := hle S' hS'.1
  have h2 := hS'.2 S hS
  have h : S'.card = 52 * m := by omega
  refine ⟨h, fun hd => ?_⟩
  rw [h] at hd
  exact not_dvd (Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (NeZero.ne m)) hd)

end SA1
