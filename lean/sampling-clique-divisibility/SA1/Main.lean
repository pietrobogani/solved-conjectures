import SA1.Idem
import SA1.Clique

namespace SA1

theorem mask_card : mask.card = 60 := by
  decide +kernel

theorem witness_isMaximum : IsMaximumDifferenceClique (idem mask) witness :=
  ⟨witness_clique, fun T hT => witness_card ▸ card_le_52 T hT⟩

theorem maximum_card (S : Finset (ZMod 1800)) (hS : IsMaximumDifferenceClique (idem mask) S) :
    S.card = 52 :=
  le_antisymm (card_le_52 S hS.1) (witness_card ▸ hS.2 witness witness_clique)

theorem not_dvd : ¬ (52 ∣ 1800) := by decide

theorem disproof : Disproof := by
  intro h
  have := h 1800 (idem mask) (idem_isCircularIdempotent mask) witness witness_isMaximum
  rw [witness_card] at this
  exact not_dvd this

end SA1
