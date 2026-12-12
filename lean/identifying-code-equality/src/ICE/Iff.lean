import ICE.Main

/-! Module `ICE.Iff` (S5): the iff form of the question. `closedNbhd` and `IsIdentifyingCode`
come from `ICE.Lib` (character-for-character the definitions of `formalization/StatementIff.lean`);
`IsIdNumber` and `idNumber_eq_two_thirds_iff` are copied from it verbatim. -/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k` is the minimum size of an identifying code of `G` (`γ^ID(G) = k`), stated relationally
so no junk value arises for graphs without an identifying code. -/
def IsIdNumber (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∃ C, IsIdentifyingCode G C ∧ C.card = k) ∧ ∀ C, IsIdentifyingCode G C → k ≤ C.card

/-- Identifying codes are transported along graph isomorphisms. -/
theorem IsIdentifyingCode.map_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) {C : Finset V} (hC : IsIdentifyingCode G C) :
    IsIdentifyingCode H (C.image e) := by
  have key : ∀ v, closedNbhd H (e v) ∩ C.image e = (closedNbhd G v ∩ C).image e := by
    intro v
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    simp only [mem_inter, mem_image, closedNbhd_mem]
    constructor
    · rintro ⟨h1, a, ha, hae⟩
      have : a = w := e.injective hae
      subst this
      refine ⟨a, ⟨?_, ha⟩, rfl⟩
      rcases h1 with h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr (e.map_adj_iff.mp h)
    · rintro ⟨a, ⟨h1, ha⟩, hae⟩
      have : a = w := e.injective hae
      subst this
      refine ⟨?_, a, ha, rfl⟩
      rcases h1 with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (e.map_adj_iff.mpr h)
  refine ⟨fun u => ?_, fun u v huv => ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective u
    rw [key]
    exact (hC.1 v).image e
  · obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    rw [key, key] at huv
    exact congrArg e (hC.2 a b (image_injective e.injective huv))

/-- arXiv:2403.17877v4, Section 5: among finite connected triangle-free cubic graphs,
`γ^ID(G) = 2n/3` holds exactly for the graphs isomorphic to `K_{3,3}`. -/
theorem idNumber_eq_two_thirds_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htf : G.CliqueFree 3) (hcub : G.IsRegularOfDegree 3) :
    (∃ k, IsIdNumber G k ∧ 3 * k = 2 * Fintype.card V) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  constructor
  · rintro ⟨k, hk, h3⟩
    by_contra hne
    obtain ⟨C, hC, hlt⟩ := exists_small_identifying_code G hconn htf hcub (not_nonempty_iff.mp hne)
    have := hk.2 C hC
    omega
  · rintro ⟨e⟩
    have hn : Fintype.card V = 6 := by
      simpa using Fintype.card_congr e.toEquiv
    refine ⟨4, ⟨?_, fun C hC => ?_⟩, by omega⟩
    · obtain ⟨C, hC, hc⟩ := K33_exists_code_card_four
      exact ⟨C.image e.symm, IsIdentifyingCode.map_iso e.symm hC, by rw [card_image_of_injective _ e.symm.injective]; exact hc⟩
    · have := K33_code_card_ge_four _ (IsIdentifyingCode.map_iso e hC)
      rwa [card_image_of_injective _ e.injective] at this

end IdentifyingCodeEquality

#print axioms IdentifyingCodeEquality.idNumber_eq_two_thirds_iff
