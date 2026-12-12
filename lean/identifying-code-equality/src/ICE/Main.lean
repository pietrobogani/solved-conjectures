import ICE.Assembly
import ICE.CodesIdentifying
import ICE.Budget

/-! Module `ICE.Main` (S1): the main theorem `exists_small_identifying_code`, assembled from
`ICE.Assembly` (`peeling`, `double_labels`, `card_code_le`), `ICE.CodesIdentifying` (`codes_identifying`)
and `ICE.Budget` (`budget`, `exists_alloc_le_one`). Statement exactly as `formalization/Statement.lean`. -/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem alloc_sum_lt (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (hA : IsMaxCut G A) :
    ∑ v, alloc G A v < 2 * Fintype.card V := by
  obtain ⟨v, hv⟩ := Budget.exists_alloc_le_one G hconn hcub htf hK hA
  have := Finset.sum_lt_sum (s := univ) (f := alloc G A) (g := fun _ => 2)
    (fun i _ => alloc_le_two G i) ⟨v, mem_univ _, by omega⟩
  simpa [sum_const, card_univ, mul_comm] using this

/-- Main theorem (statement exactly as in `formalization/Statement.lean`). -/
theorem exists_small_identifying_code (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htf : G.CliqueFree 3) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    ∃ C : Finset V, IsIdentifyingCode G C ∧ 3 * C.card < 2 * Fintype.card V := by
  obtain ⟨A, hA⟩ := exists_max_cut G
  have h1 := codes_identifying G hconn hcub htf hK hA A (Or.inl rfl)
  have h2 := codes_identifying G hconn hcub htf hK hA Aᶜ (Or.inr rfl)
  have c1 := card_code_le G hconn hcub htf hK hA A (Or.inl rfl)
  have c2 := card_code_le G hconn hcub htf hK hA Aᶜ (Or.inr rfl)
  have hb := Budget.budget G hconn hcub htf hK hA
  have hs := alloc_sum_lt G hconn hcub htf hK hA
  have hn : Aᶜ.card = Fintype.card V - A.card := card_compl A
  have hA' : A.card ≤ Fintype.card V := card_le_univ A
  by_cases h : (CW G hconn hcub htf hK hA A).card ≤ (CW G hconn hcub htf hK hA Aᶜ).card
  · exact ⟨_, h1, by omega⟩
  · exact ⟨_, h2, by omega⟩

end IdentifyingCodeEquality

#print axioms IdentifyingCodeEquality.exists_small_identifying_code
