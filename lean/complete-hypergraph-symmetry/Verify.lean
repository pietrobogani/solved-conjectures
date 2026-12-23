import Faross.Main

example : Faross.Answer.{0, 0} := Faross.answer
example : Faross.GeneralAnswer.{0, 0} := Faross.general_answer
example : Faross.UniversalExists.{0} := Faross.universal_exists

#print axioms Faross.answer
#print axioms Faross.general_answer
#print axioms Faross.universal_exists

-- main lemma of each module
#print axioms Faross.mul_eq_zero_of_sum_eq_one
#print axioms Faross.Hypergraph.rel_symV_symE
#print axioms Faross.Hypergraph.classicalSolutions
#print axioms Faross.lift_perm
#print axioms Faross.complete_isUniversal
#print axioms Faross.autPlusIso_of_isUniversal
#print axioms Faross.isUniversal_aut
#print axioms Faross.IsMagicUnitary.commute_of_card_le_three
#print axioms Faross.exists_magic_not_commute
#print axioms Faross.exists_isUniversal
#print axioms Faross.inclusionInSymmetricPlus
