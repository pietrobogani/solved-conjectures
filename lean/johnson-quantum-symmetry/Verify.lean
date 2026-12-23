import JohnsonQuantum.Main
import JohnsonQuantum.TheoremE
import JohnsonQuantum.Kneser
import JohnsonQuantum.Automorphism

/-! Axiom report for the Johnson graph classification and for Theorem E. -/

universe w

open JohnsonQuantum

example : Classification.{w} := classification

#print axioms classification
#print axioms hasQuantumSymmetry_johnson_iff
#print axioms not_hasQuantumSymmetry_johnson_six_three
#print axioms theorem_E
#print axioms exists_theta_one
#print axioms loc_inter_of_scheme
#print axioms automorphism_iff
#print axioms aut_mulEquiv
#print axioms aut_mulEquiv_balanced
#print axioms not_hasQuantumSymmetry_kneser
#print axioms hasQuantumSymmetry_compl_iff
#print axioms mul_eq_zero_of_sum_eq_one
#print axioms loc_adj
#print axioms loc_inter
#print axioms Loc.sum_eq
#print axioms exists_compression
#print axioms quad_rel
#print axioms IsCompression.block
#print axioms Line.sq_comm
#print axioms IsRect.sq_comm
#print axioms IsRect'.triple
#print axioms IsRect'.key
#print axioms strip_comm
#print axioms Strip.quad
#print axioms Block.commute_of_ne
#print axioms Block.commute_of_eq
#print axioms commute_of_compression
#print axioms commute_of_loc_inter
#print axioms commute_of_card_le_three
#print axioms not_hasQuantumSymmetry_of_small
#print axioms hasQuantumSymmetry_of_disjoint_involutions
#print axioms hasQuantumSymmetry_johnson_one
#print axioms hasQuantumSymmetry_johnson_four_two
#print axioms lift_eq_zero
#print axioms interMatrix_comm
#print axioms eq_zero_of_marginals
