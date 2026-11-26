import GaussGroupF

/-!
# Axiom audit for `GaussGroupF`

Standalone file, not part of the `GaussGroupF` library. Run it after `lake build` with

    lake env lean Axioms.lean

Every declaration below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
Names are written as in Table 2 (`tab:lean`) of the paper, under `open GaussGroupF`.
-/

open GaussGroupF

/-! ## Table 2 of the paper -/

-- Lemma 2.1 (Fundamental Embedding Identity), module Embedding
#print axioms sum_card_mulAut_iso_eq_card_inj
#print axioms sum_card_addAut_iso_eq_card_inj
-- Proposition 2.3 (coprime multiplicativity), module Core
#print axioms f_mul_coprime
#print axioms S_mul_coprime
-- Theorem 3.1 (rank-2 abelian p-groups), module Embedding
#print axioms f_zmod_pow_mul_zmod_pow
-- Corollary 3.2, module Core
#print axioms f_zmod_pow_mul_zmod
#print axioms f_two_pow_mul_two
-- Theorem 3.3 (Z_{p^k} x Z_p^r), module Embedding
#print axioms f_zmod_pow_mul_elem_ab
-- Theorem 3.4 (modular p-groups), module ModularGroup
#print axioms natCard_mulAut_modularPGroup
#print axioms f_modularPGroup
-- Theorem 4.1 (not discrete), module Core
#print axioms not_discrete_ImF
#print axioms three_mem_ImF
#print axioms accPt_three_in_ImF
#print axioms f_dihedral_five
-- Theorem 4.2 (families of accumulation points), modules Core, Embedding, ModularGroup
#print axioms accPt_two_mul_prime_sub_one
#print axioms accPt_prime_in_ImF
#print axioms accPt_rank2_in_ImF
#print axioms accPt_elem_ab_in_ImF
#print axioms accPt_mul_in_ImF
-- Theorem 4.3 (infinite Cantor-Bendixson rank), module Core
#print axioms prod_primes_mem_derivedSet
#print axioms derivedSet_nonempty
-- Theorem 5.1 (universal embedding bound), module AbelianClassification
#print axioms S_add_abelian_pgroup_lower_bound
#print axioms f_abelian_pgroup_ge
-- Theorem 5.2 (abelian groups with f < 3), module AbelianClassification
#print axioms f_abelian_lt_three
#print axioms f_abelian_2group_lt_three
#print axioms f_eq_one_of_isCyclic
-- Corollary 5.4 (minimality of 3 on abelian groups), module AbelianClassification
#print axioms accPt_three_in_ImFAbelian
#print axioms no_accPt_ImFAbelian_lt_three
-- Table 1 corrections, modules Core and TableOne
#print axioms f_dihedral_four
#print axioms f_dihedral_three
#print axioms f_dihedral_six
#print axioms f_alternating_four
#print axioms f_quaternion_two
#print axioms f_quaternion_two_mul_zmod_two

/-! ## New module `NineSemidirect` (inline erratum for `Z9 ⋊ Z_{2^k}`) -/

#print axioms natCard_mulAut_invSemidirect
#print axioms natCard_mulAut_nineSemidirect
#print axioms natCard_mulAut_threeSemidirect
#print axioms natCard_mulAut_K
#print axioms classify_nine
#print axioms InvSemidirect.classify_three
#print axioms f_nineSemidirect
#print axioms f_threeSemidirect

/-! ## New module `Supplements` -/

#print axioms f_klein_four
#print axioms derivedSet_contains_nonInteger
#print axioms thirtyFive_div_two_mem_derivedSet
#print axioms thirtyFive_div_two_not_int
#print axioms modularPGroup_not_comm
#print axioms f_modularPGroup_two
#print axioms exists_nonabelian_f_lt_three
#print axioms exists_nonabelian_f_eq
#print axioms accPt_three_in_ImFNonabelian
#print axioms f_modularPGroup_two_eq_f_abelian
#print axioms f_modularPGroup_lt_f_abelian

/-! ## New module `Completions` (full-strength statements of Theorems 4.2, 5.1, 5.2, Cor. 5.3, 5.4) -/

-- Theorem 5.2 as an equivalence, with values
#print axioms f_two_pow_mul_two_mul_odd
#print axioms f_of_mulEquiv_two_pow_mul_two_mul_odd
#print axioms f_abelian_lt_three_iff
#print axioms f_abelian_lt_three_iff_values
-- Theorem 5.1, equality case
#print axioms f_abelian_pgroup_eq_five_halves_iff
-- Corollary 5.3 = [FT23, Theorem 1.4] for all finite noncyclic abelian groups
#print axioms f_abelian_noncyclic_ge
#print axioms f_abelian_noncyclic_eq_five_halves_iff
#print axioms ft23_theorem_one_four
-- Corollary 5.4, set equality and minimality
#print axioms ImFAbelian_inter_Ico_one_three
#print axioms isLeast_derivedSet_ImFAbelian
-- Theorem 4.2, final assertion
#print axioms accPt_mul_of_tendsto_pgroup
#print axioms accPt_mul_in_ImF_of_tendsto
