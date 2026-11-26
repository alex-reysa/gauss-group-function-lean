import GaussGroupF.Core
import GaussGroupF.Embedding
import GaussGroupF.ModularGroup
import GaussGroupF.AbelianClassification
import GaussGroupF.TableOne
import GaussGroupF.NineSemidirect
import GaussGroupF.Supplements
import GaussGroupF.Completions

/-!
# Accumulation Points and Small Values of the Group-Theoretical Gauss Function

Root module re-exporting all eight submodules of the `GaussGroupF` formalization accompanying
*"Accumulation points and small values of the group-theoretical Gauss function"* (resolving
the discreteness problem in Remark 3.4 of M. Tărnăuceanu, `arXiv:2611.34371`):

* `GaussGroupF.Core`: Definitions of `S`, `f`, `ImF`, `derivedSet`, coprime multiplicativity
  (`f_mul_coprime`), `f(ℤ_{p^k} × ℤ_p)`, `f(D₁₀) = 3`, `not_discrete_ImF`, infinite
  Cantor–Bendixson rank (`prod_primes_mem_derivedSet`, `derivedSet_nonempty`), and `f(D₈) = 7/2`.
* `GaussGroupF.Embedding`: Fundamental Embedding Identity (`sum_card_mulAut_iso_eq_card_inj`),
  closed forms for all rank-2 abelian `p`-groups (`f_zmod_pow_mul_zmod_pow`, `accPt_rank2_in_ImF`)
  and arbitrary-rank groups `ℤ_{p^k} × ℤ_p^r` (`f_zmod_pow_mul_elem_ab`, `accPt_elem_ab_in_ImF`).
* `GaussGroupF.ModularGroup`: Automorphism order and exact formula for the nonabelian modular
  `p`-groups `M_{p^n}` (`natCard_mulAut_modularPGroup`, `f_modularPGroup`,
  `accPt_two_mul_prime_sub_one`).
* `GaussGroupF.AbelianClassification`: Universal embedding bound
  (`S_add_abelian_pgroup_lower_bound`), Hillar–Rhea-free proof of the `p`-group case of
  `[FT23, Theorem 1.4]` (`f_abelian_pgroup_ge`), classification of all finite abelian groups
  with `f(G) < 3` (`f_abelian_2group_lt_three`, `f_abelian_lt_three`), and minimality of `3` as
  an accumulation point on finite abelian groups (`accPt_three_in_ImFAbelian`,
  `no_accPt_ImFAbelian_lt_three`).
* `GaussGroupF.TableOne`: Machine-checked verification and corrections for Table 1 of
  `arXiv:2611.34371` (`f_dihedral_three`, `f_dihedral_six`, `f_alternating_four`,
  `f_quaternion_two`, `f_quaternion_two_mul_zmod_two`).
* `GaussGroupF.NineSemidirect`: Inline erratum for `ℤ₉ ⋊ ℤ_{2^k}` (inverting action, `k ≥ 1`):
  `|Aut| = 27 · 2^k` and `f = 5` (`natCard_mulAut_nineSemidirect`, `f_nineSemidirect`; the
  source states `9 · 2^k` and `3`), via the general count
  `|Aut(ℤ_m ⋊ ℤ_{2^k})| = φ(m) · m · 2^{k-1}` for odd `m ≥ 3` (`natCard_mulAut_invSemidirect`)
  and the subgroup classification (`classify_nine`); also `f(ℤ₃ ⋊ ℤ_{2^k}) = 2`
  (`f_threeSemidirect`).
* `GaussGroupF.Supplements`: Non-integer points in every derived set
  (`derivedSet_contains_nonInteger`, `thirtyFive_div_two_mem_derivedSet`, `f_klein_four`);
  nonabelian groups with `f < 3` (`exists_nonabelian_f_lt_three`, `f_modularPGroup_two`) and
  `3` as an accumulation point of nonabelian `f`-values (`accPt_three_in_ImFNonabelian`);
  `f(M_{2^n}) = f(ℤ_{2^{n-1}} × ℤ₂)` and `f(M_{p^n}) < f(ℤ_{p^{n-1}} × ℤ_p)` for odd `p`
  (`f_modularPGroup_two_eq_f_abelian`, `f_modularPGroup_lt_f_abelian`).
* `GaussGroupF.Completions`: Full-strength statements of Theorem 5.2 as an equivalence
  (`f_abelian_lt_three_iff`, `f_abelian_lt_three_iff_values`,
  `f_of_mulEquiv_two_pow_mul_two_mul_odd`), the equality case of Theorem 5.1
  (`f_abelian_pgroup_eq_five_halves_iff`), `[FT23, Theorem 1.4]` for all finite noncyclic
  abelian groups (`f_abelian_noncyclic_ge`, `f_abelian_noncyclic_eq_five_halves_iff`,
  `ft23_theorem_one_four`), Corollary 5.4 as a set equality with `3` the least accumulation
  point (`ImFAbelian_inter_Ico_one_three`, `isLeast_derivedSet_ImFAbelian`), and the general
  final assertion of Theorem 4.2 (`accPt_mul_of_tendsto_pgroup`, which re-derives
  `accPt_mul_in_ImF` as `accPt_mul_in_ImF_of_tendsto`).
-/

namespace GaussGroupF

export ModularPGroup (natCard_mulAut_modularPGroup f_modularPGroup accPt_two_mul_prime_sub_one)
export InvSemidirect (natCard_mulAut_invSemidirect classify_nine)

end GaussGroupF
