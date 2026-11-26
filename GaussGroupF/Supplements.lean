import GaussGroupF.Core
import GaussGroupF.ModularGroup
import GaussGroupF.AbelianClassification

/-!
# Supplements: Non-Integer Derived Points and Nonabelian Groups with `f < 3`

This module adds three short consequences of the main formalization.

* **(A1) Non-integer accumulation points at every Cantor–Bendixson level.**
  `p² - p + 1` is odd for every `p`, and `f(ℤ₂ × ℤ₂) = 5/2` (`f_klein_four`). Taking `r`
  distinct odd primes in `prod_primes_mem_derivedSet` gives the point
  `(5/2) · ∏ (p² - p + 1)` of `derivedSet^[r] ImF`, which is half an odd integer
  (`derivedSet_contains_nonInteger`). Explicit instance: `35/2 = 7 · 5/2 ∈ derivedSet ImF`
  (`thirtyFive_div_two_mem_derivedSet`).
* **(A2) Nonabelian groups with `f < 3`.** The modular `2`-groups `M_{2^n}` (`n ≥ 4`) are
  nonabelian (`modularPGroup_not_comm`) with `f(M_{2^n}) = 3 - 1/2^{n-1} < 3`
  (`f_modularPGroup_two`, `exists_nonabelian_f_lt_three`). So the abelian classification of
  `f < 3` (`f_abelian_lt_three`) does not extend verbatim to all finite groups, and `3` is an
  accumulation point of the `f`-values of nonabelian groups
  (`accPt_three_in_ImFNonabelian`), in contrast with nothing below `3` accumulating on
  abelian groups (`no_accPt_ImFAbelian_lt_three`).
* **(A3) `f` and subgroup lattices.** `f(M_{2^n}) = f(ℤ_{2^{n-1}} × ℤ₂)`
  (`f_modularPGroup_two_eq_f_abelian`), while for odd `p`,
  `f(M_{p^n}) < f(ℤ_{p^{n-1}} × ℤ_p)` (`f_modularPGroup_lt_f_abelian`). Classically
  (Iwasawa) `M_{p^n}` and `ℤ_{p^{n-1}} × ℤ_p` have isomorphic subgroup lattices; that fact is
  not formalized here, but with it the second statement shows that `f` is not determined by
  the subgroup lattice.
-/

open scoped BigOperators
open Classical

namespace GaussGroupF

/-! ### (A1) Non-integer points in every derived set -/

/-- `p² - p + 1` is odd for every natural number `p`, because `p(p - 1)` is even. -/
lemma odd_sq_sub_self_add_one (p : ℕ) : Odd (p ^ 2 - p + 1) := by
  have h : p ^ 2 - p = p * (p - 1) := by rw [sq, Nat.mul_sub_one]
  rw [h]
  exact (Nat.even_mul_pred_self p).add_one

/-- A real number `N / 2` with `N` odd is not an integer. -/
lemma odd_div_two_ne_int (N : ℕ) (hN : Odd N) (z : ℤ) : (N : ℝ) / 2 ≠ (z : ℝ) := by
  intro h
  have h2 : ((N : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by push_cast; linarith
  have h3 : (N : ℤ) = 2 * z := Int.cast_injective h2
  obtain ⟨k, hk⟩ := hN
  omega

/-- `f(ℤ₂ × ℤ₂) = 5/2` (the case `p = 2`, `k = 1` of `f_zmod_pow_mul_zmod`). -/
theorem f_klein_four : f (Multiplicative (ZMod 2 × ZMod 2)) = 5 / 2 := by
  have h := f_two_pow_mul_two 1 le_rfl
  norm_num at h
  exact h

lemma card_klein_four : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
  rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]

/-- For every `r` there are `r` distinct odd primes. -/
lemma exists_finset_odd_primes (r : ℕ) :
    ∃ P : Finset ℕ, P.card = r ∧ ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
  induction r with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨P, hcard, hpr⟩ := ih
    obtain ⟨q, hqM, hqp⟩ := Nat.exists_infinite_primes (P.sup id + 3)
    have hq_not : q ∉ P := by
      intro hmem
      have : q ≤ P.sup id := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert q P, by rw [Finset.card_insert_of_notMem hq_not, hcard], fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact ⟨hqp, by omega⟩
    · exact hpr x hxP

/-- **Non-integer points at every level.** For every `r : ℕ`, the `r`-th derived set of
    `ImF` contains a real number that is not an integer, namely
    `(5/2) · ∏_{p ∈ P} (p² - p + 1)` for any `r` distinct odd primes `P`. -/
theorem derivedSet_contains_nonInteger (r : ℕ) :
    ∃ x ∈ derivedSet^[r] ImF, ∀ z : ℤ, x ≠ z := by
  obtain ⟨P, hcard, hP⟩ := exists_finset_odd_primes r
  have hcop : ∀ p ∈ P, Nat.Coprime p (Fintype.card (Multiplicative (ZMod 2 × ZMod 2))) := by
    intro p hp
    rw [card_klein_four]
    have h2 : Nat.Coprime p 2 :=
      (Nat.coprime_primes (hP p hp).1 Nat.prime_two).mpr (hP p hp).2
    exact h2.mul_right h2
  have hmem := prod_primes_mem_derivedSet P (fun p hp => (hP p hp).1)
    (Multiplicative (ZMod 2 × ZMod 2)) hcop
  rw [hcard] at hmem
  refine ⟨_, hmem, fun z => ?_⟩
  have hNodd : Odd (∏ p ∈ P, (p ^ 2 - p + 1)) :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p _ => odd_sq_sub_self_add_one p)
  have heq : (∏ p ∈ P, ((p ^ 2 - p + 1 : ℕ) : ℝ)) * (f (Multiplicative (ZMod 2 × ZMod 2)) : ℝ) =
      ((5 * ∏ p ∈ P, (p ^ 2 - p + 1) : ℕ) : ℝ) / 2 := by
    rw [f_klein_four, Nat.cast_mul, Nat.cast_prod]
    push_cast
    ring
  rw [heq]
  exact odd_div_two_ne_int _ ((by decide : Odd 5).mul hNodd) z

/-- Explicit instance (`P = {3}`): `35/2 = 7 · f(ℤ₂ × ℤ₂)` is an accumulation point of `ImF`. -/
theorem thirtyFive_div_two_mem_derivedSet : (35 / 2 : ℝ) ∈ derivedSet ImF := by
  have hcop : Nat.Coprime 3 (Fintype.card (Multiplicative (ZMod 2 × ZMod 2))) := by
    rw [card_klein_four]; norm_num
  have h := accPt_mul_in_ImF 3 (Multiplicative (ZMod 2 × ZMod 2)) hcop
  rw [f_klein_four] at h
  have h7 : ((3 ^ 2 - 3 + 1 : ℕ) : ℝ) * (((5 / 2 : ℚ)) : ℝ) = 35 / 2 := by norm_num
  rw [h7] at h
  exact h

/-- `35/2` is not an integer. -/
theorem thirtyFive_div_two_not_int (z : ℤ) : (35 / 2 : ℝ) ≠ z := by
  have h := odd_div_two_ne_int 35 (by decide) z
  norm_num at h ⊢
  exact h

/-! ### (A2) Nonabelian groups with `f < 3` -/

/-- `M_{p^n}` is nonabelian: the elements `(1, 0)` and `(0, 1)` do not commute. -/
theorem modularPGroup_not_comm (p n : ℕ) [Fact p.Prime] [Fact (3 ≤ n)] :
    ¬ ∀ x y : ModularPGroup p n, x * y = y * x := by
  intro hcomm
  have hxy := congrArg ModularPGroup.a (hcomm ⟨1, 0⟩ ⟨0, 1⟩)
  simp only [ModularPGroup.mul_a, ModularPGroup.modEmb_zero, zero_mul, add_zero, zero_add,
    mul_one] at hxy
  have h0 : ModularPGroup.modEmb p n 1 = 0 := by linear_combination -hxy
  have h10 : (1 : ZMod p) = 0 :=
    ModularPGroup.modEmb_inj (h0.trans (ModularPGroup.modEmb_zero p n).symm)
  exact one_ne_zero h10

/-- `f(M_{2^n}) = 3 - 1/2^{n-1}` for `n ≥ 4`. -/
theorem f_modularPGroup_two (n : ℕ) [Fact (3 ≤ n)] (hn : 4 ≤ n) :
    f (ModularPGroup 2 n) = 3 - 1 / (2 : ℚ) ^ (n - 1) := by
  rw [ModularPGroup.f_modularPGroup 2 n (fun _ => hn)]
  norm_num

/-- **Nonabelian groups with `f < 3`.** For every `n ≥ 4` the modular group `M_{2^n}` is
    nonabelian and `f(M_{2^n}) < 3`. -/
theorem exists_nonabelian_f_lt_three :
    ∀ n ≥ 4, ∀ [Fact (3 ≤ n)],
      ¬ (∀ x y : ModularPGroup 2 n, x * y = y * x) ∧ f (ModularPGroup 2 n) < 3 := by
  intro n hn _
  refine ⟨modularPGroup_not_comm 2 n, ?_⟩
  rw [f_modularPGroup_two n hn]
  have : (0 : ℚ) < 1 / 2 ^ (n - 1) := by positivity
  linarith

/-- Existential form: for every `n ≥ 4` some nonabelian finite group has `f = 3 - 1/2^{n-1}`. -/
theorem exists_nonabelian_f_eq (n : ℕ) (hn : 4 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      (¬ ∀ x y : G, x * y = y * x) ∧ f G = 3 - 1 / (2 : ℚ) ^ (n - 1) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  exact ⟨ModularPGroup 2 n, inferInstance, inferInstance, modularPGroup_not_comm 2 n,
    f_modularPGroup_two n hn⟩

/-- The image of `f` restricted to nonabelian finite groups. -/
def ImFNonabelian : Set ℝ :=
  {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    (¬ ∀ a b : G, a * b = b * a) ∧ (f G : ℝ) = x}

/-- `3` is an accumulation point of the `f`-values of nonabelian finite groups, approached
    from below by `f(M_{2^n}) = 3 - 1/2^{n-1}`. -/
theorem accPt_three_in_ImFNonabelian : AccPt (3 : ℝ) (Filter.principal ImFNonabelian) := by
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨G, iG, iF, hnc, hfG⟩ := exists_nonabelian_f_eq (max (k + 1) 4) (le_max_right _ _)
  have hx_mem : (f G : ℝ) ∈ ImFNonabelian := ⟨G, iG, iF, hnc, rfl⟩
  have hx_eq : (f G : ℝ) = 3 - (1 / 2 : ℝ) ^ (max (k + 1) 4 - 1) := by
    rw [hfG]; push_cast; rw [one_div_pow]
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (max (k + 1) 4 - 1) := by positivity
  have hx_ne : (f G : ℝ) ≠ 3 := by rw [hx_eq]; linarith
  have hdist : dist (f G : ℝ) 3 < ε := by
    rw [Real.dist_eq, hx_eq]
    have : 3 - (1 / 2 : ℝ) ^ (max (k + 1) 4 - 1) - 3 = -((1 / 2 : ℝ) ^ (max (k + 1) 4 - 1)) := by
      ring
    rw [this, abs_neg, abs_of_pos hpow_pos]
    calc (1 / 2 : ℝ) ^ (max (k + 1) 4 - 1) ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < ε := hk
  exact ⟨(f G : ℝ), hball hdist, hx_ne, hx_mem⟩

/-! ### (A3) `M_{p^n}` versus `ℤ_{p^{n-1}} × ℤ_p` -/

/-- `f(M_{2^n}) = f(ℤ_{2^{n-1}} × ℤ₂)` for `n ≥ 4`. -/
theorem f_modularPGroup_two_eq_f_abelian (n : ℕ) [Fact (3 ≤ n)] (hn : 4 ≤ n) :
    f (ModularPGroup 2 n) = f (Multiplicative (ZMod (2 ^ (n - 1)) × ZMod 2)) := by
  rw [f_modularPGroup_two n hn, f_two_pow_mul_two (n - 1) (by omega)]

/-- For an odd prime `p` and `n ≥ 3`, `f(M_{p^n}) < f(ℤ_{p^{n-1}} × ℤ_p)`; the gap is
    `(p² - p + 1) - (2p - 1) = (p - 1)(p - 2)`. -/
theorem f_modularPGroup_lt_f_abelian (p n : ℕ) [hp : Fact p.Prime] [hn : Fact (3 ≤ n)]
    (hp3 : 3 ≤ p) :
    f (ModularPGroup p n) < f (Multiplicative (ZMod (p ^ (n - 1)) × ZMod p)) := by
  have hn3 := hn.out
  rw [ModularPGroup.f_modularPGroup p n (fun h => by omega),
    f_zmod_pow_mul_zmod p (n - 1) (by omega)]
  have h1 : ((p ^ 2 - p + 1 : ℕ) : ℚ) = (p : ℚ) ^ 2 - p + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (Nat.le_self_pow two_ne_zero p)]; push_cast; ring
  have h2 : ((2 * p - 1 : ℕ) : ℚ) = 2 * (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h2]
  have hp3' : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  nlinarith

end GaussGroupF
