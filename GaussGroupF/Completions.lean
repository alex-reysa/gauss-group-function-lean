import GaussGroupF.Supplements
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completions: Full Statements of Theorems 4.2, 5.1, 5.2 and Corollaries 5.3, 5.4

This module states, in the exact strength of the paper, five results whose main content is
proved in `GaussGroupF.Core` and `GaussGroupF.AbelianClassification`.

* **Theorem 5.2 as an equivalence.** For a finite abelian group `G`, `f(G) < 3` if and only if
  `G` is cyclic or `G ≅ (ℤ_{2^k} × ℤ₂) × ℤ_m` with `k ≥ 1` and `m` odd
  (`f_abelian_lt_three_iff`, and with the values `f(G) = 1`, `f(G) = 3 - 2^{-k}` in
  `f_abelian_lt_three_iff_values`). The value in case (b) holds for every group isomorphic to
  `(ℤ_{2^k} × ℤ₂) × ℤ_m` (`f_of_mulEquiv_two_pow_mul_two_mul_odd`).
* **Equality case of Theorem 5.1.** A finite noncyclic abelian `p`-group `P` has
  `f(P) = 5/2` if and only if `p = 2` and `P ≅ ℤ₂ × ℤ₂`
  (`f_abelian_pgroup_eq_five_halves_iff`).
* **`[FT23, Theorem 1.4]` (Corollary 5.3) for all finite abelian groups.** Every finite noncyclic abelian group
  `G` has `f(G) ≥ 5/2`, with equality if and only if `G ≅ (ℤ₂ × ℤ₂) × ℤ_m` with `m` odd
  (`f_abelian_noncyclic_ge`, `f_abelian_noncyclic_eq_five_halves_iff`, combined in
  `ft23_theorem_one_four`).
* **Corollary 5.4 as a set equality.** `Im(f|_ab) ∩ [1, 3) = {1} ∪ {3 - 2^{-k} : k ≥ 1}`
  (`ImFAbelian_inter_Ico_one_three`), and `3` is the least element of `Im(f|_ab)'`
  (`isLeast_derivedSet_ImFAbelian`).
* **The "Moreover" of Theorem 4.2.** If finite `p`-groups `P_k` satisfy `f(P_k) → α` with
  `f(P_k) ≠ α`, and `H` is a finite group with `p ∤ |H|`, then `α · f(H) ∈ Im(f)'`
  (`accPt_mul_of_tendsto_pgroup`). This generalizes `accPt_mul_in_ImF`, which is the case
  `P_k = ℤ_{p^k} × ℤ_p` (re-derived from it in `accPt_mul_in_ImF_of_tendsto`).
-/

open scoped BigOperators
open Classical

namespace GaussGroupF

/-! ### Theorem 5.2: the value in case (b) and the equivalence -/

/-- `ℤ_{2^1} ≅ ℤ₂`. -/
private def zmodTwoPowOneEquiv : ZMod (2 ^ 1) ≃+ ZMod 2 :=
  (ZMod.ringEquivCongr (pow_one 2)).toAddEquiv

/-- `(ℤ_{2^1} × ℤ₂) × ℤ_m ≅ (ℤ₂ × ℤ₂) × ℤ_m`. -/
private def kleinTypeEquiv (m : ℕ) :
    Multiplicative (ZMod (2 ^ 1) × ZMod 2) × Multiplicative (ZMod m) ≃*
      Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod m) :=
  (AddEquiv.toMultiplicative (zmodTwoPowOneEquiv.prodCongr (AddEquiv.refl (ZMod 2)))).prodCongr
    (MulEquiv.refl _)

/-- If `1 ≤ k` and `3 - 1/2^k = 5/2`, then `k = 1`. -/
private lemma eq_one_of_three_sub_one_div_two_pow {k : ℕ} (hk : 1 ≤ k)
    (h : (3 : ℚ) - 1 / 2 ^ k = 5 / 2) : k = 1 := by
  by_contra hne
  have hk2 : 2 ≤ k := by omega
  have h4 : (4 : ℚ) ≤ 2 ^ k := by
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
  have : (1 : ℚ) / 2 ^ k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  linarith

/-- For `k ≥ 1`, `1/2^k ≤ 1/2`. -/
private lemma one_div_two_pow_le_half {k : ℕ} (hk : 1 ≤ k) : (1 : ℚ) / 2 ^ k ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  calc (2 : ℚ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk

/-- `f((ℤ_{2^k} × ℤ₂) × ℤ_m) = 3 - 1/2^k` for `k ≥ 1` and odd `m`. -/
theorem f_two_pow_mul_two_mul_odd (k : ℕ) (hk : 1 ≤ k) (m : ℕ) [NeZero m] (hm : Odd m) :
    f (Multiplicative (ZMod (2 ^ k) × ZMod 2) × Multiplicative (ZMod m)) =
      3 - 1 / (2 ^ k : ℚ) := by
  have hcop : Nat.Coprime (Fintype.card (Multiplicative (ZMod (2 ^ k) × ZMod 2)))
      (Fintype.card (Multiplicative (ZMod m))) := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_succ]
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  rw [f_mul_coprime _ _ hcop, f_two_pow_mul_two k hk, f_eq_one_of_isCyclic, mul_one]

/-- **Theorem 5.2(b), value.** Every finite group `G ≅ (ℤ_{2^k} × ℤ₂) × ℤ_m` with `k ≥ 1` and
    `m` odd has `f(G) = 3 - 1/2^k`. -/
theorem f_of_mulEquiv_two_pow_mul_two_mul_odd (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk : 1 ≤ k) {m : ℕ} (hm : Odd m)
    (e : G ≃* Multiplicative (ZMod (2 ^ k) × ZMod 2) × Multiplicative (ZMod m)) :
    f G = 3 - 1 / (2 ^ k : ℚ) := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  rw [f_congr e, f_two_pow_mul_two_mul_odd k hk m hm]

/-- **Theorem 5.2 (classification of finite abelian groups with `f(G) < 3`).**
    For a finite abelian group `G`, `f(G) < 3` if and only if `G` is cyclic or
    `G ≅ (ℤ_{2^k} × ℤ₂) × ℤ_m` for some `k ≥ 1` and some odd `m`. -/
theorem f_abelian_lt_three_iff (G : Type*) [CommGroup G] [Fintype G] :
    f G < 3 ↔ IsCyclic G ∨ ∃ k ≥ 1, ∃ m : ℕ, Odd m ∧
      Nonempty (G ≃* Multiplicative (ZMod (2 ^ k) × ZMod 2) × Multiplicative (ZMod m)) := by
  constructor
  · intro hlt
    rcases f_abelian_lt_three G hlt with ⟨hcyc, _⟩ | ⟨k, hk, m, hm, he, _⟩
    · exact Or.inl hcyc
    · exact Or.inr ⟨k, hk, m, hm, he⟩
  · rintro (hcyc | ⟨k, hk, m, hm, ⟨e⟩⟩)
    · haveI := hcyc
      rw [f_eq_one_of_isCyclic G]
      norm_num
    · rw [f_of_mulEquiv_two_pow_mul_two_mul_odd G hk hm e]
      have : (0 : ℚ) < 1 / 2 ^ k := by positivity
      linarith

/-- **Theorem 5.2 with values.** For a finite abelian group `G`, `f(G) < 3` if and only if
    either (a) `G` is cyclic and `f(G) = 1`, or (b) `G ≅ (ℤ_{2^k} × ℤ₂) × ℤ_m` with `k ≥ 1`,
    `m` odd, and `f(G) = 3 - 1/2^k`. -/
theorem f_abelian_lt_three_iff_values (G : Type*) [CommGroup G] [Fintype G] :
    f G < 3 ↔ (IsCyclic G ∧ f G = 1) ∨
      ∃ k ≥ 1, ∃ m : ℕ, Odd m ∧
        Nonempty (G ≃* Multiplicative (ZMod (2 ^ k) × ZMod 2) × Multiplicative (ZMod m)) ∧
        f G = 3 - 1 / (2 ^ k : ℚ) := by
  refine ⟨f_abelian_lt_three G, fun h => (f_abelian_lt_three_iff G).mpr ?_⟩
  rcases h with ⟨hcyc, _⟩ | ⟨k, hk, m, hm, he, _⟩
  · exact Or.inl hcyc
  · exact Or.inr ⟨k, hk, m, hm, he⟩

/-! ### Theorem 5.1: the equality case for abelian `p`-groups -/

/-- **Theorem 5.1, equality case.** A finite noncyclic abelian `p`-group `P` satisfies
    `f(P) = 5/2` if and only if `p = 2` and `P ≅ ℤ₂ × ℤ₂`. -/
theorem f_abelian_pgroup_eq_five_halves_iff {P : Type*} [AddCommGroup P] [Fintype P] {p n : ℕ}
    [hp : Fact p.Prime] (hcard : Fintype.card P = p ^ n) (hnc : ¬ IsAddCyclic P) :
    f (Multiplicative P) = 5 / 2 ↔ p = 2 ∧ Nonempty (P ≃+ ZMod 2 × ZMod 2) := by
  constructor
  · intro heq
    have hp2 : p = 2 := by
      by_contra hne
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      have hgt := f_abelian_odd_pgroup_gt_three hp3 hcard hnc
      rw [heq] at hgt
      norm_num at hgt
    subst hp2
    have hlt : f (Multiplicative P) < 3 := by rw [heq]; norm_num
    rcases f_abelian_2group_lt_three hcard hlt with hcyc | ⟨k, hk, ⟨e⟩⟩
    · exact absurd hcyc hnc
    · have hfk : f (Multiplicative P) = 3 - 1 / (2 ^ k : ℚ) := by
        rw [f_congr (AddEquiv.toMultiplicative e), f_two_pow_mul_two k hk]
      rw [hfk] at heq
      have hk1 := eq_one_of_three_sub_one_div_two_pow hk heq
      subst hk1
      exact ⟨rfl, ⟨e.trans (zmodTwoPowOneEquiv.prodCongr (AddEquiv.refl (ZMod 2)))⟩⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    rw [f_congr (AddEquiv.toMultiplicative e), f_klein_four]

/-! ### `[FT23, Theorem 1.4]` for all finite noncyclic abelian groups -/

/-- **`[FT23, Theorem 1.4]`, inequality.** Every finite noncyclic abelian group `G` satisfies
    `f(G) ≥ 5/2`. -/
theorem f_abelian_noncyclic_ge (G : Type*) [CommGroup G] [Fintype G] (hnc : ¬ IsCyclic G) :
    5 / 2 ≤ f G := by
  by_contra hlt
  push_neg at hlt
  rcases f_abelian_lt_three G (by linarith) with ⟨hcyc, _⟩ | ⟨k, hk, m, hm, _, hfk⟩
  · exact hnc hcyc
  · rw [hfk] at hlt
    have := one_div_two_pow_le_half hk
    linarith

/-- **`[FT23, Theorem 1.4]`, equality case.** A finite noncyclic abelian group `G` satisfies
    `f(G) = 5/2` if and only if `G ≅ (ℤ₂ × ℤ₂) × ℤ_m` for some odd `m`. -/
theorem f_abelian_noncyclic_eq_five_halves_iff (G : Type*) [CommGroup G] [Fintype G]
    (hnc : ¬ IsCyclic G) :
    f G = 5 / 2 ↔ ∃ m : ℕ, Odd m ∧
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod m)) := by
  constructor
  · intro heq
    rcases f_abelian_lt_three G (by rw [heq]; norm_num) with
      ⟨hcyc, _⟩ | ⟨k, hk, m, hm, ⟨e⟩, hfk⟩
    · exact absurd hcyc hnc
    · rw [heq] at hfk
      have hk1 := eq_one_of_three_sub_one_div_two_pow hk hfk.symm
      subst hk1
      exact ⟨m, hm, ⟨e.trans (kleinTypeEquiv m)⟩⟩
  · rintro ⟨m, hm, ⟨e⟩⟩
    rw [f_of_mulEquiv_two_pow_mul_two_mul_odd G le_rfl hm (e.trans (kleinTypeEquiv m).symm)]
    norm_num

/-- **`[FT23, Theorem 1.4]`.** Every finite noncyclic abelian group `G` satisfies
    `f(G) ≥ 5/2`, with equality if and only if `G ≅ (ℤ₂ × ℤ₂) × ℤ_m` for some odd `m`. -/
theorem ft23_theorem_one_four (G : Type*) [CommGroup G] [Fintype G] (hnc : ¬ IsCyclic G) :
    5 / 2 ≤ f G ∧ (f G = 5 / 2 ↔ ∃ m : ℕ, Odd m ∧
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod m))) :=
  ⟨f_abelian_noncyclic_ge G hnc, f_abelian_noncyclic_eq_five_halves_iff G hnc⟩

/-! ### Corollary 5.4: `Im(f|_ab) ∩ [1, 3)` and the least accumulation point -/

/-- **Corollary 5.4, set equality.**
    `Im(f|_ab) ∩ [1, 3) = {1} ∪ {3 - 1/2^k : k ≥ 1}`. -/
theorem ImFAbelian_inter_Ico_one_three :
    ImFAbelian ∩ Set.Ico 1 3 = {1} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨G, instG, instF, rfl⟩, _, hlt⟩
    have hlt' : f G < 3 := by exact_mod_cast hlt
    rcases f_abelian_lt_three G hlt' with ⟨_, hf1⟩ | ⟨k, hk, _, _, _, hfk⟩
    · left
      rw [hf1, Rat.cast_one]
    · right
      refine ⟨k, hk, ?_⟩
      rw [hfk]
      push_cast
      ring
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨⟨Unit, inferInstance, inferInstance, ?_⟩, le_rfl, by norm_num⟩
      rw [f_eq_one_of_isCyclic Unit, Rat.cast_one]
    · have hle' : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hpos' : (0 : ℝ) < 1 / 2 ^ k := by positivity
      refine ⟨⟨Multiplicative (ZMod (2 ^ k) × ZMod 2), inferInstance, inferInstance, ?_⟩,
        by linarith, by linarith⟩
      rw [f_two_pow_mul_two k hk]
      push_cast
      ring

/-- **Corollary 5.4, minimality.** `3` is the least accumulation point of `Im(f|_ab)`:
    `3 ∈ Im(f|_ab)'` and `Im(f|_ab)' ∩ (-∞, 3) = ∅`. -/
theorem isLeast_derivedSet_ImFAbelian : IsLeast (derivedSet ImFAbelian) 3 := by
  refine ⟨accPt_three_in_ImFAbelian, fun x hx => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact no_accPt_ImFAbelian_lt_three x hlt hx

/-! ### Theorem 4.2, "Moreover": transfer along coprime direct products -/

/-- **Theorem 4.2, final assertion.** Let `p` be a prime and `(P_k)` a sequence of finite
    `p`-groups with `f(P_k) → α` and `f(P_k) ≠ α` for every `k`. Then for every finite group
    `H` with `p ∤ |H|`, `α · f(H)` is an accumulation point of `Im(f)`. -/
theorem accPt_mul_of_tendsto_pgroup {p : ℕ} (hp : p.Prime) (P : ℕ → Type)
    [∀ k, Group (P k)] [∀ k, Fintype (P k)] (hP : ∀ k, ∃ n : ℕ, Fintype.card (P k) = p ^ n)
    {α : ℝ} (hlim : Filter.Tendsto (fun k => (f (P k) : ℝ)) Filter.atTop (nhds α))
    (hne : ∀ k, (f (P k) : ℝ) ≠ α) (H : Type) [Group H] [Fintype H]
    (hH : ¬ p ∣ Fintype.card H) :
    α * (f H : ℝ) ∈ derivedSet ImF := by
  have hcop : Nat.Coprime p (Fintype.card H) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hH
  have hfH : (0 : ℝ) < (f H : ℝ) := f_pos H
  have hval : ∀ k, (f (P k × H) : ℝ) = (f (P k) : ℝ) * (f H : ℝ) := by
    intro k
    obtain ⟨n, hn⟩ := hP k
    rw [f_mul_coprime _ _ (by rw [hn]; exact hcop.pow_left n), Rat.cast_mul]
  have hfun : (fun k => (f (P k × H) : ℝ)) = fun k => (f (P k) : ℝ) * (f H : ℝ) := funext hval
  have hlim' : Filter.Tendsto (fun k => (f (P k × H) : ℝ)) Filter.atTop
      (nhds (α * (f H : ℝ))) := by
    rw [hfun]
    exact hlim.mul_const _
  show AccPt _ _
  rw [accPt_iff_frequently]
  refine hlim'.frequently (Filter.Frequently.of_forall fun k => ⟨?_, ?_⟩)
  · rw [hval k]
    intro h
    exact hne k (mul_right_cancel₀ hfH.ne' h)
  · exact ⟨P k × H, inferInstance, inferInstance, rfl⟩

/-- `accPt_mul_in_ImF` recovered from `accPt_mul_of_tendsto_pgroup` with
    `P_k = ℤ_{p^{k+1}} × ℤ_p`, whose `f`-values `p² - p + 1 - (p - 1)/p^{k+1}` increase
    strictly to `p² - p + 1`. -/
theorem accPt_mul_in_ImF_of_tendsto (p : ℕ) [hp : Fact p.Prime] (H : Type) [Group H]
    [Fintype H] (hcop : Nat.Coprime p (Fintype.card H)) :
    ((p ^ 2 - p + 1 : ℕ) : ℝ) * (f H : ℝ) ∈ derivedSet ImF := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  have hval : ∀ k : ℕ, (f (Multiplicative (ZMod (p ^ (k + 1)) × ZMod p)) : ℝ) =
      ((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (k + 1) := by
    intro k
    rw [f_zmod_pow_mul_zmod p (k + 1) (by omega)]
    push_cast
    rw [inv_pow, div_eq_mul_inv]
  refine accPt_mul_of_tendsto_pgroup hp.out
    (fun k => Multiplicative (ZMod (p ^ (k + 1)) × ZMod p)) (fun k => ⟨k + 2, ?_⟩) ?_
    (fun k => ?_) H ((Nat.Prime.coprime_iff_not_dvd hp.out).mp hcop)
  · rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card, ZMod.card,
      ← pow_succ]
  · have h0 : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))).comp
        (Filter.tendsto_add_atTop_nat 1)
    have h1 := (h0.const_mul ((p - 1 : ℕ) : ℝ)).const_sub ((p ^ 2 - p + 1 : ℕ) : ℝ)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr (fun k => ?_)
    rw [hval k]
  · rw [hval k]
    have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (k + 1) :=
      mul_pos hp1 (pow_pos (inv_pos.mpr (by exact_mod_cast hp.out.pos)) _)
    linarith

end GaussGroupF
