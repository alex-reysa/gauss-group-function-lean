import GaussGroupF.Core
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Table 1 Corrections for `arXiv:2611.34371`

This module formally verifies the exact values of `S(G)` and `f(G)` for the groups in
Table 1 of Marius Tărnăuceanu's preprint `arXiv:2611.34371` (complementing `f_dihedral_four`
for `D₈` in `GaussGroupF.Core`):

* `f_dihedral_three` : `f(S₃) = f(D₆) = 2` (confirming Table 1's `12, 2`).
* `f_dihedral_six` : `f(D₁₂) = 9 / 2` (correcting Table 1's `36, 3` to `54, 9/2`).
* `f_alternating_four` : `f(A₄) = 7 / 2` (correcting Table 1's `40, 10/3` to `42, 7/2`).
* `f_quaternion_two` : `f(Q₈) = 4` (confirming Table 1's `32, 4`).
* `f_quaternion_two_mul_zmod_two` : `f(Q₈ × ℤ₂) = 167 / 8`
  (correcting Table 1's `136, 17/2` to `334, 167/8`).
-/

namespace GaussGroupF

open scoped BigOperators

local instance finiteSubgroupT1 (G : Type*) [Group G] [Fintype G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable local instance fintypeSubgroupT1 (G : Type*) [Group G] [Fintype G] :
    Fintype (Subgroup G) := Fintype.ofFinite _

/-! ### Reusable helpers for small finite groups -/

/-- `|Aut(Multiplicative (ZMod 2 × ZMod 2))| = 6`. -/
lemma natCard_mulAut_V4 : Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 2))) = 6 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : AddAut (ZMod 2 × ZMod 2) ≃ MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
    { toFun := fun φ =>
        { toFun := fun x => Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
          invFun := fun x => Multiplicative.ofAdd (φ.symm (Multiplicative.toAdd x))
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_mul' := fun x y => by
            change Multiplicative.ofAdd (φ (_ + _)) = _
            rw [map_add]; rfl }
      invFun := fun ψ =>
        { toFun := fun x => Multiplicative.toAdd (ψ (Multiplicative.ofAdd x))
          invFun := fun x => Multiplicative.toAdd (ψ.symm (Multiplicative.ofAdd x))
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_add' := fun x y => by
            change Multiplicative.toAdd (ψ (_ * _)) = _
            rw [map_mul]; rfl }
      left_inv := fun φ => by ext ⟨a, b⟩ <;> rfl
      right_inv := fun ψ => by ext ⟨a, b⟩ <;> rfl }
  rw [← Nat.card_congr e, natCard_addAut_zmod_prod_zmod 2]
  norm_num

/-- `|Aut(Multiplicative (ZMod 4 × ZMod 2))| = 8`. -/
lemma natCard_mulAut_Z4Z2 : Nat.card (MulAut (Multiplicative (ZMod 4 × ZMod 2))) = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : AddAut (ZMod 4 × ZMod 2) ≃ MulAut (Multiplicative (ZMod 4 × ZMod 2)) :=
    { toFun := fun φ =>
        { toFun := fun x => Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
          invFun := fun x => Multiplicative.ofAdd (φ.symm (Multiplicative.toAdd x))
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_mul' := fun x y => by
            change Multiplicative.ofAdd (φ (_ + _)) = _
            rw [map_add]; rfl }
      invFun := fun ψ =>
        { toFun := fun x => Multiplicative.toAdd (ψ (Multiplicative.ofAdd x))
          invFun := fun x => Multiplicative.toAdd (ψ.symm (Multiplicative.ofAdd x))
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_add' := fun x y => by
            change Multiplicative.toAdd (ψ (_ * _)) = _
            rw [map_mul]; rfl }
      left_inv := fun φ => by ext ⟨a, b⟩ <;> rfl
      right_inv := fun ψ => by ext ⟨a, b⟩ <;> rfl }
  have h4 : (2 ^ 2 : ℕ) = 4 := rfl
  rw [← Nat.card_congr e, ← h4, natCard_addAut_zmod_pow_prod_zmod 2 2 (by decide)]
  norm_num

/-- Any group isomorphic to `Multiplicative (ZMod 2 × ZMod 2)` is noncyclic. -/
lemma not_isCyclic_of_equiv_V4 {G : Type*} [Group G]
    (e : G ≃* Multiplicative (ZMod 2 × ZMod 2)) : ¬ IsCyclic G := by
  intro ⟨g, hg⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply not_isAddCyclic_zmod_pow_prod 2 1 le_rfl
  refine ⟨Multiplicative.toAdd (e g), fun x => ?_⟩
  obtain ⟨m, hm⟩ := hg (e.symm (Multiplicative.ofAdd x))
  refine ⟨m, ?_⟩
  have := congrArg (fun z => Multiplicative.toAdd (e z)) hm
  simpa using this

/-- Any group isomorphic to `Multiplicative (ZMod 4 × ZMod 2)` is noncyclic. -/
lemma not_isCyclic_of_equiv_Z4Z2 {G : Type*} [Group G]
    (e : G ≃* Multiplicative (ZMod 4 × ZMod 2)) : ¬ IsCyclic G := by
  intro ⟨g, hg⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply not_isAddCyclic_zmod_pow_prod 2 2 (by decide)
  refine ⟨Multiplicative.toAdd (e g), fun x => ?_⟩
  obtain ⟨m, hm⟩ := hg (e.symm (Multiplicative.ofAdd x))
  refine ⟨m, ?_⟩
  have := congrArg (fun z => Multiplicative.toAdd (e z)) hm
  simpa using this

/-- Helper: every element of `Multiplicative (ZMod 2)` is `1` or `Multiplicative.ofAdd 1`. -/
lemma mult_zmod2_cases (t : Multiplicative (ZMod 2)) : t = 1 ∨ t = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd t = 0 ∨ Multiplicative.toAdd t = 1 := by
    generalize Multiplicative.toAdd t = a
    fin_cases a <;> [left; right] <;> rfl
  rcases h with h0 | h1
  · left; exact Multiplicative.toAdd.injective h0
  · right; exact Multiplicative.toAdd.injective h1

/-- A nonabelian group is never cyclic. -/
lemma not_isCyclic_of_not_comm {G : Type*} [Group G] (x y : G) (h : x * y ≠ y * x) :
    ¬ IsCyclic G := by
  intro ⟨g, hg⟩
  obtain ⟨m, rfl⟩ := hg x
  obtain ⟨n, rfl⟩ := hg y
  exact h (by rw [← zpow_add, add_comm, zpow_add])

/-! ### Section 1: `D₆ ≅ S₃` (`DihedralGroup 3`) -/

/-- `|Aut(D₆)| = 6`. -/
lemma natCard_mulAut_dihedral_three : Nat.card (MulAut (DihedralGroup 3)) = 6 := by
  have hr_ord : ∀ g : DihedralGroup 3, orderOf g = 3 ↔ ∃ u : (ZMod 3)ˣ, g = DihedralGroup.r u.1 := by
    intro g
    cases g with
    | r i =>
      fin_cases i <;> dsimp only
      · constructor
        · intro h
          have h1 : orderOf (DihedralGroup.r (0 : ZMod 3)) = 1 := by
            change orderOf (1 : DihedralGroup 3) = 1; exact orderOf_one
          change orderOf (DihedralGroup.r (0 : ZMod 3)) = 3 at h
          omega
        · rintro ⟨u, hu⟩
          have h0 : (0 : ZMod 3) = u.1 := DihedralGroup.r.inj hu
          have := congrArg (· * u⁻¹.1) h0
          simp only [zero_mul, Units.mul_inv] at this
          exact absurd this (by decide)
      · constructor
        · intro _; exact ⟨1, rfl⟩
        · intro _
          rw [orderOf_eq_iff (by decide)]
          refine ⟨by decide, fun m hm1 hm2 => ?_⟩
          interval_cases m <;> decide
      · constructor
        · intro _; exact ⟨-1, rfl⟩
        · intro _
          rw [orderOf_eq_iff (by decide)]
          refine ⟨by decide, fun m hm1 hm2 => ?_⟩
          interval_cases m <;> decide
    | sr i =>
      constructor
      · intro h
        have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by simp [sq]
        have hdvd := orderOf_dvd_of_pow_eq_one h2
        rw [h] at hdvd; norm_num at hdvd
      · rintro ⟨_, hu⟩; exact absurd hu (by simp)
  have hsr_char : ∀ φ : MulAut (DihedralGroup 3), ∃ v : ZMod 3, φ (DihedralGroup.sr 0) = DihedralGroup.sr v := by
    intro φ
    have hord2 : orderOf (φ (DihedralGroup.sr 0)) = 2 := by
      rw [φ.orderOf_eq, orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm1 hm2 => ?_⟩
      interval_cases m; decide
    cases h : φ (DihedralGroup.sr 0) with
    | sr v => exact ⟨v, rfl⟩
    | r i =>
      rw [h] at hord2
      have h3 : (DihedralGroup.r i) ^ 3 = 1 := by fin_cases i <;> decide
      have hdvd := orderOf_dvd_of_pow_eq_one h3
      rw [hord2] at hdvd; norm_num at hdvd
  let T := (ZMod 3)ˣ × ZMod 3
  let mkAut : T → MulAut (DihedralGroup 3) := fun ⟨u, v⟩ =>
    { toFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (u.1 * i)
        | DihedralGroup.sr i => DihedralGroup.sr (v + u.1 * i)
      invFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (u⁻¹.1 * i)
        | DihedralGroup.sr i => DihedralGroup.sr (u⁻¹.1 * (i - v))
      left_inv := fun g => by
        cases g with
        | r i => dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
        | sr i => dsimp only; rw [add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun g => by
        cases g with
        | r i => dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
        | sr i => dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
      map_mul' := fun g₁ g₂ => by
        cases g₁ <;> cases g₂ <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring }
  let e : MulAut (DihedralGroup 3) ≃ T :=
    { toFun := fun φ =>
        have h3 : orderOf (φ (DihedralGroup.r 1)) = 3 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        (Classical.choose ((hr_ord _).mp h3), Classical.choose (hsr_char φ))
      invFun := mkAut
      left_inv := fun φ => by
        have h3 : orderOf (φ (DihedralGroup.r 1)) = 3 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        set u := Classical.choose ((hr_ord _).mp h3)
        set v := Classical.choose (hsr_char φ)
        have hu : φ (DihedralGroup.r 1) = DihedralGroup.r u.1 := Classical.choose_spec ((hr_ord _).mp h3)
        have hv : φ (DihedralGroup.sr 0) = DihedralGroup.sr v := Classical.choose_spec (hsr_char φ)
        have hri : ∀ i : ZMod 3, φ (DihedralGroup.r i) = DihedralGroup.r (u.1 * i) := by
          intro i
          have hi : DihedralGroup.r i = (DihedralGroup.r 1) ^ i.val := by
            simp [DihedralGroup.r_pow, ZMod.natCast_zmod_val]
          rw [hi, map_pow, hu, DihedralGroup.r_pow, ZMod.natCast_zmod_val, mul_comm]
        ext g
        cases g with
        | r i => exact (hri i).symm
        | sr i =>
          change DihedralGroup.sr (v + u.1 * i) = φ (DihedralGroup.sr i)
          have hsi : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
            simp [DihedralGroup.sr_mul_r]
          rw [hsi, map_mul, hv, hri, DihedralGroup.sr_mul_r]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · have hu := Classical.choose_spec ((hr_ord (mkAut (u, v) (DihedralGroup.r 1))).mp
            (by rw [(mkAut (u, v)).orderOf_eq]; exact (hr_ord _).mpr ⟨1, rfl⟩))
          change DihedralGroup.r (u.1 * 1) = _ at hu
          rw [mul_one] at hu
          exact Units.ext (DihedralGroup.r.inj hu).symm
        · have hv := Classical.choose_spec (hsr_char (mkAut (u, v)))
          change DihedralGroup.sr (v + u.1 * 0) = _ at hv
          rw [mul_zero, add_zero] at hv
          exact (DihedralGroup.sr.inj hv).symm }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- Verification of Table 1 (`S₃`): `f(D₆) = 2`. -/
theorem f_dihedral_three : f (DihedralGroup 3) = 2 := by
  have hnc_top : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  classical
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hnc : Finset.univ.filter (fun H : Subgroup (DihedralGroup 3) => ¬ IsCyclic H) = {⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hH
      have hdvd : Nat.card H ∣ 6 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [Nat.card_eq_fintype_card (α := DihedralGroup 3), DihedralGroup.card] at h
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        have hq_le : q ≤ 6 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with h1 | h2 | h3 | h6
      · exfalso; apply hH
        haveI : Subsingleton H :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · exfalso; apply hH; haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card h2
      · exfalso; apply hH; haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact isCyclic_of_prime_card h3
      · exact Subgroup.eq_top_of_card_eq H (by rw [h6, Nat.card_eq_fintype_card, DihedralGroup.card])
    · rintro rfl
      exact not_isCyclic_of_not_comm ⟨DihedralGroup.r 1, trivial⟩ ⟨DihedralGroup.sr 0, trivial⟩
        (fun h => hnc_top (congrArg Subtype.val h))
  rw [hnc, Finset.sum_singleton, natCard_mulAut_congr Subgroup.topEquiv,
    natCard_mulAut_dihedral_three, DihedralGroup.card]
  norm_num

/-! ### Section 2: `D₁₂` (`DihedralGroup 6`) — Correction `36, 3` → `54, 9/2` -/

/-- `|Aut(D₁₂)| = 12`. -/
lemma natCard_mulAut_dihedral_six : Nat.card (MulAut (DihedralGroup 6)) = 12 := by
  have hr_ord : ∀ g : DihedralGroup 6, orderOf g = 6 ↔ ∃ u : (ZMod 6)ˣ, g = DihedralGroup.r u.1 := by
    intro g
    cases g with
    | r i =>
      fin_cases i <;> dsimp only
      · constructor
        · intro h
          have h1 : orderOf (DihedralGroup.r (0 : ZMod 6)) = 1 := by
            change orderOf (1 : DihedralGroup 6) = 1; exact orderOf_one
          change orderOf (DihedralGroup.r (0 : ZMod 6)) = 6 at h
          omega
        · rintro ⟨u, hu⟩
          have h0 : (0 : ZMod 6) = u.1 := DihedralGroup.r.inj hu
          have := congrArg (· * u⁻¹.1) h0
          simp only [zero_mul, Units.mul_inv] at this
          exact absurd this (by decide)
      · constructor
        · intro _; exact ⟨1, rfl⟩
        · intro _; rw [orderOf_eq_iff (by decide)]
          refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
      · constructor
        · intro h
          have h3 : (DihedralGroup.r (2 : ZMod 6)) ^ 3 = 1 := by decide
          have hdvd := orderOf_dvd_of_pow_eq_one h3
          change orderOf (DihedralGroup.r (2 : ZMod 6)) = 6 at h
          rw [h] at hdvd; norm_num at hdvd
        · rintro ⟨u, hu⟩
          have h2 : (2 : ZMod 6) = u.1 := DihedralGroup.r.inj hu
          have h0 : (2 : ZMod 6) * 3 = 0 := by decide
          have : u.1 * 3 = 0 := h2 ▸ h0
          have := congrArg (fun z => u⁻¹.1 * z) this
          simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
          revert this; decide
      · constructor
        · intro h
          have h2 : (DihedralGroup.r (3 : ZMod 6)) ^ 2 = 1 := by decide
          have hdvd := orderOf_dvd_of_pow_eq_one h2
          change orderOf (DihedralGroup.r (3 : ZMod 6)) = 6 at h
          rw [h] at hdvd; norm_num at hdvd
        · rintro ⟨u, hu⟩
          have h3 : (3 : ZMod 6) = u.1 := DihedralGroup.r.inj hu
          have h0 : (3 : ZMod 6) * 2 = 0 := by decide
          have : u.1 * 2 = 0 := h3 ▸ h0
          have := congrArg (fun z => u⁻¹.1 * z) this
          simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
          revert this; decide
      · constructor
        · intro h
          have h3 : (DihedralGroup.r (4 : ZMod 6)) ^ 3 = 1 := by decide
          have hdvd := orderOf_dvd_of_pow_eq_one h3
          change orderOf (DihedralGroup.r (4 : ZMod 6)) = 6 at h
          rw [h] at hdvd; norm_num at hdvd
        · rintro ⟨u, hu⟩
          have h4 : (4 : ZMod 6) = u.1 := DihedralGroup.r.inj hu
          have h0 : (4 : ZMod 6) * 3 = 0 := by decide
          have : u.1 * 3 = 0 := h4 ▸ h0
          have := congrArg (fun z => u⁻¹.1 * z) this
          simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
          revert this; decide
      · constructor
        · intro _; exact ⟨-1, rfl⟩
        · intro _; rw [orderOf_eq_iff (by decide)]
          refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
    | sr i =>
      constructor
      · intro h
        have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by simp [sq]
        have hdvd := orderOf_dvd_of_pow_eq_one h2
        rw [h] at hdvd; norm_num at hdvd
      · rintro ⟨_, hu⟩; exact absurd hu (by simp)
  have hsr_char : ∀ φ : MulAut (DihedralGroup 6), ∃ v : ZMod 6, φ (DihedralGroup.sr 0) = DihedralGroup.sr v := by
    intro φ
    have hnc : φ (DihedralGroup.sr 0) * φ (DihedralGroup.r 1) ≠
        φ (DihedralGroup.r 1) * φ (DihedralGroup.sr 0) := by
      intro hcomm
      have h1 : φ (DihedralGroup.sr 0 * DihedralGroup.r 1) =
          φ (DihedralGroup.r 1 * DihedralGroup.sr 0) := by rw [map_mul, map_mul, hcomm]
      have h2 := φ.injective h1
      revert h2; decide
    have h6 : orderOf (φ (DihedralGroup.r 1)) = 6 := by
      rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
    obtain ⟨u, hu⟩ := (hr_ord _).mp h6
    cases h : φ (DihedralGroup.sr 0) with
    | sr v => exact ⟨v, rfl⟩
    | r i =>
      exfalso; apply hnc
      rw [h, hu, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  let T := (ZMod 6)ˣ × ZMod 6
  let mkAut : T → MulAut (DihedralGroup 6) := fun ⟨u, v⟩ =>
    { toFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (u.1 * i)
        | DihedralGroup.sr i => DihedralGroup.sr (v + u.1 * i)
      invFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (u⁻¹.1 * i)
        | DihedralGroup.sr i => DihedralGroup.sr (u⁻¹.1 * (i - v))
      left_inv := fun g => by
        cases g with
        | r i => dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
        | sr i => dsimp only; rw [add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun g => by
        cases g with
        | r i => dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
        | sr i => dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
      map_mul' := fun g₁ g₂ => by
        cases g₁ <;> cases g₂ <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring }
  let e : MulAut (DihedralGroup 6) ≃ T :=
    { toFun := fun φ =>
        have h6 : orderOf (φ (DihedralGroup.r 1)) = 6 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        (Classical.choose ((hr_ord _).mp h6), Classical.choose (hsr_char φ))
      invFun := mkAut
      left_inv := fun φ => by
        have h6 : orderOf (φ (DihedralGroup.r 1)) = 6 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        set u := Classical.choose ((hr_ord _).mp h6)
        set v := Classical.choose (hsr_char φ)
        have hu : φ (DihedralGroup.r 1) = DihedralGroup.r u.1 := Classical.choose_spec ((hr_ord _).mp h6)
        have hv : φ (DihedralGroup.sr 0) = DihedralGroup.sr v := Classical.choose_spec (hsr_char φ)
        have hri : ∀ i : ZMod 6, φ (DihedralGroup.r i) = DihedralGroup.r (u.1 * i) := by
          intro i
          have hi : DihedralGroup.r i = (DihedralGroup.r 1) ^ i.val := by
            simp [DihedralGroup.r_pow, ZMod.natCast_zmod_val]
          rw [hi, map_pow, hu, DihedralGroup.r_pow, ZMod.natCast_zmod_val, mul_comm]
        ext g
        cases g with
        | r i => exact (hri i).symm
        | sr i =>
          change DihedralGroup.sr (v + u.1 * i) = φ (DihedralGroup.sr i)
          have hsi : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
            simp [DihedralGroup.sr_mul_r]
          rw [hsi, map_mul, hv, hri, DihedralGroup.sr_mul_r]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · have hu := Classical.choose_spec ((hr_ord (mkAut (u, v) (DihedralGroup.r 1))).mp
            (by rw [(mkAut (u, v)).orderOf_eq]; exact (hr_ord _).mpr ⟨1, rfl⟩))
          change DihedralGroup.r (u.1 * 1) = _ at hu
          rw [mul_one] at hu
          exact Units.ext (DihedralGroup.r.inj hu).symm
        · have hv := Classical.choose_spec (hsr_char (mkAut (u, v)))
          change DihedralGroup.sr (v + u.1 * 0) = _ at hv
          rw [mul_zero, add_zero] at hv
          exact (DihedralGroup.sr.inj hv).symm }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The three Klein four-subgroups `D12_V 0, D12_V 1, D12_V 2` and two `S₃`-subgroups
    `D12_S 0, D12_S 1` of `D₁₂`. -/
def D12_V (k : ZMod 6) : Subgroup (DihedralGroup 6) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 3, DihedralGroup.sr k, DihedralGroup.sr (k + 3)}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      fin_cases k <;> decide
  one_mem' := by left; rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> fin_cases k <;> decide

def D12_S (k : ZMod 6) : Subgroup (DihedralGroup 6) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.r 4,
              DihedralGroup.sr k, DihedralGroup.sr (k + 2), DihedralGroup.sr (k + 4)}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> decide
  one_mem' := by left; rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> decide

lemma D12_V_shift (a : ZMod 6) : D12_V (a + 3) = D12_V a := by
  ext x
  change x ∈ ({DihedralGroup.r 0, DihedralGroup.r 3, DihedralGroup.sr (a + 3), DihedralGroup.sr (a + 3 + 3)} : Set _) ↔
         x ∈ ({DihedralGroup.r 0, DihedralGroup.r 3, DihedralGroup.sr a, DihedralGroup.sr (a + 3)} : Set _)
  have h6 : a + 3 + 3 = a := by fin_cases a <;> decide
  rw [h6]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma D12_S_shift (a : ZMod 6) : D12_S (a + 2) = D12_S a := by
  ext x
  change x ∈ ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.r 4,
               DihedralGroup.sr (a + 2), DihedralGroup.sr (a + 2 + 2), DihedralGroup.sr (a + 2 + 4)} : Set _) ↔
         x ∈ ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.r 4,
               DihedralGroup.sr a, DihedralGroup.sr (a + 2), DihedralGroup.sr (a + 4)} : Set _)
  have h1 : a + 2 + 2 = a + 4 := by ring
  have h2 : a + 2 + 4 = a := by fin_cases a <;> decide
  rw [h1, h2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma D12_V_equiv (k : ZMod 6) :
    Nonempty ((D12_V k : Type) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let f1 : D12_V k → Multiplicative (ZMod 2 × ZMod 2) := fun ⟨g, _⟩ =>
    if g = DihedralGroup.r 0 then Multiplicative.ofAdd (0, 0)
    else if g = DihedralGroup.r 3 then Multiplicative.ofAdd (1, 0)
    else if g = DihedralGroup.sr k then Multiplicative.ofAdd (0, 1)
    else Multiplicative.ofAdd (1, 1)
  let f2 : Multiplicative (ZMod 2 × ZMod 2) → D12_V k := fun x =>
    match Multiplicative.toAdd x with
    | (0, 0) => ⟨DihedralGroup.r 0, by simp [D12_V]⟩
    | (1, 0) => ⟨DihedralGroup.r 3, by simp [D12_V]⟩
    | (0, 1) => ⟨DihedralGroup.sr k, by simp [D12_V]⟩
    | (1, 1) => ⟨DihedralGroup.sr (k + 3), by simp [D12_V]⟩
  refine ⟨{
    toFun := f1
    invFun := f2
    left_inv := fun ⟨g, hg⟩ => by
      rcases hg with rfl | rfl | rfl | rfl <;> fin_cases k <;> decide
    right_inv := fun x => by
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> fin_cases k <;> decide
    map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        fin_cases k <;> decide }⟩

lemma D12_S_equiv (k : ZMod 6) : Nonempty ((D12_S k : Type) ≃* DihedralGroup 3) := by
  let f1 : D12_S k → DihedralGroup 3 := fun ⟨g, _⟩ =>
    if g = DihedralGroup.r 0 then DihedralGroup.r 0
    else if g = DihedralGroup.r 2 then DihedralGroup.r 1
    else if g = DihedralGroup.r 4 then DihedralGroup.r 2
    else if g = DihedralGroup.sr k then DihedralGroup.sr 0
    else if g = DihedralGroup.sr (k + 2) then DihedralGroup.sr 1
    else DihedralGroup.sr 2
  let f2 : DihedralGroup 3 → D12_S k := fun x =>
    match x with
    | DihedralGroup.r 0 => ⟨DihedralGroup.r 0, by simp [D12_S]⟩
    | DihedralGroup.r 1 => ⟨DihedralGroup.r 2, by simp [D12_S]⟩
    | DihedralGroup.r 2 => ⟨DihedralGroup.r 4, by simp [D12_S]⟩
    | DihedralGroup.sr 0 => ⟨DihedralGroup.sr k, by simp [D12_S]⟩
    | DihedralGroup.sr 1 => ⟨DihedralGroup.sr (k + 2), by simp [D12_S]⟩
    | DihedralGroup.sr 2 => ⟨DihedralGroup.sr (k + 4), by simp [D12_S]⟩
  refine ⟨{
    toFun := f1
    invFun := f2
    left_inv := fun ⟨g, hg⟩ => by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> decide
    right_inv := fun x => by
      cases x with
      | r i => fin_cases i <;> fin_cases k <;> decide
      | sr i => fin_cases i <;> fin_cases k <;> decide
    map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> decide }⟩

/-- Every noncyclic subgroup of `D₁₂` of order 6 equals `D12_S 0` or `D12_S 1`. -/
private lemma D12_order6_eq_S (H : Subgroup (DihedralGroup 6)) (hH : ¬ IsCyclic H)
    (h6c : Nat.card H = 6) : H = D12_S 0 ∨ H = D12_S 1 := by
  have hord_r1 : orderOf (DihedralGroup.r (1 : ZMod 6)) = 6 := by
    rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
  have hr5_inv : (DihedralGroup.r (5 : ZMod 6))⁻¹ = DihedralGroup.r 1 := by decide
  have hr4_inv : (DihedralGroup.r (4 : ZMod 6))⁻¹ = DihedralGroup.r 2 := by decide
  have hr23 : DihedralGroup.r (2 : ZMod 6) * DihedralGroup.r 3 = DihedralGroup.r 5 := by decide
  have hr3_sq : (DihedralGroup.r (3 : ZMod 6)) ^ 2 = 1 := by decide
  classical
  have hno_r1 : DihedralGroup.r 1 ∉ H := by
    intro hmem; apply hH
    have hsub : Subgroup.zpowers (⟨DihedralGroup.r 1, hmem⟩ : H) = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord_r1, h6c]
    exact ⟨⟨DihedralGroup.r 1, hmem⟩, fun x => Subgroup.mem_zpowers_iff.mp (hsub.symm ▸ trivial)⟩
  have hno_r5 : DihedralGroup.r 5 ∉ H := by
    intro hmem; apply hno_r1; rw [← hr5_inv]; exact H.inv_mem hmem
  have hex3 : ∃ g : H, orderOf g = 3 :=
    exists_prime_orderOf_dvd_card 3 (by rw [Nat.card_eq_fintype_card] at h6c; omega)
  obtain ⟨⟨g3, hg3⟩, hord3⟩ := hex3
  rw [Subgroup.orderOf_mk] at hord3
  have hr2 : DihedralGroup.r 2 ∈ H := by
    cases g3 with
    | r i =>
      fin_cases i <;> dsimp only at hord3 hg3
      · have h1 : orderOf (DihedralGroup.r (0 : ZMod 6)) = 1 := by
          change orderOf (1 : DihedralGroup 6) = 1; exact orderOf_one
        change orderOf (DihedralGroup.r (0 : ZMod 6)) = 3 at hord3
        omega
      · exact absurd hg3 hno_r1
      · exact hg3
      · change orderOf (DihedralGroup.r (3 : ZMod 6)) = 3 at hord3
        have hdvd := orderOf_dvd_of_pow_eq_one hr3_sq; rw [hord3] at hdvd; norm_num at hdvd
      · rw [← hr4_inv]; exact H.inv_mem hg3
      · exact absurd hg3 hno_r5
    | sr i =>
      have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by simp [sq]
      have hdvd := orderOf_dvd_of_pow_eq_one h2; rw [hord3] at hdvd; norm_num at hdvd
  have hno_r3 : DihedralGroup.r 3 ∉ H := by
    intro hmem; apply hno_r5; rw [← hr23]; exact H.mul_mem hr2 hmem
  have hex_sr : ∃ j : ZMod 6, DihedralGroup.sr j ∈ H := by
    by_cases hex : ∃ j : ZMod 6, DihedralGroup.sr j ∈ H
    · exact hex
    · exfalso; push_neg at hex
      have hle : (Finset.univ.filter (fun g : DihedralGroup 6 => g ∈ H)) ⊆
          {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.r 4} := by
        intro g hg; rw [Finset.mem_filter] at hg
        cases g with
        | r i =>
          fin_cases i <;> dsimp only at hg
          · simp
          · exact absurd hg.2 hno_r1
          · simp
          · exact absurd hg.2 hno_r3
          · simp
          · exact absurd hg.2 hno_r5
        | sr j => exact absurd hg.2 (hex j)
      have hcard_le := Finset.card_le_card hle
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h6c] at hcard_le
      have hle3 : ({DihedralGroup.r (0 : ZMod 6), DihedralGroup.r 2, DihedralGroup.r 4} :
          Finset (DihedralGroup 6)).card ≤ 3 := Finset.card_le_three
      omega
  obtain ⟨j, hj⟩ := hex_sr
  have hle_Sj : H ≤ D12_S j := by
    intro g hg
    cases g with
    | r i =>
      fin_cases i <;> dsimp only at hg
      · exact Or.inl rfl
      · exact absurd hg hno_r1
      · exact Or.inr (Or.inl rfl)
      · exact absurd hg hno_r3
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hg hno_r5
    | sr l =>
      have hmul : DihedralGroup.r (l - j) ∈ H := by
        have : DihedralGroup.sr j * DihedralGroup.sr l = DihedralGroup.r (l - j) := by
          simp [DihedralGroup.sr_mul_sr]
        rw [← this]; exact H.mul_mem hj hg
      have hcases_lj : l - j = 0 ∨ l - j = 2 ∨ l - j = 4 := by
        generalize h' : l - j = d
        rw [h'] at hmul
        fin_cases d <;> dsimp only at hmul
        · left; rfl
        · exact absurd hmul hno_r1
        · right; left; rfl
        · exact absurd hmul hno_r3
        · right; right; rfl
        · exact absurd hmul hno_r5
      rcases hcases_lj with h0 | h2' | h4'
      · have : l = j := sub_eq_zero.mp h0; subst this
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have : l = j + 2 := (sub_eq_iff_eq_add.mp h2').trans (add_comm 2 j)
        subst this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have : l = j + 4 := (sub_eq_iff_eq_add.mp h4').trans (add_comm 4 j)
        subst this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hcard_S : Nat.card (D12_S j) = 6 := by
    obtain ⟨e⟩ := D12_S_equiv j
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
  have hEq : H = D12_S j := Subgroup.eq_of_le_of_card_ge hle_Sj (by rw [hcard_S, h6c])
  fin_cases j
  · left; exact hEq
  · right; exact hEq
  · left; rw [hEq]; exact D12_S_shift 0
  · right; rw [hEq]; exact D12_S_shift 1
  · left; rw [hEq]; change D12_S (4 : ZMod 6) = D12_S 0
    rw [show (4 : ZMod 6) = (0 + 2) + 2 from rfl, D12_S_shift, D12_S_shift]
  · right; rw [hEq]; change D12_S (5 : ZMod 6) = D12_S 1
    rw [show (5 : ZMod 6) = (1 + 2) + 2 from rfl, D12_S_shift, D12_S_shift]

/-- Correction to Table 1 of `arXiv:2611.34371`: `f(D₁₂) = 9 / 2` (not `3`). -/
theorem f_dihedral_six : f (DihedralGroup 6) = 9 / 2 := by
  have hord_r1 : orderOf (DihedralGroup.r (1 : ZMod 6)) = 6 := by
    rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
  have hord_r2 : orderOf (DihedralGroup.r (2 : ZMod 6)) = 3 := by
    rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
  have hord_r4 : orderOf (DihedralGroup.r (4 : ZMod 6)) = 3 := by
    rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
  have hord_r5 : orderOf (DihedralGroup.r (5 : ZMod 6)) = 6 := by
    rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m <;> decide
  have hnc_S0 : DihedralGroup.r (2 : ZMod 6) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 2 := by decide
  have hnc_S1 : DihedralGroup.r (2 : ZMod 6) * DihedralGroup.sr 1 ≠
      DihedralGroup.sr 1 * DihedralGroup.r 2 := by decide
  have hnc_top : DihedralGroup.r (1 : ZMod 6) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  -- Pairwise distinctness of the 6 noncyclic subgroups (proved before `classical` so `decide` works)
  have hmem_ne : ∀ (A B : Subgroup (DihedralGroup 6)) (g : DihedralGroup 6),
      g ∈ A → g ∉ B → A ≠ B := fun A B g hA hB hEq => hB (hEq ▸ hA)
  have h1 : D12_V 0 ≠ D12_V 1 := hmem_ne _ _ (DihedralGroup.sr 0) (by simp [D12_V]) (by simp [D12_V]; decide)
  have h2 : D12_V 0 ≠ D12_V 2 := hmem_ne _ _ (DihedralGroup.sr 0) (by simp [D12_V]) (by simp [D12_V]; decide)
  have h3 : D12_V 0 ≠ D12_S 0 := hmem_ne _ _ (DihedralGroup.r 3) (by simp [D12_V]) (by simp [D12_S]; decide)
  have h4 : D12_V 0 ≠ D12_S 1 := hmem_ne _ _ (DihedralGroup.r 3) (by simp [D12_V]) (by simp [D12_S]; decide)
  have h5 : D12_V 0 ≠ ⊤ := (hmem_ne _ _ (DihedralGroup.r 1) (Subgroup.mem_top _) (by simp [D12_V]; decide)).symm
  have h6 : D12_V 1 ≠ D12_V 2 := hmem_ne _ _ (DihedralGroup.sr 1) (by simp [D12_V]) (by simp [D12_V]; decide)
  have h7 : D12_V 1 ≠ D12_S 0 := hmem_ne _ _ (DihedralGroup.r 3) (by simp [D12_V]) (by simp [D12_S]; decide)
  have h8 : D12_V 1 ≠ D12_S 1 := hmem_ne _ _ (DihedralGroup.r 3) (by simp [D12_V]) (by simp [D12_S]; decide)
  have h9 : D12_V 1 ≠ ⊤ := (hmem_ne _ _ (DihedralGroup.r 1) (Subgroup.mem_top _) (by simp [D12_V]; decide)).symm
  have h10 : D12_V 2 ≠ D12_S 0 := hmem_ne _ _ (DihedralGroup.r 3) (by simp [D12_V]) (by simp [D12_S]; decide)
  have h11 : D12_V 2 ≠ D12_S 1 := hmem_ne _ _ (DihedralGroup.r 3) (by simp [D12_V]) (by simp [D12_S]; decide)
  have h12 : D12_V 2 ≠ ⊤ := (hmem_ne _ _ (DihedralGroup.r 1) (Subgroup.mem_top _) (by simp [D12_V]; decide)).symm
  have h13 : D12_S 0 ≠ D12_S 1 := hmem_ne _ _ (DihedralGroup.sr 0) (by simp [D12_S]) (by simp [D12_S]; decide)
  have h14 : D12_S 0 ≠ ⊤ := (hmem_ne _ _ (DihedralGroup.r 1) (Subgroup.mem_top _) (by simp [D12_S]; decide)).symm
  have h15 : D12_S 1 ≠ ⊤ := (hmem_ne _ _ (DihedralGroup.r 1) (Subgroup.mem_top _) (by simp [D12_S]; decide)).symm
  classical
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hnc : Finset.univ.filter (fun H : Subgroup (DihedralGroup 6) => ¬ IsCyclic H) =
      {D12_V 0, D12_V 1, D12_V 2, D12_S 0, D12_S 1, ⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hH
      have hdvd : Nat.card H ∣ 12 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [Nat.card_eq_fintype_card (α := DihedralGroup 6), DihedralGroup.card] at h
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨
          Nat.card H = 4 ∨ Nat.card H = 6 ∨ Nat.card H = 12 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        have hq_le : q ≤ 12 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with h1c | h2c | h3c | h4c | h6c | h12c
      · exfalso; apply hH
        haveI : Subsingleton H :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1c])
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · exfalso; apply hH; haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card h2c
      · exfalso; apply hH; haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact isCyclic_of_prime_card h3c
      · -- Order 4
        have hno_rot : ∀ i : ZMod 6, i ≠ 0 → i ≠ 3 → DihedralGroup.r i ∉ H := by
          intro i hi0 hi3 hmem
          have hord_dvd : orderOf (⟨DihedralGroup.r i, hmem⟩ : H) ∣ 4 := by
            rw [Nat.card_eq_fintype_card] at h4c; exact h4c ▸ orderOf_dvd_card
          rw [Subgroup.orderOf_mk] at hord_dvd
          fin_cases i
          · exact hi0 rfl
          · change orderOf (DihedralGroup.r (1 : ZMod 6)) ∣ 4 at hord_dvd
            rw [hord_r1] at hord_dvd; norm_num at hord_dvd
          · change orderOf (DihedralGroup.r (2 : ZMod 6)) ∣ 4 at hord_dvd
            rw [hord_r2] at hord_dvd; norm_num at hord_dvd
          · exact hi3 rfl
          · change orderOf (DihedralGroup.r (4 : ZMod 6)) ∣ 4 at hord_dvd
            rw [hord_r4] at hord_dvd; norm_num at hord_dvd
          · change orderOf (DihedralGroup.r (5 : ZMod 6)) ∣ 4 at hord_dvd
            rw [hord_r5] at hord_dvd; norm_num at hord_dvd
        have hex_sr : ∃ j : ZMod 6, DihedralGroup.sr j ∈ H := by
          by_cases hex : ∃ j : ZMod 6, DihedralGroup.sr j ∈ H
          · exact hex
          · exfalso; push_neg at hex
            have hle : (Finset.univ.filter (fun g : DihedralGroup 6 => g ∈ H)) ⊆
                {DihedralGroup.r 0, DihedralGroup.r 3} := by
              intro g hg; rw [Finset.mem_filter] at hg
              cases g with
              | r i =>
                by_cases h0 : i = 0
                · simp [h0]
                · by_cases h3' : i = 3
                  · simp [h3']
                  · exact absurd hg.2 (hno_rot i h0 h3')
              | sr j => exact absurd hg.2 (hex j)
            have hcard_le := Finset.card_le_card hle
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h4c] at hcard_le
            have hle2 : ({DihedralGroup.r (0 : ZMod 6), DihedralGroup.r 3} :
                Finset (DihedralGroup 6)).card ≤ 2 := Finset.card_le_two
            omega
        obtain ⟨j, hj⟩ := hex_sr
        have hle_Vj : H ≤ D12_V j := by
          intro g hg
          cases g with
          | r i =>
            by_cases h0 : i = 0
            · subst h0; exact Or.inl rfl
            · by_cases h3' : i = 3
              · subst h3'; exact Or.inr (Or.inl rfl)
              · exact absurd hg (hno_rot i h0 h3')
          | sr l =>
            have hmul : DihedralGroup.r (l - j) ∈ H := by
              have : DihedralGroup.sr j * DihedralGroup.sr l = DihedralGroup.r (l - j) := by
                simp [DihedralGroup.sr_mul_sr]
              rw [← this]; exact H.mul_mem hj hg
            by_cases h0 : l - j = 0
            · have hlj : l = j := sub_eq_zero.mp h0; subst hlj; exact Or.inr (Or.inr (Or.inl rfl))
            · by_cases h3' : l - j = 3
              · have hlj : l = j + 3 := (sub_eq_iff_eq_add.mp h3').trans (add_comm 3 j)
                subst hlj; exact Or.inr (Or.inr (Or.inr rfl))
              · exact absurd hmul (hno_rot (l - j) h0 h3')
        have hcard_V : Nat.card (D12_V j) = 4 := by
          obtain ⟨e⟩ := D12_V_equiv j
          rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
            Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]
        have hEq : H = D12_V j := Subgroup.eq_of_le_of_card_ge hle_Vj (by rw [hcard_V, h4c])
        fin_cases j
        · left; exact hEq
        · right; left; exact hEq
        · right; right; left; exact hEq
        · left; rw [hEq]; exact D12_V_shift 0
        · right; left; rw [hEq]; exact D12_V_shift 1
        · right; right; left; rw [hEq]; exact D12_V_shift 2
      · rcases D12_order6_eq_S H hH h6c with hS0 | hS1
        · right; right; right; left; exact hS0
        · right; right; right; right; left; exact hS1
      · right; right; right; right; right
        exact Subgroup.eq_top_of_card_eq H (by rw [h12c, Nat.card_eq_fintype_card, DihedralGroup.card])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨e⟩ := D12_V_equiv 0; exact not_isCyclic_of_equiv_V4 e
      · obtain ⟨e⟩ := D12_V_equiv 1; exact not_isCyclic_of_equiv_V4 e
      · obtain ⟨e⟩ := D12_V_equiv 2; exact not_isCyclic_of_equiv_V4 e
      · exact not_isCyclic_of_not_comm ⟨DihedralGroup.r 2, Or.inr (Or.inl rfl)⟩
          ⟨DihedralGroup.sr 0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ (fun h => hnc_S0 (congrArg Subtype.val h))
      · exact not_isCyclic_of_not_comm ⟨DihedralGroup.r 2, Or.inr (Or.inl rfl)⟩
          ⟨DihedralGroup.sr 1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ (fun h => hnc_S1 (congrArg Subtype.val h))
      · exact not_isCyclic_of_not_comm ⟨DihedralGroup.r 1, trivial⟩
          ⟨DihedralGroup.sr 0, trivial⟩ (fun h => hnc_top (congrArg Subtype.val h))
  rw [hnc, Finset.sum_insert (by simp [h1, h2, h3, h4, h5]),
      Finset.sum_insert (by simp [h6, h7, h8, h9]),
      Finset.sum_insert (by simp [h10, h11, h12]),
      Finset.sum_insert (by simp [h13, h14]),
      Finset.sum_insert (by simp [h15]),
      Finset.sum_singleton]
  have hV : ∀ k : ZMod 6, Nat.card (MulAut (D12_V k)) = 6 := fun k => by
    obtain ⟨e⟩ := D12_V_equiv k; rw [natCard_mulAut_congr e, natCard_mulAut_V4]
  have hS : ∀ k : ZMod 6, Nat.card (MulAut (D12_S k)) = 6 := fun k => by
    obtain ⟨e⟩ := D12_S_equiv k; rw [natCard_mulAut_congr e, natCard_mulAut_dihedral_three]
  have htop : Nat.card (MulAut (⊤ : Subgroup (DihedralGroup 6))) = 12 := by
    rw [natCard_mulAut_congr Subgroup.topEquiv, natCard_mulAut_dihedral_six]
  rw [hV 0, hV 1, hV 2, hS 0, hS 1, htop, DihedralGroup.card]
  norm_num

/-! ### Section 3: `A₄` (`alternatingGroup (Fin 4)`) — Correction `40, 10/3` → `42, 7/2` -/

/-- The unique Klein four-subgroup of `A₄`: `{g ∈ A₄ | g^2 = 1}`. -/
def A4_V4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {g : alternatingGroup (Fin 4) | g ^ 2 = 1}
  mul_mem' := by
    intro a b ha hb
    change a ^ 2 = 1 at ha; change b ^ 2 = 1 at hb; change (a * b) ^ 2 = 1
    revert a b ha hb; decide
  one_mem' := by change (1 : alternatingGroup (Fin 4)) ^ 2 = 1; decide
  inv_mem' := by
    intro a ha
    change a ^ 2 = 1 at ha; change (a⁻¹) ^ 2 = 1
    revert a ha; decide

lemma card_alternating_four : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
  decide

lemma A4_V4_equiv : Nonempty ((A4_V4 : Type) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let v1 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v2 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v3 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hv_mem : ∀ g : alternatingGroup (Fin 4),
      g ∈ A4_V4 ↔ g = 1 ∨ g = v1 ∨ g = v2 ∨ g = v3 := by
    intro g; change g ^ 2 = 1 ↔ _; revert g; decide
  let f1 : A4_V4 → Multiplicative (ZMod 2 × ZMod 2) := fun x =>
    if x.1 = 1 then Multiplicative.ofAdd (0, 0)
    else if x.1 = v1 then Multiplicative.ofAdd (1, 0)
    else if x.1 = v2 then Multiplicative.ofAdd (0, 1)
    else Multiplicative.ofAdd (1, 1)
  let f2 : Multiplicative (ZMod 2 × ZMod 2) → A4_V4 := fun x =>
    match Multiplicative.toAdd x with
    | (0, 0) => ⟨1, by change (1 : alternatingGroup (Fin 4)) ^ 2 = 1; decide⟩
    | (1, 0) => ⟨v1, by change v1 ^ 2 = 1; dsimp only [v1]; decide⟩
    | (0, 1) => ⟨v2, by change v2 ^ 2 = 1; dsimp only [v2]; decide⟩
    | (1, 1) => ⟨v3, by change v3 ^ 2 = 1; dsimp only [v3]; decide⟩
  refine ⟨{
    toFun := f1
    invFun := f2
    left_inv := fun ⟨g, hg⟩ => by
      apply Subtype.ext
      rcases (hv_mem g).mp hg with rfl | rfl | rfl | rfl <;>
        (dsimp only [f1, f2, v1, v2, v3]; decide)
    right_inv := fun x => by
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (dsimp only [f1, f2, v1, v2, v3]; decide)
    map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      change (if a * b = 1 then Multiplicative.ofAdd (0, 0)
        else if a * b = v1 then Multiplicative.ofAdd (1, 0)
        else if a * b = v2 then Multiplicative.ofAdd (0, 1)
        else Multiplicative.ofAdd (1, 1)) = f1 ⟨a, ha⟩ * f1 ⟨b, hb⟩
      rcases (hv_mem a).mp ha with rfl | rfl | rfl | rfl <;>
        rcases (hv_mem b).mp hb with rfl | rfl | rfl | rfl <;> (dsimp only [f1, v1, v2, v3]; decide) }⟩

/-- `|Aut(A₄)| = 24`, via tight sandwich `S₄ ↪ Aut(A₄) ↪ {(x,y) ∈ A₄² | x³=1≠x, y³=1≠y, (xy)²=1≠xy}`. -/
lemma natCard_mulAut_alternating_four : Nat.card (MulAut (alternatingGroup (Fin 4))) = 24 := by
  let conjAut : Equiv.Perm (Fin 4) → MulAut (alternatingGroup (Fin 4)) := fun σ =>
    { toFun := fun g => ⟨σ * g.1 * σ⁻¹, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one, mul_inv_cancel]⟩
      invFun := fun g => ⟨σ⁻¹ * g.1 * σ, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one, inv_mul_cancel]⟩
      left_inv := fun g => Subtype.ext (by group)
      right_inv := fun g => Subtype.ext (by group)
      map_mul' := fun g₁ g₂ => Subtype.ext (by
        change σ * (g₁.1 * g₂.1) * σ⁻¹ = (σ * g₁.1 * σ⁻¹) * (σ * g₂.1 * σ⁻¹); group) }
  have hconj_cent : ∀ ρ : Equiv.Perm (Fin 4),
      (∀ g : alternatingGroup (Fin 4), ρ * g.1 * ρ⁻¹ = g.1) → ρ = 1 := by decide
  have hconj_inj : Function.Injective conjAut := by
    intro σ τ h
    have hact : ∀ g : alternatingGroup (Fin 4), σ * g.1 * σ⁻¹ = τ * g.1 * τ⁻¹ :=
      fun g => congrArg Subtype.val (MulEquiv.congr_fun h g)
    have h1 : τ⁻¹ * σ = 1 := hconj_cent (τ⁻¹ * σ) (fun g => by
      have hg := hact g
      calc (τ⁻¹ * σ) * g.1 * (τ⁻¹ * σ)⁻¹
          = τ⁻¹ * (σ * g.1 * σ⁻¹) * τ := by group
        _ = τ⁻¹ * (τ * g.1 * τ⁻¹) * τ := by rw [hg]
        _ = g.1 := by group)
    exact (inv_mul_eq_one.mp h1).symm
  have hle_lo : 24 ≤ Nat.card (MulAut (alternatingGroup (Fin 4))) := by
    have h := Nat.card_le_card_of_injective conjAut hconj_inj
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 4)), Fintype.card_perm, Fintype.card_fin] at h
    simpa [Nat.factorial] using h
  let c1 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c2 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let P := {p : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
      p.1 ^ 3 = 1 ∧ p.1 ≠ 1 ∧ p.2 ^ 3 = 1 ∧ p.2 ≠ 1 ∧ (p.1 * p.2) ^ 2 = 1 ∧ p.1 * p.2 ≠ 1}
  have hc1_3 : c1 ^ 3 = 1 := by decide
  have hc1_ne : c1 ≠ 1 := by decide
  have hc2_3 : c2 ^ 3 = 1 := by decide
  have hc2_ne : c2 ≠ 1 := by decide
  have hc12_2 : (c1 * c2) ^ 2 = 1 := by decide
  have hc12_ne : c1 * c2 ≠ 1 := by decide
  have hwords : ∀ g : alternatingGroup (Fin 4),
      g = 1 ∨ g = c1 ∨ g = c1 * c1 ∨ g = c2 ∨ g = c2 * c2 ∨
      g = c1 * c2 ∨ g = c2 * c1 ∨ g = c1 * c1 * c2 ∨ g = c1 * c2 * c2 ∨
      g = c2 * c1 * c1 ∨ g = c2 * c2 * c1 ∨ g = c1 * c2 * c2 * c1 := by decide
  have hgen : Subgroup.closure ({c1, c2} : Set (alternatingGroup (Fin 4))) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    let H := Subgroup.closure ({c1, c2} : Set (alternatingGroup (Fin 4)))
    have hc1 : c1 ∈ H := Subgroup.subset_closure (by simp)
    have hc2 : c2 ∈ H := Subgroup.subset_closure (by simp)
    intro g
    rcases hwords g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hc1
    · exact H.mul_mem hc1 hc1
    · exact hc2
    · exact H.mul_mem hc2 hc2
    · exact H.mul_mem hc1 hc2
    · exact H.mul_mem hc2 hc1
    · exact H.mul_mem (H.mul_mem hc1 hc1) hc2
    · exact H.mul_mem (H.mul_mem hc1 hc2) hc2
    · exact H.mul_mem (H.mul_mem hc2 hc1) hc1
    · exact H.mul_mem (H.mul_mem hc2 hc2) hc1
    · exact H.mul_mem (H.mul_mem (H.mul_mem hc1 hc2) hc2) hc1
  let eval : MulAut (alternatingGroup (Fin 4)) → P := fun φ =>
    ⟨(φ c1, φ c2),
      ⟨by rw [← map_pow, hc1_3, map_one],
       fun h => hc1_ne (φ.injective (h.trans (map_one φ).symm)),
       by rw [← map_pow, hc2_3, map_one],
       fun h => hc2_ne (φ.injective (h.trans (map_one φ).symm)),
       by rw [← map_mul, ← map_pow, hc12_2, map_one],
       fun h => hc12_ne (φ.injective (by rw [map_mul, map_one]; exact h))⟩⟩
  have heval_inj : Function.Injective eval := by
    intro φ ψ h
    have h1 : φ c1 = ψ c1 := congrArg (fun p : P => p.1.1) h
    have h2 : φ c2 = ψ c2 := congrArg (fun p : P => p.1.2) h
    have heq_hom : φ.toMonoidHom = ψ.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro g hg
      rcases hg with rfl | rfl
      · exact h1
      · exact h2
    apply MulEquiv.ext; intro g
    exact congrArg (fun f : alternatingGroup (Fin 4) →* alternatingGroup (Fin 4) => f g) heq_hom
  have hP_card : Nat.card P = 24 := by rw [Nat.card_eq_fintype_card]; decide
  have hle_hi : Nat.card (MulAut (alternatingGroup (Fin 4))) ≤ 24 :=
    (Nat.card_le_card_of_injective eval heval_inj).trans_eq hP_card
  omega

/-- Correction to Table 1 of `arXiv:2611.34371`: `f(A₄) = 7 / 2` (not `10 / 3`). -/
theorem f_alternating_four : f (alternatingGroup (Fin 4)) = 7 / 2 := by
  have himp_sq : ∀ x : alternatingGroup (Fin 4), x ^ 4 = 1 → x ^ 2 = 1 := by decide
  let v1 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v2 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v3 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hv_cases : ∀ v : alternatingGroup (Fin 4),
      v ^ 2 = 1 → v = 1 ∨ v = v1 ∨ v = v2 ∨ v = v3 := by decide
  have hcover_v1 : ∀ x : alternatingGroup (Fin 4), x ^ 2 ≠ 1 →
      (x * v1 * x⁻¹ = v2 ∧ x * (x * v1 * x⁻¹) * x⁻¹ = v3) ∨
      (x * v1 * x⁻¹ = v3 ∧ x * (x * v1 * x⁻¹) * x⁻¹ = v2) := by decide
  have hcover_v2 : ∀ x : alternatingGroup (Fin 4), x ^ 2 ≠ 1 →
      (x * v2 * x⁻¹ = v1 ∧ x * (x * v2 * x⁻¹) * x⁻¹ = v3) ∨
      (x * v2 * x⁻¹ = v3 ∧ x * (x * v2 * x⁻¹) * x⁻¹ = v1) := by decide
  have hcover_v3 : ∀ x : alternatingGroup (Fin 4), x ^ 2 ≠ 1 →
      (x * v3 * x⁻¹ = v1 ∧ x * (x * v3 * x⁻¹) * x⁻¹ = v2) ∨
      (x * v3 * x⁻¹ = v2 ∧ x * (x * v3 * x⁻¹) * x⁻¹ = v1) := by decide
  have hcover_all : ∀ (v x g : alternatingGroup (Fin 4)),
      v ^ 2 = 1 → v ≠ 1 → x ^ 2 ≠ 1 → g ^ 2 = 1 →
      g = 1 ∨ g = v ∨ g = x * v * x⁻¹ ∨ g = x * (x * v * x⁻¹) * x⁻¹ := by
    intro v x g hv hv1 hx hg
    rcases hv_cases v hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hv1
    · rcases hcover_v1 x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hv_cases g hg with rfl | rfl | rfl | rfl <;> (rw [h2, h1]; simp)
    · rcases hcover_v2 x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hv_cases g hg with rfl | rfl | rfl | rfl <;> (rw [h2, h1]; simp)
    · rcases hcover_v3 x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hv_cases g hg with rfl | rfl | rfl | rfl <;> (rw [h2, h1]; simp)
  let c1 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c2 : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hc12_nc : c1 * c2 ≠ c2 * c1 := by decide
  have hc1_nsq : c1 ^ 2 ≠ 1 := by decide
  classical
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hcard_V4 : Nat.card A4_V4 = 4 := by
    obtain ⟨e⟩ := A4_V4_equiv
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]
  have hnc : Finset.univ.filter (fun H : Subgroup (alternatingGroup (Fin 4)) => ¬ IsCyclic H) =
      {A4_V4, ⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hH
      have hdvd : Nat.card H ∣ 12 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [Nat.card_eq_fintype_card (α := alternatingGroup (Fin 4)), card_alternating_four] at h
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨
          Nat.card H = 4 ∨ Nat.card H = 6 ∨ Nat.card H = 12 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        have hq_le : q ≤ 12 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with h1 | h2 | h3 | h4 | h6 | h12
      · exfalso; apply hH
        haveI : Subsingleton H :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · exfalso; apply hH; haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card h2
      · exfalso; apply hH; haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact isCyclic_of_prime_card h3
      · left
        have hle : H ≤ A4_V4 := by
          intro g hg
          change g ^ 2 = 1
          have hord_dvd : orderOf (⟨g, hg⟩ : H) ∣ 4 := by
            have hd := orderOf_dvd_card (x := (⟨g, hg⟩ : H))
            rw [← Nat.card_eq_fintype_card, h4] at hd; exact hd
          rw [Subgroup.orderOf_mk] at hord_dvd
          exact himp_sq g (orderOf_dvd_iff_pow_eq_one.mp hord_dvd)
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_V4, h4])
      · exfalso
        have hex2 : ∃ v : H, orderOf v = 2 :=
          exists_prime_orderOf_dvd_card 2 (by rw [Nat.card_eq_fintype_card] at h6; omega)
        obtain ⟨⟨v, hvH⟩, hv2⟩ := hex2
        rw [Subgroup.orderOf_mk] at hv2
        have hv_sq : v ^ 2 = 1 := hv2 ▸ pow_orderOf_eq_one v
        have hv_ne1 : v ≠ 1 := fun h => by rw [h, orderOf_one] at hv2; omega
        have hex_x : ∃ x ∈ H, x ^ 2 ≠ 1 := by
          by_cases hex : ∃ x ∈ H, x ^ 2 ≠ 1
          · exact hex
          · push_neg at hex
            have hle : H ≤ A4_V4 := fun x hx => hex x hx
            have hcard_le := Subgroup.card_le_of_le hle
            rw [h6, hcard_V4] at hcard_le; omega
        obtain ⟨x, hxH, hx_nsq⟩ := hex_x
        have hV4_le : A4_V4 ≤ H := by
          intro g hg
          rcases hcover_all v x g hv_sq hv_ne1 hx_nsq hg with rfl | rfl | rfl | rfl
          · exact H.one_mem
          · exact hvH
          · exact H.mul_mem (H.mul_mem hxH hvH) (H.inv_mem hxH)
          · exact H.mul_mem (H.mul_mem hxH (H.mul_mem (H.mul_mem hxH hvH) (H.inv_mem hxH))) (H.inv_mem hxH)
        have hdvd4 : Nat.card A4_V4 ∣ Nat.card H := Subgroup.card_dvd_of_le hV4_le
        rw [hcard_V4, h6] at hdvd4
        norm_num at hdvd4
      · right
        exact Subgroup.eq_top_of_card_eq H (by rw [h12, Nat.card_eq_fintype_card, card_alternating_four])
    · rintro (rfl | rfl)
      · obtain ⟨e⟩ := A4_V4_equiv; exact not_isCyclic_of_equiv_V4 e
      · exact not_isCyclic_of_not_comm ⟨c1, trivial⟩ ⟨c2, trivial⟩
          (fun h => hc12_nc (congrArg Subtype.val h))
  have hne : A4_V4 ≠ ⊤ := fun h => hc1_nsq (by have hmem : c1 ∈ A4_V4 := h.symm ▸ Subgroup.mem_top c1; exact hmem)
  rw [hnc, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  have hV4_aut : Nat.card (MulAut A4_V4) = 6 := by
    obtain ⟨e⟩ := A4_V4_equiv; rw [natCard_mulAut_congr e, natCard_mulAut_V4]
  have htop_aut : Nat.card (MulAut (⊤ : Subgroup (alternatingGroup (Fin 4)))) = 24 := by
    rw [natCard_mulAut_congr Subgroup.topEquiv, natCard_mulAut_alternating_four]
  rw [hV4_aut, htop_aut, card_alternating_four]
  norm_num

/-! ### Section 4: `Q₈` (`QuaternionGroup 2`) — Confirming `32, 4` -/

/-- `|Aut(Q₈)| = 24`, via explicit bijection with non-commuting pairs of elements of order 4. -/
lemma natCard_mulAut_quaternion_two : Nat.card (MulAut (QuaternionGroup 2)) = 24 := by
  let P := {p : QuaternionGroup 2 × QuaternionGroup 2 //
      p.1 ^ 2 = QuaternionGroup.a 2 ∧ p.2 ^ 2 = QuaternionGroup.a 2 ∧ p.1 * p.2 ≠ p.2 * p.1}
  have hP_card : Fintype.card P = 24 := by decide
  have hmk_mul : ∀ (p : P) (g₁ g₂ : QuaternionGroup 2),
      (let f : QuaternionGroup 2 → QuaternionGroup 2 := fun g =>
        match g with
        | QuaternionGroup.a i => p.1.1 ^ i.val
        | QuaternionGroup.xa i => p.1.2 * p.1.1 ^ i.val
       f (g₁ * g₂) = f g₁ * f g₂) := by decide
  have hmk_inj : ∀ (p : P),
      Function.Injective (fun g : QuaternionGroup 2 =>
        match g with
        | QuaternionGroup.a i => p.1.1 ^ i.val
        | QuaternionGroup.xa i => p.1.2 * p.1.1 ^ i.val) := by
    intro p g₁ g₂ h; revert p g₁ g₂ h; decide
  let mkAut : P → MulAut (QuaternionGroup 2) := fun p =>
    let hom : QuaternionGroup 2 →* QuaternionGroup 2 :=
      { toFun := fun g => match g with
          | QuaternionGroup.a i => p.1.1 ^ i.val
          | QuaternionGroup.xa i => p.1.2 * p.1.1 ^ i.val
        map_one' := by change p.1.1 ^ (0 : ZMod 4).val = 1; simp
        map_mul' := hmk_mul p }
    MulEquiv.ofBijective hom ⟨hmk_inj p, Finite.injective_iff_surjective.mp (hmk_inj p)⟩
  have huniq : ∀ g : QuaternionGroup 2, g ^ 2 = 1 → g ≠ 1 → g = QuaternionGroup.a 2 := by decide
  have ha1_sq : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := by decide
  have hxa0_sq : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := by decide
  have hnc_q8 : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
  have hfix_a2 : ∀ φ : MulAut (QuaternionGroup 2), φ (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
    intro φ
    have hord : orderOf (φ (QuaternionGroup.a 2)) = 2 := by
      rw [φ.orderOf_eq, orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m; decide
    have hsq1 : (φ (QuaternionGroup.a 2)) ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hord.dvd
    exact huniq _ hsq1 (fun h => by rw [h, orderOf_one] at hord; omega)
  let e : MulAut (QuaternionGroup 2) ≃ P :=
    { toFun := fun φ =>
        ⟨(φ (QuaternionGroup.a 1), φ (QuaternionGroup.xa 0)),
          ⟨by rw [← map_pow, ha1_sq, hfix_a2],
           by rw [← map_pow, hxa0_sq, hfix_a2],
           fun h => hnc_q8 (φ.injective (by rw [map_mul, map_mul]; exact h))⟩⟩
      invFun := mkAut
      left_inv := fun φ => by
        ext g
        cases g with
        | a i =>
          change φ (QuaternionGroup.a 1) ^ i.val = φ (QuaternionGroup.a i)
          rw [← map_pow, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
        | xa i =>
          change φ (QuaternionGroup.xa 0) * φ (QuaternionGroup.a 1) ^ i.val = φ (QuaternionGroup.xa i)
          rw [← map_pow, ← map_mul, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val,
            QuaternionGroup.xa_mul_a, zero_add]
      right_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · change p.1.1 ^ (1 : ZMod 4).val = p.1.1
          rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
        · change p.1.2 * p.1.1 ^ (0 : ZMod 4).val = p.1.2; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hP_card]

/-- Verification of Table 1 (`Q₈`): `f(Q₈) = 4`. -/
theorem f_quaternion_two : f (QuaternionGroup 2) = 4 := by
  have hq8_ord4 : ∀ g : QuaternionGroup 2,
      g ≠ QuaternionGroup.a 0 → g ≠ QuaternionGroup.a 2 →
      g ^ 4 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 3 ≠ 1 := by decide
  have hnc_q8 : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
  classical
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hnc : Finset.univ.filter (fun H : Subgroup (QuaternionGroup 2) => ¬ IsCyclic H) = {⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hH
      have hdvd : Nat.card H ∣ 8 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [Nat.card_eq_fintype_card (α := QuaternionGroup 2), QuaternionGroup.card] at h
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 8 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        have hq_le : q ≤ 8 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with h1 | h2 | h4 | h8
      · exfalso; apply hH
        haveI : Subsingleton H :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · exfalso; apply hH; haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card h2
      · exfalso; apply hH
        have hex4 : ∃ g ∈ H, g ≠ QuaternionGroup.a 0 ∧ g ≠ QuaternionGroup.a 2 := by
          by_cases hex : ∃ g ∈ H, g ≠ QuaternionGroup.a 0 ∧ g ≠ QuaternionGroup.a 2
          · exact hex
          · exfalso; push_neg at hex
            have hle : (Finset.univ.filter (fun g : QuaternionGroup 2 => g ∈ H)) ⊆
                {QuaternionGroup.a 0, QuaternionGroup.a 2} := by
              intro g hg; rw [Finset.mem_filter] at hg
              by_cases h0 : g = QuaternionGroup.a 0
              · simp [h0]
              · simp [hex g hg.2 h0]
            have hc := Finset.card_le_card hle
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h4] at hc
            have h2' : ({QuaternionGroup.a (0 : ZMod 4), QuaternionGroup.a 2} :
                Finset (QuaternionGroup 2)).card ≤ 2 := Finset.card_le_two
            omega
        obtain ⟨g, hgH, hg0, hg2⟩ := hex4
        obtain ⟨hg4, hg_sq, hg_cu⟩ := hq8_ord4 g hg0 hg2
        have hord4 : orderOf g = 4 := by
          rw [orderOf_eq_iff (by decide)]
          refine ⟨hg4, fun m hm1 hm2 => ?_⟩
          interval_cases m
          · rw [pow_one]; exact fun h => hg0 (h.trans QuaternionGroup.one_def)
          · exact hg_sq
          · exact hg_cu
        have hsub : Subgroup.zpowers (⟨g, hgH⟩ : H) = ⊤ := by
          refine Subgroup.eq_top_of_card_eq _ ?_
          rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord4, h4]
        exact ⟨⟨g, hgH⟩, fun x => Subgroup.mem_zpowers_iff.mp (hsub.symm ▸ trivial)⟩
      · exact Subgroup.eq_top_of_card_eq H (by rw [h8, Nat.card_eq_fintype_card, QuaternionGroup.card])
    · rintro rfl
      exact not_isCyclic_of_not_comm ⟨QuaternionGroup.a 1, trivial⟩ ⟨QuaternionGroup.xa 0, trivial⟩
        (fun h => hnc_q8 (congrArg Subtype.val h))
  rw [hnc, Finset.sum_singleton, natCard_mulAut_congr Subgroup.topEquiv,
    natCard_mulAut_quaternion_two, QuaternionGroup.card]
  norm_num

/-! ### Section 5: `Q₈ × ℤ₂` — Correction `136, 17/2` → `334, 167/8` -/

/-- The unique homomorphism `Q₈ →* Multiplicative (ZMod 2)` determined by values on `a 1` and `xa 0`. -/
def q8Char (e₁ e₂ : ZMod 2) : QuaternionGroup 2 →* Multiplicative (ZMod 2) where
  toFun := fun g => match g with
    | QuaternionGroup.a i => Multiplicative.ofAdd ((i.val : ZMod 2) * e₁)
    | QuaternionGroup.xa i => Multiplicative.ofAdd (e₂ + (i.val : ZMod 2) * e₁)
  map_one' := by change Multiplicative.ofAdd (((0 : ZMod 4).val : ZMod 2) * e₁) = 1; simp
  map_mul' := fun g₁ g₂ => by
    fin_cases e₁ <;> fin_cases e₂ <;> cases g₁ with
    | a i => cases g₂ with
      | a j => fin_cases i <;> fin_cases j <;> decide
      | xa j => fin_cases i <;> fin_cases j <;> decide
    | xa i => cases g₂ with
      | a j => fin_cases i <;> fin_cases j <;> decide
      | xa j => fin_cases i <;> fin_cases j <;> decide

/-- Every homomorphism `Q₈ →* Multiplicative (ZMod 2)` equals `q8Char (toAdd (χ (a 1))) (toAdd (χ (xa 0)))`. -/
lemma q8Char_eq (χ : QuaternionGroup 2 →* Multiplicative (ZMod 2)) :
    χ = q8Char (Multiplicative.toAdd (χ (QuaternionGroup.a 1)))
               (Multiplicative.toAdd (χ (QuaternionGroup.xa 0))) := by
  apply MonoidHom.ext; intro g
  cases g with
  | a i =>
    have hi : QuaternionGroup.a i = (QuaternionGroup.a 1) ^ i.val := by
      rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
    conv_lhs => rw [hi, map_pow]
    change (χ (QuaternionGroup.a 1)) ^ i.val =
      Multiplicative.ofAdd ((i.val : ZMod 2) * Multiplicative.toAdd (χ (QuaternionGroup.a 1)))
    apply Multiplicative.toAdd.injective
    change i.val • Multiplicative.toAdd (χ (QuaternionGroup.a 1)) = _
    rw [nsmul_eq_mul]; rfl
  | xa i =>
    have hi : QuaternionGroup.xa i = QuaternionGroup.xa 0 * (QuaternionGroup.a 1) ^ i.val := by
      rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]
    conv_lhs => rw [hi, map_mul, map_pow]
    change χ (QuaternionGroup.xa 0) * (χ (QuaternionGroup.a 1)) ^ i.val =
      Multiplicative.ofAdd (Multiplicative.toAdd (χ (QuaternionGroup.xa 0)) +
        (i.val : ZMod 2) * Multiplicative.toAdd (χ (QuaternionGroup.a 1)))
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (χ (QuaternionGroup.xa 0)) +
        i.val • Multiplicative.toAdd (χ (QuaternionGroup.a 1)) = _
    rw [nsmul_eq_mul]; rfl

/-- `|Aut(Q₈ × ℤ₂)| = 192`, via explicit bijection with `Aut(Q₈) × ZMod 2 × ZMod 2 × ZMod 2`. -/
lemma natCard_mulAut_Q8_mul_Z2 :
    Nat.card (MulAut (QuaternionGroup 2 × Multiplicative (ZMod 2))) = 192 := by
  let G := QuaternionGroup 2 × Multiplicative (ZMod 2)
  have hq_sq : ∀ q : QuaternionGroup 2, q ^ 2 = QuaternionGroup.a 0 ∨ q ^ 2 = QuaternionGroup.a 2 := by decide
  have hsq_in : ∀ g : G, g ^ 2 = (QuaternionGroup.a 0, 1) ∨ g ^ 2 = (QuaternionGroup.a 2, 1) := by
    intro ⟨q, t⟩
    have ht : t ^ 2 = 1 := by
      rcases mult_zmod2_cases t with rfl | rfl <;> decide
    rcases hq_sq q with h0 | h2
    · left; exact Prod.ext h0 ht
    · right; exact Prod.ext h2 ht
  have hfix_a2 : ∀ Φ : MulAut G,
      Φ (QuaternionGroup.a 2, 1) = (QuaternionGroup.a 2, 1) := by
    intro Φ
    have hsq : Φ (QuaternionGroup.a 2, 1) = (Φ (QuaternionGroup.a 1, 1)) ^ 2 := by
      rw [← map_pow]; congr 1
    rcases hsq_in (Φ (QuaternionGroup.a 1, 1)) with h0 | h2
    · exfalso
      have h1 : Φ (QuaternionGroup.a 2, 1) = 1 := hsq.trans h0
      have h2' := Φ.injective (h1.trans (map_one Φ).symm)
      have := congrArg Prod.fst h2'
      revert this; decide
    · exact hsq.trans h2
  have hcenter_q8 : ∀ q : QuaternionGroup 2,
      q * QuaternionGroup.a 1 = QuaternionGroup.a 1 * q →
      q * QuaternionGroup.xa 0 = QuaternionGroup.xa 0 * q →
      q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2 := by decide
  have hcenter : ∀ g : G, (∀ h : G, g * h = h * g) →
      g.1 = QuaternionGroup.a 0 ∨ g.1 = QuaternionGroup.a 2 := by
    intro ⟨q, t⟩ hcomm
    exact hcenter_q8 q (congrArg Prod.fst (hcomm (QuaternionGroup.a 1, 1)))
                       (congrArg Prod.fst (hcomm (QuaternionGroup.xa 0, 1)))
  have hΦz : ∀ Φ : MulAut G,
      Φ (1, Multiplicative.ofAdd (1 : ZMod 2)) = (QuaternionGroup.a 0, Multiplicative.ofAdd 1) ∨
      Φ (1, Multiplicative.ofAdd (1 : ZMod 2)) = (QuaternionGroup.a 2, Multiplicative.ofAdd 1) := by
    intro Φ
    have hz_comm : ∀ h : G, Φ (1, Multiplicative.ofAdd 1) * h = h * Φ (1, Multiplicative.ofAdd 1) := by
      intro h
      rw [← Φ.apply_symm_apply h, ← map_mul, ← map_mul]
      congr 1; apply Prod.ext
      · exact (one_mul _).trans (mul_one _).symm
      · exact mul_comm _ _
    have h1 := hcenter _ hz_comm
    have hne1 : Φ (1, Multiplicative.ofAdd 1) ≠ (QuaternionGroup.a 0, 1) := by
      intro h
      have h' := Φ.injective (h.trans (map_one Φ).symm)
      have := congrArg Prod.snd h'; revert this; decide
    have hnea2 : Φ (1, Multiplicative.ofAdd 1) ≠ (QuaternionGroup.a 2, 1) := by
      intro h
      have h' := Φ.injective (h.trans (hfix_a2 Φ).symm)
      have := congrArg Prod.fst h'; revert this; decide
    rcases h1 with h0 | h2
    · left; apply Prod.ext h0
      rcases mult_zmod2_cases (Φ (1, Multiplicative.ofAdd 1)).2 with ht0 | ht1
      · exfalso; apply hne1; exact Prod.ext h0 ht0
      · exact ht1
    · right; apply Prod.ext h2
      rcases mult_zmod2_cases (Φ (1, Multiplicative.ofAdd 1)).2 with ht0 | ht1
      · exfalso; apply hnea2; exact Prod.ext h2 ht0
      · exact ht1
  have ha2_comm : ∀ q : QuaternionGroup 2, QuaternionGroup.a 2 * q = q * QuaternionGroup.a 2 := by decide
  have ha2_sq : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 := by decide
  have huniq_a2 : ∀ g : QuaternionGroup 2, g ^ 2 = 1 → g ≠ 1 → g = QuaternionGroup.a 2 := by decide
  have ha2_pow_all : ∀ q : QuaternionGroup 2, q ≠ 1 → q = QuaternionGroup.a 2 ∨ q ^ 2 = QuaternionGroup.a 2 := by decide
  let T := MulAut (QuaternionGroup 2) × ZMod 2 × ZMod 2 × ZMod 2
  let mkΦ : T → MulAut G := fun ⟨ψ, e₁, e₂, e₃⟩ =>
    let hom : G →* G :=
      { toFun := fun ⟨q, t⟩ =>
          (ψ q * (QuaternionGroup.a 2) ^ ((e₃ * Multiplicative.toAdd t).val),
           q8Char e₁ e₂ q * t)
        map_one' := by
          apply Prod.ext
          · change ψ 1 * (QuaternionGroup.a 2) ^ (e₃ * 0).val = 1
            rw [map_one, mul_zero, ZMod.val_zero, pow_zero, mul_one]
          · change q8Char e₁ e₂ 1 * 1 = 1
            rw [map_one, mul_one]
        map_mul' := fun ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ => by
          apply Prod.ext
          · change ψ (q₁ * q₂) * (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd (t₁ * t₂)).val =
              (ψ q₁ * (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd t₁).val) *
              (ψ q₂ * (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd t₂).val)
            rw [map_mul]
            have hcomm : (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd t₁).val * ψ q₂ =
                ψ q₂ * (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd t₁).val := by
              induction (e₃ * Multiplicative.toAdd t₁).val with
              | zero => simp
              | succ n ih => rw [pow_succ, mul_assoc, ha2_comm, ← mul_assoc, ih, mul_assoc]
            rw [mul_assoc (ψ q₁), mul_assoc (ψ q₁)]
            congr 1
            rw [← mul_assoc, hcomm, mul_assoc, ← pow_add]
            congr 1
            have hexp : ∀ a b : ZMod 2,
                (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (e₃ * (a + b)).val =
                (QuaternionGroup.a 2 : QuaternionGroup 2) ^ ((e₃ * a).val + (e₃ * b).val) := by
              intro a b; fin_cases e₃ <;> fin_cases a <;> fin_cases b <;> decide
            exact hexp (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂)
          · change q8Char e₁ e₂ (q₁ * q₂) * (t₁ * t₂) =
              (q8Char e₁ e₂ q₁ * t₁) * (q8Char e₁ e₂ q₂ * t₂)
            rw [map_mul]; ac_rfl }
    have hinj : Function.Injective hom := by
      rw [injective_iff_map_eq_one]
      intro ⟨q, t⟩ hqt
      have hfst : ψ q * (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd t).val = 1 :=
        congrArg Prod.fst hqt
      have hsnd : q8Char e₁ e₂ q * t = 1 := congrArg Prod.snd hqt
      have hψa2 : ψ (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
        have hord : orderOf (ψ (QuaternionGroup.a 2)) = 2 := by
          rw [ψ.orderOf_eq, orderOf_eq_iff (by decide)]
          refine ⟨by decide, fun m hm1 hm2 => ?_⟩; interval_cases m; decide
        have hsq1 : (ψ (QuaternionGroup.a 2)) ^ 2 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hord.dvd
        exact huniq_a2 _ hsq1 (fun h => by rw [h, orderOf_one] at hord; omega)
      have hψq_in : ψ q = 1 ∨ ψ q = QuaternionGroup.a 2 := by
        have hpow : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (e₃ * Multiplicative.toAdd t).val = 1 ∨
            (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (e₃ * Multiplicative.toAdd t).val = QuaternionGroup.a 2 := by
          rcases mult_zmod2_cases t with rfl | rfl <;> fin_cases e₃ <;> decide
        rcases hpow with h1 | h2
        · left; rw [h1, mul_one] at hfst; exact hfst
        · right; rw [h2] at hfst
          have := congrArg (fun x => x * QuaternionGroup.a 2) hfst
          dsimp only at this
          rw [mul_assoc, ← sq, ha2_sq, mul_one, one_mul] at this; exact this
      have hq_in : q = 1 ∨ q = QuaternionGroup.a 2 := by
        rcases hψq_in with h1 | h2
        · left; exact ψ.injective (h1.trans (map_one ψ).symm)
        · right; exact ψ.injective (h2.trans hψa2.symm)
      have hχq : q8Char e₁ e₂ q = 1 := by
        rcases hq_in with rfl | rfl
        · exact map_one _
        · fin_cases e₁ <;> fin_cases e₂ <;> decide
      rw [hχq, one_mul] at hsnd
      subst hsnd
      simp only [toAdd_one, mul_zero, ZMod.val_zero, pow_zero, mul_one] at hfst
      exact Prod.ext (ψ.injective (hfst.trans (map_one ψ).symm)) rfl
    MulEquiv.ofBijective hom ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let extract : MulAut G → T := fun Φ =>
    let ψ_hom : QuaternionGroup 2 →* QuaternionGroup 2 :=
      (MonoidHom.fst _ _).comp (Φ.toMonoidHom.comp (MonoidHom.inl _ _))
    have hψ_inj : Function.Injective ψ_hom := by
      rw [injective_iff_map_eq_one]
      intro q hq
      by_cases hq1 : q = 1
      · exact hq1
      · exfalso
        have ha2_ker : ψ_hom (QuaternionGroup.a 2) = 1 := by
          rcases ha2_pow_all q hq1 with rfl | hsq
          · exact hq
          · rw [← hsq, map_pow, hq, one_pow]
        have ha2_fix : ψ_hom (QuaternionGroup.a 2) = QuaternionGroup.a 2 :=
          congrArg Prod.fst (hfix_a2 Φ)
        rw [ha2_fix] at ha2_ker
        revert ha2_ker; decide
    let ψ : MulAut (QuaternionGroup 2) :=
      MulEquiv.ofBijective ψ_hom ⟨hψ_inj, Finite.injective_iff_surjective.mp hψ_inj⟩
    let χ : QuaternionGroup 2 →* Multiplicative (ZMod 2) :=
      (MonoidHom.snd _ _).comp (Φ.toMonoidHom.comp (MonoidHom.inl _ _))
    let e₃ : ZMod 2 := if (Φ (1, Multiplicative.ofAdd 1)).1 = QuaternionGroup.a 0 then 0 else 1
    (ψ, Multiplicative.toAdd (χ (QuaternionGroup.a 1)),
        Multiplicative.toAdd (χ (QuaternionGroup.xa 0)), e₃)
  let e : MulAut G ≃ T :=
    { toFun := extract
      invFun := mkΦ
      left_inv := fun Φ => by
        ext ⟨q, t⟩
        · have hdecomp : (q, t) = (q, (1 : Multiplicative (ZMod 2))) * (1, t) :=
            Prod.ext (mul_one q).symm (one_mul t).symm
          conv_rhs => rw [hdecomp, map_mul]
          change (Φ (q, 1)).1 * (QuaternionGroup.a 2) ^ _ = (Φ (q, 1)).1 * (Φ (1, t)).1
          congr 1
          rcases mult_zmod2_cases t with rfl | rfl
          · change (QuaternionGroup.a 2) ^ (_ * (0 : ZMod 2)).val = (Φ (1, 1)).1
            rw [mul_zero, ZMod.val_zero, pow_zero]
            change 1 = (Φ 1).1; rw [map_one]; rfl
          · rcases hΦz Φ with hz | hz
            · rw [hz]
              change (QuaternionGroup.a 2) ^
                ((if (QuaternionGroup.a 0 : QuaternionGroup 2) = QuaternionGroup.a 0 then (0 : ZMod 2) else 1) *
                  (1 : ZMod 2)).val = QuaternionGroup.a 0
              decide
            · rw [hz]
              change (QuaternionGroup.a 2) ^
                ((if (QuaternionGroup.a 2 : QuaternionGroup 2) = QuaternionGroup.a 0 then (0 : ZMod 2) else 1) *
                  (1 : ZMod 2)).val = QuaternionGroup.a 2
              decide
        · have hdecomp : (q, t) = (q, (1 : Multiplicative (ZMod 2))) * (1, t) :=
            Prod.ext (mul_one q).symm (one_mul t).symm
          conv_rhs => rw [hdecomp, map_mul]
          let χ : QuaternionGroup 2 →* Multiplicative (ZMod 2) :=
            (MonoidHom.snd _ _).comp (Φ.toMonoidHom.comp (MonoidHom.inl _ _))
          have hχeq : q8Char (Multiplicative.toAdd (χ (QuaternionGroup.a 1)))
                             (Multiplicative.toAdd (χ (QuaternionGroup.xa 0))) q = (Φ (q, 1)).2 := by
            rw [← q8Char_eq χ]; rfl
          change q8Char _ _ q * t = (Φ (q, 1)).2 * (Φ (1, t)).2
          rw [hχeq]
          congr 1
          rcases mult_zmod2_cases t with rfl | rfl
          · change 1 = (Φ 1).2; rw [map_one]; rfl
          · rcases hΦz Φ with hz | hz <;> rw [hz]
      right_inv := fun ⟨ψ, e₁, e₂, e₃⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext q
          change ψ q * (QuaternionGroup.a 2) ^ (e₃ * Multiplicative.toAdd (1 : Multiplicative (ZMod 2))).val = ψ q
          rw [toAdd_one, mul_zero, ZMod.val_zero, pow_zero, mul_one]
        · change Multiplicative.toAdd (q8Char e₁ e₂ (QuaternionGroup.a 1) * 1) = e₁
          fin_cases e₁ <;> fin_cases e₂ <;> decide
        · change Multiplicative.toAdd (q8Char e₁ e₂ (QuaternionGroup.xa 0) * 1) = e₂
          fin_cases e₁ <;> fin_cases e₂ <;> decide
        · change (if ψ 1 * (QuaternionGroup.a 2) ^ (e₃ * (1 : ZMod 2)).val = QuaternionGroup.a 0
            then (0 : ZMod 2) else 1) = e₃
          rw [map_one, one_mul, mul_one]
          fin_cases e₃ <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, ← Nat.card_eq_fintype_card, natCard_mulAut_quaternion_two, ZMod.card]

/-- The center `Z(Q₈ × ℤ₂) = {a 0, a 2} × ℤ₂ ≅ V₄`, unique noncyclic subgroup of order 4. -/
def Q8Z2_V4 : Subgroup (QuaternionGroup 2 × Multiplicative (ZMod 2)) where
  carrier := {g | g.1 = QuaternionGroup.a 0 ∨ g.1 = QuaternionGroup.a 2}
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (simp only [Set.mem_setOf_eq, Prod.fst_mul, ha, hb, QuaternionGroup.a_mul_a]; decide)
  one_mem' := by left; rfl
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · left; change a.1⁻¹ = _; rw [ha]; decide
    · right; change a.1⁻¹ = _; rw [ha]; decide

/-- The 7 maximal subgroups (order 8) of `Q₈ × ℤ₂`, given uniformly as kernels of the
    7 nonzero homomorphisms `(q, t) ↦ q8Char e₁ e₂ q * t^{e₃}` into `Multiplicative (ZMod 2)`. -/
def Q8Z2_Max (e₁ e₂ e₃ : ZMod 2) : Subgroup (QuaternionGroup 2 × Multiplicative (ZMod 2)) :=
  ({ toFun := fun ⟨q, t⟩ => q8Char e₁ e₂ q * Multiplicative.ofAdd (e₃ * Multiplicative.toAdd t)
     map_one' := by simp
     map_mul' := fun ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ => by
       dsimp only; rw [map_mul]
       have h1 : Multiplicative.ofAdd (e₃ * Multiplicative.toAdd (t₁ * t₂)) =
           Multiplicative.ofAdd (e₃ * Multiplicative.toAdd t₁) *
           Multiplicative.ofAdd (e₃ * Multiplicative.toAdd t₂) := by
         change _ = Multiplicative.ofAdd (_ + _)
         congr 1; simp [mul_add]
       rw [h1]; ac_rfl } : QuaternionGroup 2 × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)).ker

lemma Q8Z2_V4_equiv :
    Nonempty ((Q8Z2_V4 : Type) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let f1 : Q8Z2_V4 → Multiplicative (ZMod 2 × ZMod 2) := fun ⟨⟨q, t⟩, _⟩ =>
    Multiplicative.ofAdd (if q = QuaternionGroup.a 0 then 0 else 1, Multiplicative.toAdd t)
  let f2 : Multiplicative (ZMod 2 × ZMod 2) → Q8Z2_V4 := fun x =>
    match Multiplicative.toAdd x with
    | (a, b) => ⟨(if a = 0 then QuaternionGroup.a 0 else QuaternionGroup.a 2,
                  Multiplicative.ofAdd b),
                 by by_cases h : a = 0 <;> simp [Q8Z2_V4, h]⟩
  refine ⟨{
    toFun := f1
    invFun := f2
    left_inv := fun ⟨⟨q, t⟩, hq⟩ => by
      rcases hq with h0 | h2
      · change q = QuaternionGroup.a 0 at h0
        apply Subtype.ext; apply Prod.ext
        · change (if (if q = QuaternionGroup.a 0 then (0 : ZMod 2) else 1) = 0
            then QuaternionGroup.a 0 else QuaternionGroup.a 2) = q
          rw [h0]; decide
        · simp [f1, f2]
      · change q = QuaternionGroup.a 2 at h2
        apply Subtype.ext; apply Prod.ext
        · change (if (if q = QuaternionGroup.a 0 then (0 : ZMod 2) else 1) = 0
            then QuaternionGroup.a 0 else QuaternionGroup.a 2) = q
          rw [h2]; decide
        · simp [f1, f2]
    right_inv := fun x => by
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    map_mul' := fun ⟨⟨q₁, t₁⟩, h1⟩ ⟨⟨q₂, t₂⟩, h2⟩ => by
      change Multiplicative.ofAdd (if q₁ * q₂ = QuaternionGroup.a 0 then 0 else 1, Multiplicative.toAdd (t₁ * t₂)) =
        Multiplicative.ofAdd (if q₁ = QuaternionGroup.a 0 then 0 else 1, Multiplicative.toAdd t₁) *
        Multiplicative.ofAdd (if q₂ = QuaternionGroup.a 0 then 0 else 1, Multiplicative.toAdd t₂)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        (change q₁ = _ at h1; change q₂ = _ at h2; rw [h1, h2]
         rcases mult_zmod2_cases t₁ with rfl | rfl <;>
         rcases mult_zmod2_cases t₂ with rfl | rfl <;> decide) }⟩

/-- For `(e₁, e₂) ≠ (0, 0)` and `e₃ = 0`, `Q8Z2_Max e₁ e₂ 0 ≃* Multiplicative (ZMod 4 × ZMod 2)`. -/
lemma Q8Z2_Max_Z4Z2_equiv (e₁ e₂ : ZMod 2) (hne : (e₁, e₂) ≠ (0, 0)) :
    Nonempty ((Q8Z2_Max e₁ e₂ 0 : Type) ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
  let g₀ : QuaternionGroup 2 :=
    if e₁ = 0 then QuaternionGroup.a 1
    else if e₂ = 0 then QuaternionGroup.xa 0
    else QuaternionGroup.xa 1
  have hg₀_mem : ∀ i : ZMod 4, q8Char e₁ e₂ (g₀ ^ i.val) = 1 := by
    intro i; fin_cases e₁ <;> fin_cases e₂
    · exact absurd rfl hne
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
  have hker_char : ∀ q : QuaternionGroup 2, q8Char e₁ e₂ q = 1 ↔ ∃ i : ZMod 4, q = g₀ ^ i.val := by
    intro q; fin_cases e₁ <;> fin_cases e₂
    · exact absurd rfl hne
    · revert q; decide
    · revert q; decide
    · revert q; decide
  have hg₀_pow4 : g₀ ^ 4 = 1 := by fin_cases e₁ <;> fin_cases e₂ <;> decide
  let hom : Multiplicative (ZMod 4 × ZMod 2) →* Q8Z2_Max e₁ e₂ 0 :=
    { toFun := fun x =>
        ⟨(g₀ ^ (Multiplicative.toAdd x).1.val, Multiplicative.ofAdd (Multiplicative.toAdd x).2), by
          change q8Char e₁ e₂ (g₀ ^ _) * Multiplicative.ofAdd (0 * _) = 1
          rw [hg₀_mem, zero_mul]; rfl⟩
      map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
      map_mul' := fun x y => by
        apply Subtype.ext; apply Prod.ext
        · change g₀ ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val =
            g₀ ^ (Multiplicative.toAdd x).1.val * g₀ ^ (Multiplicative.toAdd y).1.val
          rw [← pow_add]
          have hdiv : ∀ n : ℕ, g₀ ^ n = g₀ ^ (n % 4) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 4]
            rw [pow_add, pow_mul, hg₀_pow4, one_pow, one_mul]
          rw [hdiv, hdiv (_ + _), ZMod.val_add, Nat.mod_mod]
        · rfl }
  have hbij : Function.Bijective hom := by
    constructor
    · intro x y h
      have h1 : g₀ ^ (Multiplicative.toAdd x).1.val = g₀ ^ (Multiplicative.toAdd y).1.val :=
        congrArg (fun z : Q8Z2_Max e₁ e₂ 0 => z.1.1) h
      have h2 : Multiplicative.ofAdd (Multiplicative.toAdd x).2 =
          Multiplicative.ofAdd (Multiplicative.toAdd y).2 :=
        congrArg (fun z : Q8Z2_Max e₁ e₂ 0 => z.1.2) h
      have hfst : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd y).1 := by
        have hinj_pow : ∀ i j : ZMod 4, g₀ ^ i.val = g₀ ^ j.val → i = j := by
          fin_cases e₁ <;> fin_cases e₂
          · exact absurd rfl hne
          · decide
          · decide
          · decide
        exact hinj_pow _ _ h1
      have hsnd : (Multiplicative.toAdd x).2 = (Multiplicative.toAdd y).2 :=
        Multiplicative.ofAdd.injective h2
      exact Multiplicative.toAdd.injective (Prod.ext hfst hsnd)
    · rintro ⟨⟨q, t⟩, hmem⟩
      change q8Char e₁ e₂ q * Multiplicative.ofAdd (0 * Multiplicative.toAdd t) = 1 at hmem
      simp only [zero_mul, ofAdd_zero, mul_one] at hmem
      obtain ⟨i, rfl⟩ := (hker_char q).mp hmem
      exact ⟨Multiplicative.ofAdd (i, Multiplicative.toAdd t), Subtype.ext (Prod.ext rfl rfl)⟩
  exact ⟨(MulEquiv.ofBijective hom hbij).symm⟩

/-- For any `(e₁, e₂)` and `e₃ = 1`, `Q8Z2_Max e₁ e₂ 1 ≃* QuaternionGroup 2`. -/
lemma Q8Z2_Max_Q8_equiv (e₁ e₂ : ZMod 2) :
    Nonempty ((Q8Z2_Max e₁ e₂ 1 : Type) ≃* QuaternionGroup 2) := by
  let hom : QuaternionGroup 2 →* Q8Z2_Max e₁ e₂ 1 :=
    { toFun := fun q => ⟨(q, q8Char e₁ e₂ q), by
        change q8Char e₁ e₂ q * Multiplicative.ofAdd (1 * Multiplicative.toAdd (q8Char e₁ e₂ q)) = 1
        rw [one_mul, ofAdd_toAdd]
        change Multiplicative.ofAdd (Multiplicative.toAdd (q8Char e₁ e₂ q) +
          Multiplicative.toAdd (q8Char e₁ e₂ q)) = Multiplicative.ofAdd 0
        congr 1
        generalize Multiplicative.toAdd (q8Char e₁ e₂ q) = a
        fin_cases a <;> decide⟩
      map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
      map_mul' := fun q₁ q₂ => by apply Subtype.ext; apply Prod.ext <;> simp }
  have hbij : Function.Bijective hom := by
    constructor
    · intro q₁ q₂ h; exact congrArg (fun z : Q8Z2_Max e₁ e₂ 1 => z.1.1) h
    · rintro ⟨⟨q, t⟩, hmem⟩
      change q8Char e₁ e₂ q * Multiplicative.ofAdd (1 * Multiplicative.toAdd t) = 1 at hmem
      rw [one_mul, ofAdd_toAdd] at hmem
      have ht : t = q8Char e₁ e₂ q := by
        have hsum : Multiplicative.toAdd (q8Char e₁ e₂ q) + Multiplicative.toAdd t = 0 :=
          Multiplicative.ofAdd.injective hmem
        apply Multiplicative.toAdd.injective
        generalize Multiplicative.toAdd (q8Char e₁ e₂ q) = a at hsum ⊢
        generalize Multiplicative.toAdd t = b at hsum ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      exact ⟨q, Subtype.ext (Prod.ext rfl ht.symm)⟩
  exact ⟨(MulEquiv.ofBijective hom hbij).symm⟩

/-- Every subgroup of order 8 in `Q₈ × ℤ₂` equals `Q8Z2_Max e₁ e₂ e₃` for some `(e₁, e₂, e₃) ≠ (0, 0, 0)`. -/
lemma Q8Z2_order8_eq_Max (H : Subgroup (QuaternionGroup 2 × Multiplicative (ZMod 2)))
    (h8 : Nat.card H = 8) :
    ∃ e₁ e₂ e₃ : ZMod 2, (e₁, e₂, e₃) ≠ (0, 0, 0) ∧ H = Q8Z2_Max e₁ e₂ e₃ := by
  have hq0_all : ∀ q : QuaternionGroup 2, q8Char 0 0 q = 1 := by decide
  classical
  let G := QuaternionGroup 2 × Multiplicative (ZMod 2)
  have hcardG : Nat.card G = 16 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, QuaternionGroup.card,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hind : H.index = 2 := by
    have hmul := Subgroup.card_mul_index H
    rw [h8, hcardG] at hmul; omega
  haveI : H.Normal := Subgroup.normal_of_index_eq_two hind
  have hcardQ : Nat.card (G ⧸ H) = 2 := by
    rw [← Subgroup.index_eq_card, hind]
  have hquot_equiv : Nonempty ((G ⧸ H) ≃* Multiplicative (ZMod 2)) := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hcardQ
    obtain ⟨g, hg⟩ := hcyc
    have hord : orderOf g = 2 := by
      have hsub : Subgroup.zpowers g = ⊤ :=
        (Subgroup.eq_top_iff' _).mpr (fun x => Subgroup.mem_zpowers_iff.mpr (hg x))
      have h1 := Nat.card_zpowers g
      rw [hsub, Nat.card_congr Subgroup.topEquiv.toEquiv, hcardQ] at h1
      exact h1.symm
    have hg2 : g ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord.dvd
    let φ : Multiplicative (ZMod 2) →* (G ⧸ H) :=
      { toFun := fun x => g ^ (Multiplicative.toAdd x).val
        map_one' := by simp
        map_mul' := fun x y => by
          change g ^ ((Multiplicative.toAdd x) + (Multiplicative.toAdd y)).val =
            g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
          rw [← pow_add]
          have hdiv : ∀ n : ℕ, g ^ n = g ^ (n % 2) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 2]
            rw [pow_add, pow_mul, hg2, one_pow, one_mul]
          rw [hdiv, hdiv (_ + _), ZMod.val_add, Nat.mod_mod] }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro x hx
      rcases mult_zmod2_cases x with rfl | rfl
      · rfl
      · exfalso
        change g ^ (1 : ZMod 2).val = 1 at hx
        rw [ZMod.val_one, pow_one] at hx
        rw [hx, orderOf_one] at hord; omega
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card,
          ← Nat.card_eq_fintype_card, hcardQ]⟩
    exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩
  obtain ⟨eQ⟩ := hquot_equiv
  let χ : G →* Multiplicative (ZMod 2) := eQ.toMonoidHom.comp (QuotientGroup.mk' H)
  have hker : χ.ker = H := by
    ext g
    simp only [MonoidHom.mem_ker, χ, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, map_eq_one_iff _ eQ.injective]
    exact QuotientGroup.eq_one_iff g
  let χ1 : QuaternionGroup 2 →* Multiplicative (ZMod 2) := χ.comp (MonoidHom.inl _ _)
  let e₁ := Multiplicative.toAdd (χ1 (QuaternionGroup.a 1))
  let e₂ := Multiplicative.toAdd (χ1 (QuaternionGroup.xa 0))
  let e₃ := Multiplicative.toAdd (χ (1, Multiplicative.ofAdd 1))
  have hχ_eq : ∀ g : G, χ g = q8Char e₁ e₂ g.1 * Multiplicative.ofAdd (e₃ * Multiplicative.toAdd g.2) := by
    intro ⟨q, t⟩
    have hdecomp : (q, t) = (q, (1 : Multiplicative (ZMod 2))) * (1, t) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_mul]
    congr 1
    · change χ1 q = q8Char e₁ e₂ q
      rw [q8Char_eq χ1]
    · rcases mult_zmod2_cases t with rfl | rfl
      · change χ 1 = Multiplicative.ofAdd (e₃ * 0); rw [map_one, mul_zero]; rfl
      · simp [e₃]
  have hEq : H = Q8Z2_Max e₁ e₂ e₃ := by
    rw [← hker]; ext g
    change χ g = 1 ↔ q8Char e₁ e₂ g.1 * Multiplicative.ofAdd (e₃ * Multiplicative.toAdd g.2) = 1
    rw [hχ_eq g]
  have hne : (e₁, e₂, e₃) ≠ (0, 0, 0) := by
    intro h0
    have he1 : e₁ = 0 := congrArg Prod.fst h0
    have he2 : e₂ = 0 := congrArg (fun p => p.2.1) h0
    have he3 : e₃ = 0 := congrArg (fun p => p.2.2) h0
    have htop : H = ⊤ := by
      rw [hEq, he1, he2, he3]; ext ⟨q, t⟩
      simp only [Subgroup.mem_top, iff_true]
      change q8Char 0 0 q * Multiplicative.ofAdd (0 * Multiplicative.toAdd t) = 1
      rw [hq0_all q, zero_mul]; rfl
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcardG] at h8
    omega
  exact ⟨e₁, e₂, e₃, hne, hEq⟩

/-- Correction to Table 1 of `arXiv:2611.34371`: `f(Q₈ × ℤ₂) = 167 / 8` (not `17 / 2`). -/
theorem f_quaternion_two_mul_zmod_two :
    f (QuaternionGroup 2 × Multiplicative (ZMod 2)) = 167 / 8 := by
  have hq8_pows : ∀ q : QuaternionGroup 2,
      q ^ 4 = 1 ∧
      (q ^ 2 = 1 → q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2) ∧
      (q ^ 3 = 1 → q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2) := by decide
  have hnc_q8 : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
  have hz2_iff : ∀ a b : ZMod 2,
      (Multiplicative.ofAdd a = (1 : Multiplicative (ZMod 2)) ↔ Multiplicative.ofAdd b = 1) →
      a = b := by decide
  have hq8_a1 : ∀ e₁ e₂ e₃ : ZMod 2,
      q8Char e₁ e₂ (QuaternionGroup.a 1) * Multiplicative.ofAdd (e₃ * 0) = Multiplicative.ofAdd e₁ := by
    intro e₁ e₂ e₃; fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;> decide
  have hq8_xa0 : ∀ e₁ e₂ e₃ : ZMod 2,
      q8Char e₁ e₂ (QuaternionGroup.xa 0) * Multiplicative.ofAdd (e₃ * 0) = Multiplicative.ofAdd e₂ := by
    intro e₁ e₂ e₃; fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;> decide
  have hq8_one : ∀ e₁ e₂ e₃ : ZMod 2,
      q8Char e₁ e₂ 1 * Multiplicative.ofAdd (e₃ * 1) = Multiplicative.ofAdd e₃ := by
    intro e₁ e₂ e₃; fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;> decide
  have hmax_inj_aux : ∀ e₁ e₂ e₃ f₁ f₂ f₃ : ZMod 2,
      ((q8Char e₁ e₂ (QuaternionGroup.a 1) * Multiplicative.ofAdd (e₃ * 0) = 1) ↔
       (q8Char f₁ f₂ (QuaternionGroup.a 1) * Multiplicative.ofAdd (f₃ * 0) = 1)) →
      ((q8Char e₁ e₂ (QuaternionGroup.xa 0) * Multiplicative.ofAdd (e₃ * 0) = 1) ↔
       (q8Char f₁ f₂ (QuaternionGroup.xa 0) * Multiplicative.ofAdd (f₃ * 0) = 1)) →
      ((q8Char e₁ e₂ 1 * Multiplicative.ofAdd (e₃ * 1) = 1) ↔
       (q8Char f₁ f₂ 1 * Multiplicative.ofAdd (f₃ * 1) = 1)) →
      (e₁, e₂, e₃) = (f₁, f₂, f₃) := by
    intro e₁ e₂ e₃ f₁ f₂ f₃ h1 h2 h3
    rw [hq8_a1, hq8_a1] at h1
    rw [hq8_xa0, hq8_xa0] at h2
    rw [hq8_one, hq8_one] at h3
    rw [hz2_iff e₁ f₁ h1, hz2_iff e₂ f₂ h2, hz2_iff e₃ f₃ h3]
  classical
  let G := QuaternionGroup 2 × Multiplicative (ZMod 2)
  have hcardG : Fintype.card G = 16 := by
    rw [Fintype.card_prod, QuaternionGroup.card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hcard_V4 : Nat.card Q8Z2_V4 = 4 := by
    obtain ⟨e⟩ := Q8Z2_V4_equiv
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hnc : Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H) =
      {Q8Z2_V4,
       Q8Z2_Max 1 0 0, Q8Z2_Max 0 1 0, Q8Z2_Max 1 1 0,
       Q8Z2_Max 0 0 1, Q8Z2_Max 1 0 1, Q8Z2_Max 0 1 1, Q8Z2_Max 1 1 1,
       ⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hH
      have hdvd : Nat.card H ∣ 16 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [Nat.card_eq_fintype_card (α := G), hcardG] at h
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨
          Nat.card H = 8 ∨ Nat.card H = 16 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        have hq_le : q ≤ 16 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with h1 | h2 | h4 | h8 | h16
      · exfalso; apply hH
        haveI : Subsingleton H :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · exfalso; apply hH; haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card h2
      · left
        have hle : H ≤ Q8Z2_V4 := by
          intro ⟨q, t⟩ hqt
          change q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2
          by_cases h02 : q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2
          · exact h02
          · exfalso; apply hH
            have hord4 : orderOf (⟨(q, t), hqt⟩ : H) = 4 := by
              rw [Subgroup.orderOf_mk, orderOf_eq_iff (by decide)]
              obtain ⟨hq4, hq2, hq3⟩ := hq8_pows q
              have ht2 : t ^ 2 = 1 := by rcases mult_zmod2_cases t with rfl | rfl <;> decide
              have ht4 : t ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht2, one_pow]
              refine ⟨Prod.ext hq4 ht4, fun m hm1 hm2 hpow => ?_⟩
              have hqm : q ^ m = 1 := congrArg Prod.fst hpow
              interval_cases m
              · rw [pow_one] at hqm; exact h02 (Or.inl (hqm.trans QuaternionGroup.one_def))
              · exact h02 (hq2 hqm)
              · exact h02 (hq3 hqm)
            have hsub : Subgroup.zpowers (⟨(q, t), hqt⟩ : H) = ⊤ := by
              refine Subgroup.eq_top_of_card_eq _ ?_
              rw [Nat.card_zpowers, hord4, h4]
            exact ⟨⟨(q, t), hqt⟩, fun x => Subgroup.mem_zpowers_iff.mp (hsub.symm ▸ trivial)⟩
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_V4, h4])
      · obtain ⟨e₁, e₂, e₃, hne, hEq⟩ := Q8Z2_order8_eq_Max H h8
        fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃
        · exact absurd rfl hne
        · right; right; right; right; left; exact hEq
        · right; right; left; exact hEq
        · right; right; right; right; right; right; left; exact hEq
        · right; left; exact hEq
        · right; right; right; right; right; left; exact hEq
        · right; right; right; left; exact hEq
        · right; right; right; right; right; right; right; left; exact hEq
      · right; right; right; right; right; right; right; right
        exact Subgroup.eq_top_of_card_eq H (by rw [h16, Nat.card_eq_fintype_card, hcardG])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨e⟩ := Q8Z2_V4_equiv; exact not_isCyclic_of_equiv_V4 e
      · obtain ⟨e⟩ := Q8Z2_Max_Z4Z2_equiv 1 0 (by decide); exact not_isCyclic_of_equiv_Z4Z2 e
      · obtain ⟨e⟩ := Q8Z2_Max_Z4Z2_equiv 0 1 (by decide); exact not_isCyclic_of_equiv_Z4Z2 e
      · obtain ⟨e⟩ := Q8Z2_Max_Z4Z2_equiv 1 1 (by decide); exact not_isCyclic_of_equiv_Z4Z2 e
      · obtain ⟨e⟩ := Q8Z2_Max_Q8_equiv 0 0
        exact not_isCyclic_of_not_comm (e.symm (QuaternionGroup.a 1)) (e.symm (QuaternionGroup.xa 0))
          (fun h => hnc_q8 (by have := congrArg e h; simpa [map_mul] using this))
      · obtain ⟨e⟩ := Q8Z2_Max_Q8_equiv 1 0
        exact not_isCyclic_of_not_comm (e.symm (QuaternionGroup.a 1)) (e.symm (QuaternionGroup.xa 0))
          (fun h => hnc_q8 (by have := congrArg e h; simpa [map_mul] using this))
      · obtain ⟨e⟩ := Q8Z2_Max_Q8_equiv 0 1
        exact not_isCyclic_of_not_comm (e.symm (QuaternionGroup.a 1)) (e.symm (QuaternionGroup.xa 0))
          (fun h => hnc_q8 (by have := congrArg e h; simpa [map_mul] using this))
      · obtain ⟨e⟩ := Q8Z2_Max_Q8_equiv 1 1
        exact not_isCyclic_of_not_comm (e.symm (QuaternionGroup.a 1)) (e.symm (QuaternionGroup.xa 0))
          (fun h => hnc_q8 (by have := congrArg e h; simpa [map_mul] using this))
      · exact not_isCyclic_of_not_comm
          ⟨(QuaternionGroup.a 1, 1), trivial⟩ ⟨(QuaternionGroup.xa 0, 1), trivial⟩
          (fun h => hnc_q8 (congrArg (fun z : G => z.1) (congrArg Subtype.val h)))
  rw [hnc]
  have hmax_card : ∀ e₁ e₂ e₃ : ZMod 2, (e₁, e₂, e₃) ≠ (0, 0, 0) →
      Nat.card (Q8Z2_Max e₁ e₂ e₃) = 8 := by
    intro e₁ e₂ e₃ hne
    fin_cases e₃
    · dsimp only at hne ⊢
      change Nat.card (Q8Z2_Max e₁ e₂ 0) = 8
      obtain ⟨e⟩ := Q8Z2_Max_Z4Z2_equiv e₁ e₂ (fun h => hne (by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl))
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card, ZMod.card]
    · dsimp only at hne ⊢
      change Nat.card (Q8Z2_Max e₁ e₂ 1) = 8
      obtain ⟨e⟩ := Q8Z2_Max_Q8_equiv e₁ e₂
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hmax_ne_V4 : ∀ e₁ e₂ e₃ : ZMod 2, (e₁, e₂, e₃) ≠ (0, 0, 0) → Q8Z2_V4 ≠ Q8Z2_Max e₁ e₂ e₃ := by
    intro e₁ e₂ e₃ hne hEq
    have := congrArg (fun K : Subgroup G => Nat.card K) hEq
    dsimp only at this; rw [hcard_V4, hmax_card e₁ e₂ e₃ hne] at this; omega
  have hV4_ne_top : Q8Z2_V4 ≠ ⊤ := by
    intro hEq
    have := congrArg (fun K : Subgroup G => Nat.card K) hEq
    dsimp only at this
    rw [hcard_V4, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, hcardG] at this; omega
  have hmax_ne_top : ∀ e₁ e₂ e₃ : ZMod 2, (e₁, e₂, e₃) ≠ (0, 0, 0) → Q8Z2_Max e₁ e₂ e₃ ≠ ⊤ := by
    intro e₁ e₂ e₃ hne hEq
    have := congrArg (fun K : Subgroup G => Nat.card K) hEq
    dsimp only at this
    rw [hmax_card e₁ e₂ e₃ hne, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_eq_fintype_card, hcardG] at this; omega
  have hmax_inj : ∀ e₁ e₂ e₃ f₁ f₂ f₃ : ZMod 2,
      Q8Z2_Max e₁ e₂ e₃ = Q8Z2_Max f₁ f₂ f₃ → (e₁, e₂, e₃) = (f₁, f₂, f₃) := by
    intro e₁ e₂ e₃ f₁ f₂ f₃ hEq
    have h1 := iff_of_eq (congrArg (fun K : Subgroup G => (QuaternionGroup.a 1, (1 : Multiplicative (ZMod 2))) ∈ K) hEq)
    have h2 := iff_of_eq (congrArg (fun K : Subgroup G => (QuaternionGroup.xa 0, (1 : Multiplicative (ZMod 2))) ∈ K) hEq)
    have h3 := iff_of_eq (congrArg (fun K : Subgroup G => ((1 : QuaternionGroup 2), Multiplicative.ofAdd (1 : ZMod 2)) ∈ K) hEq)
    exact hmax_inj_aux e₁ e₂ e₃ f₁ f₂ f₃ h1 h2 h3
  have hmax_ne : ∀ e₁ e₂ e₃ f₁ f₂ f₃ : ZMod 2,
      (e₁, e₂, e₃) ≠ (f₁, f₂, f₃) → Q8Z2_Max e₁ e₂ e₃ ≠ Q8Z2_Max f₁ f₂ f₃ :=
    fun e₁ e₂ e₃ f₁ f₂ f₃ hne hEq => hne (hmax_inj e₁ e₂ e₃ f₁ f₂ f₃ hEq)
  rw [Finset.sum_insert (by simp [hmax_ne_V4, hV4_ne_top]),
      Finset.sum_insert (by simp [hmax_ne, hmax_ne_top]),
      Finset.sum_insert (by simp [hmax_ne, hmax_ne_top]),
      Finset.sum_insert (by simp [hmax_ne, hmax_ne_top]),
      Finset.sum_insert (by simp [hmax_ne, hmax_ne_top]),
      Finset.sum_insert (by simp [hmax_ne, hmax_ne_top]),
      Finset.sum_insert (by simp [hmax_ne, hmax_ne_top]),
      Finset.sum_insert (by simp [hmax_ne_top]),
      Finset.sum_singleton]
  have hV4_aut : Nat.card (MulAut Q8Z2_V4) = 6 := by
    obtain ⟨e⟩ := Q8Z2_V4_equiv; rw [natCard_mulAut_congr e, natCard_mulAut_V4]
  have hZ4Z2_aut : ∀ e₁ e₂ : ZMod 2, (e₁, e₂) ≠ (0, 0) →
      Nat.card (MulAut (Q8Z2_Max e₁ e₂ 0)) = 8 := fun e₁ e₂ hne => by
    obtain ⟨e⟩ := Q8Z2_Max_Z4Z2_equiv e₁ e₂ hne; rw [natCard_mulAut_congr e, natCard_mulAut_Z4Z2]
  have hQ8_aut : ∀ e₁ e₂ : ZMod 2, Nat.card (MulAut (Q8Z2_Max e₁ e₂ 1)) = 24 := fun e₁ e₂ => by
    obtain ⟨e⟩ := Q8Z2_Max_Q8_equiv e₁ e₂; rw [natCard_mulAut_congr e, natCard_mulAut_quaternion_two]
  have htop_aut : Nat.card (MulAut (⊤ : Subgroup G)) = 192 := by
    rw [natCard_mulAut_congr Subgroup.topEquiv, natCard_mulAut_Q8_mul_Z2]
  rw [hV4_aut, hZ4Z2_aut 1 0 (by decide), hZ4Z2_aut 0 1 (by decide), hZ4Z2_aut 1 1 (by decide),
    hQ8_aut 0 0, hQ8_aut 1 0, hQ8_aut 0 1, hQ8_aut 1 1, htop_aut, hcardG]
  norm_num

end GaussGroupF
