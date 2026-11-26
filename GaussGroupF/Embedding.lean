import GaussGroupF.Core
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The Fundamental Embedding Identity & Generalized Abelian `p`-Group Formulas

This module establishes:
1. **`sum_card_addAut_iso_eq_card_inj` & `sum_card_mulAut_iso_eq_card_inj`** (Fundamental Embedding Identity):
   For any finite groups `H` and `G`,
     `∑_{K ≤ G, K ≅ H} |Aut(K)| = |Inj(H, G)|`.
2. **`f_zmod_pow_mul_zmod_pow`** (Theorem A — all rank-2 abelian `p`-groups):
   For every prime `p` and integers `1 ≤ b ≤ a`,
     `f(ℤ/p^aℤ × ℤ/p^bℤ) = 1 + p(p^{2b} - 1)/(p + 1) - (p - 1)(p^{4b} - 1) / ((p^4 - 1) p^{a+b-1})`,
   and **`accPt_rank2_in_ImF`**: `1 + p(p^{2b} - 1)/(p + 1) ∈ Im(f)'`.
3. **`f_zmod_pow_mul_elem_ab`** (Theorem B — arbitrary rank `ℤ/p^kℤ × (ℤ/pℤ)^r`):
   For every prime `p` and integers `k ≥ 1`, `r ≥ 1`,
     `f(ℤ/p^kℤ × (ℤ/pℤ)^r) = 1 + (1 - 1 / p^{k+r}) * ∑_{s=1}^r ∏_{j=1}^s (p^{r+1} - p^j)`,
   and **`accPt_elem_ab_in_ImF`**: `1 + ∑_{s=1}^r ∏_{j=1}^s (p^{r+1} - p^j) ∈ Im(f)'`.
-/

open scoped BigOperators DirectSum
open Classical

namespace GaussGroupF

local instance finiteSubgroup' (G : Type*) [Group G] [Fintype G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

local instance finiteAddSubgroup' (A : Type*) [AddGroup A] [Fintype A] : Finite (AddSubgroup A) :=
  Finite.of_injective (fun H : AddSubgroup A => (H : Set A)) SetLike.coe_injective

noncomputable local instance fintypeSubgroup' (G : Type*) [Group G] [Fintype G] :
    Fintype (Subgroup G) := Fintype.ofFinite _

noncomputable local instance fintypeAddSubgroup' (A : Type*) [AddGroup A] [Fintype A] :
    Fintype (AddSubgroup A) := Fintype.ofFinite _

/-! ### Section 1: The Fundamental Embedding Identity -/

/-- Additive Fundamental Embedding Identity: for any finite additive groups `H` and `A`,
    `∑_{K ≤ A, K ≅ H} |Aut(K)| = |Inj(H, A)|`. -/
theorem sum_card_addAut_iso_eq_card_inj (H A : Type*) [AddGroup H] [AddGroup A]
    [Fintype H] [Fintype A] :
    ∑ K ∈ Finset.univ.filter (fun K : AddSubgroup A => Nonempty (H ≃+ K)),
        Nat.card (AddAut K) =
      Nat.card {φ : H →+ A // Function.Injective φ} := by
  let Inj := {φ : H →+ A // Function.Injective φ}
  haveI : Finite (H →+ A) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Finite Inj := Subtype.finite
  haveI : Fintype Inj := Fintype.ofFinite Inj
  rw [Nat.card_eq_fintype_card]
  have hpart :
      (Finset.univ : Finset Inj).card =
        ∑ K : AddSubgroup A,
          (Finset.univ.filter (fun φ : Inj => φ.1.range = K)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun φ : Inj => φ.1.range)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun K : AddSubgroup A => Nonempty (H ≃+ K))]
  have hzero :
      ∑ K ∈ Finset.univ.filter (fun K : AddSubgroup A => ¬ Nonempty (H ≃+ K)),
        (Finset.univ.filter (fun φ : Inj => φ.1.range = K)).card = 0 := by
    refine Finset.sum_eq_zero (fun K hK => ?_)
    rw [Finset.mem_filter] at hK
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨φ, hφ⟩ _ hEq
    apply hK.2
    have e1 : H ≃+ φ.range :=
      AddEquiv.ofBijective φ.rangeRestrict
        ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact ⟨e1.trans (AddEquiv.addSubgroupCongr hEq)⟩
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl (fun K hK => ?_)
  rw [Finset.mem_filter] at hK
  obtain ⟨e⟩ := hK.2
  let fib := {φ : Inj // φ.1.range = K}
  have heq : AddAut K ≃ fib :=
    { toFun := fun ψ =>
        let φ : H →+ A := K.subtype.comp (ψ.toAddMonoidHom.comp e.toAddMonoidHom)
        have hφ : Function.Injective φ := K.subtype_injective.comp (ψ.injective.comp e.injective)
        ⟨⟨φ, hφ⟩, by
          ext a
          simp only [AddMonoidHom.mem_range, φ, AddMonoidHom.coe_comp, Function.comp_apply,
            AddSubgroup.coe_subtype]
          constructor
          · rintro ⟨x, rfl⟩; exact (ψ (e x)).2
          · intro ha
            refine ⟨e.symm (ψ.symm ⟨a, ha⟩), ?_⟩
            simp⟩
      invFun := fun ⟨⟨φ, hφ⟩, hEq⟩ =>
        let eφ : H ≃+ K :=
          (AddEquiv.ofBijective φ.rangeRestrict
            ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).trans
            (AddEquiv.addSubgroupCongr hEq)
        e.symm.trans eφ
      left_inv := fun ψ => by
        ext ⟨k, hk⟩
        change (ψ (e (e.symm ⟨k, hk⟩)) : A) = (ψ ⟨k, hk⟩ : A)
        simp
      right_inv := fun ⟨⟨φ, hφ⟩, hEq⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        change φ (e.symm (e x)) = φ x
        simp }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Multiplicative Fundamental Embedding Identity: for any finite groups `H` and `G`,
    `∑_{K ≤ G, K ≅ H} |Aut(K)| = |Inj(H, G)|`. -/
theorem sum_card_mulAut_iso_eq_card_inj (H G : Type*) [Group H] [Group G]
    [Fintype H] [Fintype G] :
    ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => Nonempty (H ≃* K)),
        Nat.card (MulAut K) =
      Nat.card {φ : H →* G // Function.Injective φ} := by
  let Inj := {φ : H →* G // Function.Injective φ}
  haveI : Finite (H →* G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Finite Inj := Subtype.finite
  haveI : Fintype Inj := Fintype.ofFinite Inj
  rw [Nat.card_eq_fintype_card]
  have hpart :
      (Finset.univ : Finset Inj).card =
        ∑ K : Subgroup G,
          (Finset.univ.filter (fun φ : Inj => φ.1.range = K)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun φ : Inj => φ.1.range)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun K : Subgroup G => Nonempty (H ≃* K))]
  have hzero :
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => ¬ Nonempty (H ≃* K)),
        (Finset.univ.filter (fun φ : Inj => φ.1.range = K)).card = 0 := by
    refine Finset.sum_eq_zero (fun K hK => ?_)
    rw [Finset.mem_filter] at hK
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨φ, hφ⟩ _ hEq
    apply hK.2
    have e1 : H ≃* φ.range :=
      MulEquiv.ofBijective φ.rangeRestrict
        ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact ⟨e1.trans (MulEquiv.subgroupCongr hEq)⟩
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl (fun K hK => ?_)
  rw [Finset.mem_filter] at hK
  obtain ⟨e⟩ := hK.2
  let fib := {φ : Inj // φ.1.range = K}
  have heq : MulAut K ≃ fib :=
    { toFun := fun ψ =>
        let φ : H →* G := K.subtype.comp (ψ.toMonoidHom.comp e.toMonoidHom)
        have hφ : Function.Injective φ := K.subtype_injective.comp (ψ.injective.comp e.injective)
        ⟨⟨φ, hφ⟩, by
          ext g
          simp only [MonoidHom.mem_range, φ, MonoidHom.coe_comp, Function.comp_apply,
            Subgroup.coe_subtype]
          constructor
          · rintro ⟨x, rfl⟩; exact (ψ (e x)).2
          · intro hg
            refine ⟨e.symm (ψ.symm ⟨g, hg⟩), ?_⟩
            simp⟩
      invFun := fun ⟨⟨φ, hφ⟩, hEq⟩ =>
        let eφ : H ≃* K :=
          (MulEquiv.ofBijective φ.rangeRestrict
            ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).trans
            (MulEquiv.subgroupCongr hEq)
        e.symm.trans eφ
      left_inv := fun ψ => by
        ext ⟨k, hk⟩
        change (ψ (e (e.symm ⟨k, hk⟩)) : G) = (ψ ⟨k, hk⟩ : G)
        simp
      right_inv := fun ⟨⟨φ, hφ⟩, hEq⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        change φ (e.symm (e x)) = φ x
        simp }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Section 2: `p`-Torsion & Cyclic Helpers -/

/-- The `m`-torsion subgroup `A[m] = {x ∈ A | m • x = 0}` of an `AddCommGroup A`. -/
def torsionSubgroup (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x : A | m • x = 0}
  add_mem' := fun hx hy => by simp only [Set.mem_setOf_eq, smul_add] at hx hy ⊢; rw [hx, hy, add_zero]
  zero_mem' := by simp
  neg_mem' := fun hx => by simp only [Set.mem_setOf_eq, smul_neg] at hx ⊢; rw [hx, neg_zero]

@[simp]
lemma mem_torsionSubgroup {A : Type*} [AddCommGroup A] {m : ℕ} {x : A} :
    x ∈ torsionSubgroup A m ↔ m • x = 0 := Iff.rfl

/-- An additive isomorphism preserves `m`-torsion subgroup cardinality. -/
lemma natCard_torsion_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) :
    Nat.card (torsionSubgroup A m) = Nat.card (torsionSubgroup B m) := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [mem_torsionSubgroup, ← map_nsmul, hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [mem_torsionSubgroup, ← map_nsmul, hy, map_zero]⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }

/-- Cardinality of `(ZMod (p^a))[p^t]` is `p^(min t a)`. -/
lemma card_torsion_zmod_pow (p a t : ℕ) [hp : Fact p.Prime] :
    (Finset.univ.filter (fun x : ZMod (p ^ a) => (p ^ t) • x = 0)).card = p ^ min t a := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ a) := ⟨(pow_pos hp_pos a).ne'⟩
  have hmem : ∀ x : ZMod (p ^ a), (p ^ t) • x = 0 ↔ p ^ (a - min t a) ∣ x.val := by
    intro x
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
      ZMod.natCast_zmod_eq_zero_iff_dvd]
    have hsplit : p ^ a = p ^ min t a * p ^ (a - min t a) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right t a)]
    have htsplit : p ^ t = p ^ min t a * p ^ (t - min t a) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_left t a)]
    have hiff : p ^ a ∣ p ^ t * x.val ↔
        p ^ min t a * p ^ (a - min t a) ∣ p ^ min t a * (p ^ (t - min t a) * x.val) := by
      rw [← mul_assoc, ← hsplit, ← htsplit]
    rw [hiff, Nat.mul_dvd_mul_iff_left (pow_pos hp_pos (min t a))]
    by_cases hta : t ≤ a
    · have hmin : min t a = t := min_eq_left hta
      rw [hmin, Nat.sub_self, pow_zero, one_mul, ZMod.val_natCast_of_lt x.val_lt]
    · push_neg at hta
      have hmin : min t a = a := min_eq_right hta.le
      rw [hmin, Nat.sub_self, pow_zero]
      simp only [one_dvd]
  have heq : Finset.univ.filter (fun x : ZMod (p ^ a) => (p ^ t) • x = 0) =
      (Finset.range (p ^ min t a)).image (fun q => ((q * p ^ (a - min t a) : ℕ) : ZMod (p ^ a))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
      hmem]
    constructor
    · rintro ⟨q, hq⟩
      have hlt : q < p ^ min t a := by
        have hxl : x.val < p ^ a := x.val_lt
        have hsplit : p ^ a = p ^ (a - min t a) * p ^ min t a := by
          rw [← pow_add, Nat.sub_add_cancel (min_le_right t a)]
        rw [hq, hsplit] at hxl
        exact lt_of_mul_lt_mul_left hxl (Nat.zero_le _)
      refine ⟨q, hlt, ?_⟩
      rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
    · rintro ⟨q, hq, rfl⟩
      have hprod_lt : q * p ^ (a - min t a) < p ^ a := by
        have hsplit : p ^ a = p ^ min t a * p ^ (a - min t a) := by
          rw [← pow_add, Nat.add_sub_of_le (min_le_right t a)]
        rw [hsplit]
        exact Nat.mul_lt_mul_of_pos_right hq (pow_pos hp_pos _)
      rw [ZMod.val_natCast_of_lt hprod_lt]
      exact dvd_mul_left _ _
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ hq₁ q₂ hq₂ hEq
  simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
  have hsplit : p ^ a = p ^ min t a * p ^ (a - min t a) := by
    rw [← pow_add, Nat.add_sub_of_le (min_le_right t a)]
  have hlt1 : q₁ * p ^ (a - min t a) < p ^ a := by
    rw [hsplit]; exact Nat.mul_lt_mul_of_pos_right hq₁ (pow_pos hp_pos _)
  have hlt2 : q₂ * p ^ (a - min t a) < p ^ a := by
    rw [hsplit]; exact Nat.mul_lt_mul_of_pos_right hq₂ (pow_pos hp_pos _)
  have hval := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos _) hval

/-- Cardinality of `(ZMod (p^a) × ZMod (p^b))[p^t]` is `p^(min t a + min t b)`. -/
lemma card_torsion_zmod_pow_prod (p a b t : ℕ) [hp : Fact p.Prime] :
    (Finset.univ.filter (fun x : ZMod (p ^ a) × ZMod (p ^ b) => (p ^ t) • x = 0)).card =
      p ^ (min t a + min t b) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ a) := ⟨(pow_pos hp_pos a).ne'⟩
  haveI : NeZero (p ^ b) := ⟨(pow_pos hp_pos b).ne'⟩
  have hprod :
      Finset.univ.filter (fun x : ZMod (p ^ a) × ZMod (p ^ b) => (p ^ t) • x = 0) =
        (Finset.univ.filter (fun x : ZMod (p ^ a) => (p ^ t) • x = 0)) ×ˢ
        (Finset.univ.filter (fun y : ZMod (p ^ b) => (p ^ t) • y = 0)) := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  rw [hprod, Finset.card_product, card_torsion_zmod_pow, card_torsion_zmod_pow, ← pow_add]

/-- Every element of a finite additive `p`-group has order dividing `p^k` if `|A| = p^k`. -/
lemma addOrderOf_eq_prime_pow {A : Type*} [AddGroup A] [Fintype A] {p n : ℕ} [hp : Fact p.Prime]
    (hcard : Fintype.card A = p ^ n) (x : A) :
    ∃ c ≤ n, addOrderOf x = p ^ c := by
  have hdvd : addOrderOf x ∣ p ^ n := hcard ▸ addOrderOf_dvd_card
  exact (Nat.dvd_prime_pow hp.out).mp hdvd

/-- A finite abelian `p`-group with `|Ω₁(P)| ≤ p` is cyclic. -/
lemma isAddCyclic_of_card_omega1_le {P : Type*} [AddCommGroup P] [Fintype P] {p n : ℕ}
    [hp : Fact p.Prime] (hcard : Fintype.card P = p ^ n)
    (hω : Nat.card (torsionSubgroup P p) ≤ p) :
    IsAddCyclic P := by
  have hp_pos : 0 < p := hp.out.pos
  have hex : ∃ g : P, ∀ x : P, addOrderOf x ≤ addOrderOf g :=
    Finite.exists_max addOrderOf
  obtain ⟨g, hg⟩ := hex
  obtain ⟨k, _, hgk⟩ := addOrderOf_eq_prime_pow hcard g
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun x => ⟨0, ?_⟩⟩
    have hxle : addOrderOf x ≤ 1 := by simpa [hgk] using hg x
    have hxpos : 0 < addOrderOf x := (isOfFinAddOrder_of_finite x).addOrderOf_pos
    have hx1 : addOrderOf x = 1 := by omega
    dsimp only
    rw [zero_zsmul]
    exact (AddMonoid.addOrderOf_eq_one_iff.mp hx1).symm
  · let w : P := (p ^ (k - 1)) • g
    have hw_ne : w ≠ 0 := by
      intro h0
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hgk] at hdvd
      have hle := Nat.le_of_dvd (pow_pos hp_pos (k - 1)) hdvd
      have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    have hw_p : p • w = 0 := by
      change p • ((p ^ (k - 1)) • g) = 0
      rw [← mul_nsmul', mul_comm, ← pow_succ, Nat.sub_add_cancel hk, ← hgk,
        addOrderOf_nsmul_eq_zero]
    have hω_eq : ∀ z : P, p • z = 0 → z ∈ AddSubgroup.zmultiples w := by
      have hle_sub : AddSubgroup.zmultiples w ≤ torsionSubgroup P p := by
        intro z hz
        rw [AddSubgroup.mem_zmultiples_iff] at hz
        obtain ⟨m, rfl⟩ := hz
        change p • (m • w) = 0
        rw [smul_comm, hw_p, smul_zero]
      have hord_w : addOrderOf w = p := by
        have hdvd : addOrderOf w ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hw_p
        rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hw_ne
        · exact hp'
      have hcard_zw : Nat.card (AddSubgroup.zmultiples w) = p := by
        rw [Nat.card_zmultiples, hord_w]
      have heq_sub : AddSubgroup.zmultiples w = torsionSubgroup P p :=
        AddSubgroup.eq_of_le_of_card_ge hle_sub (by rw [hcard_zw]; exact hω)
      intro z hz
      exact heq_sub.symm ▸ hz
    have hgen : ∀ m : ℕ, m ≤ k → ∀ x : P, (p ^ m) • x = 0 → x ∈ AddSubgroup.zmultiples g := by
      intro m
      induction m with
      | zero =>
        intro _ x hx
        rw [pow_zero, one_nsmul] at hx
        subst hx
        exact AddSubgroup.zero_mem _
      | succ m ih =>
        intro hmk x hx
        have hpx : p • ((p ^ m) • x) = 0 := by
          rw [← mul_nsmul', mul_comm, ← pow_succ]; exact hx
        have hmem := hω_eq ((p ^ m) • x) hpx
        rw [AddSubgroup.mem_zmultiples_iff] at hmem
        obtain ⟨t, ht⟩ := hmem
        let y : P := x - (t * ((p ^ (k - 1 - m) : ℕ) : ℤ)) • g
        have hpy : (p ^ m) • y = 0 := by
          simp only [y, smul_sub]
          have h1 : (p ^ m : ℕ) • ((t * ((p ^ (k - 1 - m) : ℕ) : ℤ)) • g) = t • w := by
            have hcast1 : (p ^ m : ℕ) • ((t * ((p ^ (k - 1 - m) : ℕ) : ℤ)) • g) =
                ((p ^ m : ℕ) : ℤ) • ((t * ((p ^ (k - 1 - m) : ℕ) : ℤ)) • g) :=
              (natCast_zsmul _ _).symm
            rw [hcast1, ← mul_zsmul]
            have hexp : ((p ^ m : ℕ) : ℤ) * (t * ((p ^ (k - 1 - m) : ℕ) : ℤ)) =
                t * ((p ^ (k - 1) : ℕ) : ℤ) := by
              have hnat : p ^ m * p ^ (k - 1 - m) = p ^ (k - 1) := by
                rw [← pow_add, show m + (k - 1 - m) = k - 1 by omega]
              have hint : ((p ^ m : ℕ) : ℤ) * ((p ^ (k - 1 - m) : ℕ) : ℤ) =
                  ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
              linear_combination t * hint
            rw [hexp, mul_zsmul, natCast_zsmul]
          rw [h1, ht, sub_self]
        have hy_mem : y ∈ AddSubgroup.zmultiples g := ih (by omega) y hpy
        have hxg : x = y + (t * ((p ^ (k - 1 - m) : ℕ) : ℤ)) • g := by simp [y]
        rw [hxg]
        exact AddSubgroup.add_mem _ hy_mem (AddSubgroup.mem_zmultiples_iff.mpr ⟨_, rfl⟩)
    refine ⟨g, fun x => ?_⟩
    obtain ⟨m, _, hm⟩ := addOrderOf_eq_prime_pow hcard x
    have hmk : m ≤ k := by
      have hle := hg x
      rw [hm, hgk] at hle
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
    exact AddSubgroup.mem_zmultiples_iff.mp
      (hgen m hmk x (hm ▸ addOrderOf_nsmul_eq_zero x))

/-! ### Section 3: Theorem A — All Rank-2 Abelian `p`-Groups `ℤ/p^aℤ × ℤ/p^bℤ` -/

/-- `ZMod (p^c) × ZMod (p^d)` is noncyclic whenever `c ≥ 1` and `d ≥ 1`. -/
lemma not_isAddCyclic_zmod_pow_prod_pow (p c d : ℕ) [hp : Fact p.Prime] (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ¬ IsAddCyclic (ZMod (p ^ c) × ZMod (p ^ d)) := by
  intro ⟨g, hg⟩
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
  haveI : NeZero (p ^ d) := ⟨(pow_pos hp_pos d).ne'⟩
  have hord : (p ^ max c d) • g = 0 := by
    ext
    · simp only [Prod.smul_fst, Prod.fst_zero]
      rw [nsmul_eq_mul]
      have hdvd : p ^ c ∣ p ^ max c d := pow_dvd_pow p (le_max_left c d)
      rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
    · simp only [Prod.smul_snd, Prod.snd_zero]
      rw [nsmul_eq_mul]
      have hdvd : p ^ d ∣ p ^ max c d := pow_dvd_pow p (le_max_right c d)
      rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
  have hle : addOrderOf g ≤ p ^ max c d :=
    Nat.le_of_dvd (pow_pos hp_pos _) (addOrderOf_dvd_of_nsmul_eq_zero hord)
  have hcard : Fintype.card (ZMod (p ^ c) × ZMod (p ^ d)) = addOrderOf g := by
    have htop : AddSubgroup.zmultiples g = ⊤ := by
      ext x; simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_top, iff_true]; exact hg x
    have h1 := Nat.card_zmultiples g
    rwa [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at h1
  rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add] at hcard
  have hlt : max c d < c + d := by omega
  have hpow_lt : p ^ max c d < p ^ (c + d) := Nat.pow_lt_pow_right hp.out.one_lt hlt
  omega

/-- Uniqueness of invariant factors `(c, d)` with `1 ≤ d ≤ c` for `ZMod (p^c) × ZMod (p^d)`. -/
lemma zmod_pow_prod_iso_iff {p c₁ d₁ c₂ d₂ : ℕ} [hp : Fact p.Prime]
    (_hd₁ : 1 ≤ d₁) (hdc₁ : d₁ ≤ c₁) (_hd₂ : 1 ≤ d₂) (hdc₂ : d₂ ≤ c₂)
    (e : ZMod (p ^ c₁) × ZMod (p ^ d₁) ≃+ ZMod (p ^ c₂) × ZMod (p ^ d₂)) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ c₁) := ⟨(pow_pos hp_pos c₁).ne'⟩
  haveI : NeZero (p ^ d₁) := ⟨(pow_pos hp_pos d₁).ne'⟩
  haveI : NeZero (p ^ c₂) := ⟨(pow_pos hp_pos c₂).ne'⟩
  haveI : NeZero (p ^ d₂) := ⟨(pow_pos hp_pos d₂).ne'⟩
  have hcard : c₁ + d₁ = c₂ + d₂ := by
    have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, ZMod.card, ← pow_add] at h
    exact Nat.pow_right_injective hp.out.two_le h
  have hc1_le : c₁ ≤ c₂ := by
    have hkill : (p ^ c₂) • ((1 : ZMod (p ^ c₁)), (0 : ZMod (p ^ d₁))) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      ext
      · simp only [Prod.smul_fst, Prod.fst_zero]; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · simp only [Prod.smul_snd, Prod.snd_zero]; rw [nsmul_eq_mul]
        have hdvd : p ^ d₂ ∣ p ^ c₂ := pow_dvd_pow p hdc₂
        rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
    have hfst : ((p ^ c₂ : ℕ) : ZMod (p ^ c₁)) = 0 := by
      have := congrArg Prod.fst hkill
      simpa [nsmul_eq_mul] using this
    have hdvd : p ^ c₁ ∣ p ^ c₂ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hfst
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  have hc2_le : c₂ ≤ c₁ := by
    have hkill : (p ^ c₁) • ((1 : ZMod (p ^ c₂)), (0 : ZMod (p ^ d₂))) = 0 := by
      apply e.symm.injective
      rw [map_nsmul, map_zero]
      ext
      · simp only [Prod.smul_fst, Prod.fst_zero]; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · simp only [Prod.smul_snd, Prod.snd_zero]; rw [nsmul_eq_mul]
        have hdvd : p ^ d₁ ∣ p ^ c₁ := pow_dvd_pow p hdc₁
        rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
    have hfst : ((p ^ c₁ : ℕ) : ZMod (p ^ c₂)) = 0 := by
      have := congrArg Prod.fst hkill
      simpa [nsmul_eq_mul] using this
    have hdvd : p ^ c₂ ∣ p ^ c₁ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hfst
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  omega

/-- Every noncyclic subgroup of `ZMod (p^a) × ZMod (p^b)` (for `1 ≤ b ≤ a`) is isomorphic to
    `ZMod (p^c) × ZMod (p^d)` for some `1 ≤ d ≤ b` and `d ≤ c ≤ a`. -/
lemma noncyclic_subgroup_iso_rank2 {p a b : ℕ} [hp : Fact p.Prime] (hb : 1 ≤ b) (hba : b ≤ a)
    (H : AddSubgroup (ZMod (p ^ a) × ZMod (p ^ b))) (hnc : ¬ IsAddCyclic H) :
    ∃ c d, 1 ≤ d ∧ d ≤ b ∧ d ≤ c ∧ c ≤ a ∧
      Nonempty (ZMod (p ^ c) × ZMod (p ^ d) ≃+ H) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ a) := ⟨(pow_pos hp_pos a).ne'⟩
  haveI : NeZero (p ^ b) := ⟨(pow_pos hp_pos b).ne'⟩
  obtain ⟨ι, hι, q, hq, e, ⟨iso0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite H
  let ι' := {i : ι // e i ≠ 0}
  haveI : Fintype ι' := Subtype.fintype _
  have hpi : ∀ i : ι', q i.1 = p := by
    intro ⟨i, hi⟩
    haveI : NeZero (q i ^ e i) := ⟨(pow_pos (hq i).pos _).ne'⟩
    have hcard_H : Nat.card H ∣ p ^ (a + b) := by
      have h := AddSubgroup.card_addSubgroup_dvd_card H
      rw [Nat.card_eq_fintype_card (α := ZMod (p ^ a) × ZMod (p ^ b)), Fintype.card_prod,
        ZMod.card, ZMod.card, ← pow_add] at h
      exact h
    let inj_i : ZMod (q i ^ e i) →+ H :=
      iso0.symm.toAddMonoidHom.comp (DirectSum.of (fun j : ι => ZMod (q j ^ e j)) i)
    have hinj_i : Function.Injective inj_i :=
      iso0.symm.injective.comp (DirectSum.of_injective i)
    have h1 : q i ^ e i ∣ Nat.card H := by
      have e_rng : ZMod (q i ^ e i) ≃+ inj_i.range :=
        AddEquiv.ofBijective inj_i.rangeRestrict
          ⟨fun x y h => hinj_i (congrArg Subtype.val h), inj_i.rangeRestrict_surjective⟩
      have hd := AddSubgroup.card_addSubgroup_dvd_card inj_i.range
      rw [← Nat.card_congr e_rng.toEquiv, Nat.card_eq_fintype_card, ZMod.card] at hd
      exact hd
    have h2 : q i ∣ p ^ (a + b) := (dvd_pow_self (q i) hi).trans (h1.trans hcard_H)
    exact (Nat.prime_dvd_prime_iff_eq (hq i) hp.out).mp ((hq i).dvd_of_dvd_pow h2)
  let e_filt : (⨁ i : ι, ZMod (q i ^ e i)) ≃+ ((i : ι') → ZMod (p ^ e i.1)) :=
    (DirectSum.addEquivProd (fun i : ι => ZMod (q i ^ e i))).trans
      { toFun := fun f i =>
          (ZMod.ringEquivCongr (congrArg (· ^ e i.1) (hpi i))).toAddEquiv (f i.1)
        invFun := fun g i =>
          if h : e i = 0 then
            haveI : Subsingleton (ZMod (q i ^ e i)) := by rw [h, pow_zero]; infer_instance
            0
          else
            (ZMod.ringEquivCongr (congrArg (· ^ e i) (hpi ⟨i, h⟩))).toAddEquiv.symm (g ⟨i, h⟩)
        left_inv := fun f => by
          ext i
          by_cases h : e i = 0
          · simp only [dif_pos h]
            haveI : Subsingleton (ZMod (q i ^ e i)) := by rw [h, pow_zero]; infer_instance
            exact Subsingleton.elim _ _
          · simp only [dif_neg h, AddEquiv.symm_apply_apply]
        right_inv := fun g => by
          ext ⟨i, hi⟩
          simp only [dif_neg hi, AddEquiv.apply_symm_apply]
        map_add' := fun f₁ f₂ => by
          ext ⟨i, hi⟩
          change (ZMod.ringEquivCongr _).toAddEquiv (f₁ i + f₂ i) = _
          exact map_add _ (f₁ i) (f₂ i) }
  let iso : H ≃+ ((i : ι') → ZMod (p ^ e i.1)) := iso0.trans e_filt
  -- Compute |Ω₁(H)| = p^(card ι') and compare with |Ω₁(G)| = p^2
  have hω_pi : Nat.card (torsionSubgroup ((i : ι') → ZMod (p ^ e i.1)) p) =
      p ^ Fintype.card ι' := by
    have heq : torsionSubgroup ((i : ι') → ZMod (p ^ e i.1)) p ≃
        ((i : ι') → torsionSubgroup (ZMod (p ^ e i.1)) p) :=
      { toFun := fun ⟨f, hf⟩ i => ⟨f i, by
          change p • (f i) = 0
          have h1 : (p • f) i = (0 : (i : ι') → ZMod (p ^ e i.1)) i := congrFun hf i
          exact h1⟩
        invFun := fun g => ⟨fun i => (g i).1, by
          change p • (fun i => (g i).1) = 0
          ext i; exact (g i).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_pi]
    have hfac : ∀ i : ι', Fintype.card (torsionSubgroup (ZMod (p ^ e i.1)) p) = p := by
      intro ⟨i, hi⟩
      haveI : NeZero (p ^ e i) := ⟨(pow_pos hp_pos _).ne'⟩
      rw [Fintype.card_subtype]
      have h1 := card_torsion_zmod_pow p (e i) 1
      have hmin : min 1 (e i) = 1 := min_eq_left (Nat.one_le_iff_ne_zero.mpr hi)
      simpa [pow_one, hmin] using h1
    simp_rw [hfac, Finset.prod_const, Finset.card_univ]
  have hω_le : p ^ Fintype.card ι' ≤ p ^ 2 := by
    rw [← hω_pi, ← natCard_torsion_congr iso p]
    have hinj : Function.Injective
        (fun x : torsionSubgroup H p =>
          (⟨x.1.1, by
            rw [mem_torsionSubgroup]
            exact congrArg Subtype.val x.2⟩ :
          torsionSubgroup (ZMod (p ^ a) × ZMod (p ^ b)) p)) := by
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : torsionSubgroup (ZMod (p ^ a) × ZMod (p ^ b)) p => z.1) h))
    have hle := Nat.card_le_card_of_injective _ hinj
    have hGω : Nat.card (torsionSubgroup (ZMod (p ^ a) × ZMod (p ^ b)) p) = p ^ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h1 := card_torsion_zmod_pow_prod p a b 1
      have hma : min 1 a = 1 := min_eq_left (by omega)
      have hmb : min 1 b = 1 := min_eq_left hb
      simpa [pow_one, hma, hmb] using h1
    exact hle.trans_eq hGω
  have hcard_le2 : Fintype.card ι' ≤ 2 :=
    (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hω_le
  have hcard_gt1 : 1 < Fintype.card ι' := by
    rcases lt_or_ge 1 (Fintype.card ι') with h | hle1
    · exact h
    · exfalso
      apply hnc
      have hcard_H : ∃ n, Fintype.card H = p ^ n := by
        have hd := AddSubgroup.card_addSubgroup_dvd_card H
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
          ZMod.card, ← pow_add] at hd
        obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp.out).mp hd
        exact ⟨n, hn⟩
      obtain ⟨n, hn⟩ := hcard_H
      refine isAddCyclic_of_card_omega1_le hn ?_
      rw [natCard_torsion_congr iso p, hω_pi]
      calc p ^ Fintype.card ι' ≤ p ^ 1 := Nat.pow_le_pow_right hp_pos hle1
        _ = p := pow_one p
  have hcard_eq2 : Fintype.card ι' = 2 := by omega
  have efin : Fin 2 ≃ ι' := (Fintype.equivFinOfCardEq hcard_eq2).symm
  let e0 := e (efin 0).1
  let e1 := e (efin 1).1
  have he0_pos : 1 ≤ e0 := Nat.one_le_iff_ne_zero.mpr (efin 0).2
  have he1_pos : 1 ≤ e1 := Nat.one_le_iff_ne_zero.mpr (efin 1).2
  have h01 : ∀ i : ι', i = efin 0 ∨ i = efin 1 := by
    intro i
    have h := efin.apply_symm_apply i
    generalize h' : efin.symm i = j
    rw [h'] at h
    fin_cases j
    · left; exact h.symm
    · right; exact h.symm
  have hne01 : efin 1 ≠ efin 0 := fun h => by
    have := efin.injective h; exact absurd this (by decide)
  have hcongr_self : ∀ (m : ℕ) (h : m = m) (z : ZMod m),
      (ZMod.ringEquivCongr h).toAddEquiv z = z := fun m h z => by cases m <;> rfl
  have hiso2 : ZMod (p ^ e0) × ZMod (p ^ e1) ≃+ H :=
    ({ toFun := fun pxy i =>
         if h : i = efin 0 then
           (ZMod.ringEquivCongr (by rw [h])).toAddEquiv pxy.1
         else
           (ZMod.ringEquivCongr (by rw [(h01 i).resolve_left h])).toAddEquiv pxy.2
       invFun := fun f => (f (efin 0), f (efin 1))
       left_inv := fun pxy => by
         ext
         · change (if h : efin 0 = efin 0 then _ else _) = pxy.1
           rw [dif_pos rfl]
           exact hcongr_self (p ^ e0) _ _
         · change (if h : efin 1 = efin 0 then _ else _) = pxy.2
           rw [dif_neg hne01]
           exact hcongr_self (p ^ e1) _ _
       right_inv := fun f => by
         ext i
         rcases h01 i with rfl | rfl
         · change (if h : efin 0 = efin 0 then _ else _) = f (efin 0)
           rw [dif_pos rfl]
           exact hcongr_self (p ^ e0) _ _
         · change (if h : efin 1 = efin 0 then _ else _) = f (efin 1)
           rw [dif_neg hne01]
           exact hcongr_self (p ^ e1) _ _
       map_add' := fun p₁ p₂ => by
         ext i
         rcases h01 i with rfl | rfl
         · rw [Pi.add_apply, dif_pos rfl, dif_pos rfl, dif_pos rfl, Prod.fst_add, map_add]
         · rw [Pi.add_apply, dif_neg hne01, dif_neg hne01, dif_neg hne01, Prod.snd_add, map_add] } :
      ZMod (p ^ e0) × ZMod (p ^ e1) ≃+ ((i : ι') → ZMod (p ^ e i.1))).trans iso.symm
  have hord_cd : ∃ c d, 1 ≤ d ∧ d ≤ c ∧ Nonempty (ZMod (p ^ c) × ZMod (p ^ d) ≃+ H) := by
    by_cases hle : e1 ≤ e0
    · exact ⟨e0, e1, he1_pos, hle, ⟨hiso2⟩⟩
    · push_neg at hle
      exact ⟨e1, e0, he0_pos, hle.le, ⟨AddEquiv.prodComm.trans hiso2⟩⟩
  obtain ⟨c, d, hd1, hdc, ⟨eH⟩⟩ := hord_cd
  haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
  haveI : NeZero (p ^ d) := ⟨(pow_pos hp_pos d).ne'⟩
  have hca : c ≤ a := by
    have hkill : (p ^ a) • (eH (1, 0)).1 = 0 := by
      ext
      · change (p ^ a) • (eH (1, 0)).1.1 = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · change (p ^ a) • (eH (1, 0)).1.2 = 0
        rw [nsmul_eq_mul]
        have hdvd : p ^ b ∣ p ^ a := pow_dvd_pow p hba
        rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
    have hkillH : (p ^ a) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) = 0 := by
      apply eH.injective
      rw [map_nsmul, map_zero]
      exact Subtype.ext hkill
    have hfst : ((p ^ a : ℕ) : ZMod (p ^ c)) = 0 := by
      have := congrArg Prod.fst hkillH
      simpa [nsmul_eq_mul] using this
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
      ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hfst)
  have hdb : d ≤ b := by
    rcases le_or_gt d b with h | hgt
    · exact h
    · exfalso
      -- Show `p^b • H` contains a noncyclic subgroup `ZMod p × ZMod p`, yet embeds in `ZMod (p^a)`
      let φ : ZMod p × ZMod p →+ ZMod (p ^ a) :=
        { toFun := fun z =>
            ((p ^ b) • (eH (((p ^ (c - b - 1) * z.1.val : ℕ) : ZMod (p ^ c)),
                            ((p ^ (d - b - 1) * z.2.val : ℕ) : ZMod (p ^ d)))).1).1
          map_zero' := by
            change ((p ^ b) • (eH (((p ^ (c - b - 1) * (0 : ZMod p).val : ℕ) : ZMod (p ^ c)),
                                   ((p ^ (d - b - 1) * (0 : ZMod p).val : ℕ) : ZMod (p ^ d)))).1).1 = 0
            simp only [ZMod.val_zero, mul_zero, Nat.cast_zero]
            change ((p ^ b) • (eH 0).1).1 = 0
            rw [map_zero, ZeroMemClass.coe_zero, smul_zero]; rfl
          map_add' := fun z₁ z₂ => by
            have h1 : ∀ z : ZMod p × ZMod p,
                ((p ^ b) • (eH (((p ^ (c - b - 1) * z.1.val : ℕ) : ZMod (p ^ c)),
                                ((p ^ (d - b - 1) * z.2.val : ℕ) : ZMod (p ^ d)))).1).1 =
                (eH (((p ^ (c - 1) * z.1.val : ℕ) : ZMod (p ^ c)),
                     ((p ^ (d - 1) * z.2.val : ℕ) : ZMod (p ^ d)))).1.1 := by
              intro ⟨x, y⟩
              have hsm : (p ^ b) • (eH (((p ^ (c - b - 1) * x.val : ℕ) : ZMod (p ^ c)),
                                        ((p ^ (d - b - 1) * y.val : ℕ) : ZMod (p ^ d)))) =
                  eH (((p ^ (c - 1) * x.val : ℕ) : ZMod (p ^ c)),
                      ((p ^ (d - 1) * y.val : ℕ) : ZMod (p ^ d))) := by
                rw [← map_nsmul]
                congr 1
                ext
                · change (p ^ b) • ((p ^ (c - b - 1) * x.val : ℕ) : ZMod (p ^ c)) = _
                  rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
                    show b + (c - b - 1) = c - 1 by omega]
                · change (p ^ b) • ((p ^ (d - b - 1) * y.val : ℕ) : ZMod (p ^ d)) = _
                  rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
                    show b + (d - b - 1) = d - 1 by omega]
              exact congrArg (fun u : H => u.1.1) hsm
            rw [h1 (z₁ + z₂), h1 z₁, h1 z₂]
            have hadd_c : (((p ^ (c - 1) * (z₁.1 + z₂.1).val : ℕ) : ZMod (p ^ c))) =
                ((p ^ (c - 1) * z₁.1.val : ℕ) : ZMod (p ^ c)) +
                ((p ^ (c - 1) * z₂.1.val : ℕ) : ZMod (p ^ c)) := by
              rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
              have hmod : (z₁.1 + z₂.1).val ≡ z₁.1.val + z₂.1.val [MOD p] := by
                rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
              have hmul := nat_modEq_mul_left_mod (c := p ^ (c - 1)) hmod
              rwa [← pow_succ, show c - 1 + 1 = c by omega] at hmul
            have hadd_d : (((p ^ (d - 1) * (z₁.2 + z₂.2).val : ℕ) : ZMod (p ^ d))) =
                ((p ^ (d - 1) * z₁.2.val : ℕ) : ZMod (p ^ d)) +
                ((p ^ (d - 1) * z₂.2.val : ℕ) : ZMod (p ^ d)) := by
              rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
              have hmod : (z₁.2 + z₂.2).val ≡ z₁.2.val + z₂.2.val [MOD p] := by
                rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
              have hmul := nat_modEq_mul_left_mod (c := p ^ (d - 1)) hmod
              rwa [← pow_succ, show d - 1 + 1 = d by omega] at hmul
            have hpair : ((((p ^ (c - 1) * (z₁ + z₂).1.val : ℕ) : ZMod (p ^ c)),
                          ((p ^ (d - 1) * (z₁ + z₂).2.val : ℕ) : ZMod (p ^ d)))) =
                (((p ^ (c - 1) * z₁.1.val : ℕ) : ZMod (p ^ c)),
                 ((p ^ (d - 1) * z₁.2.val : ℕ) : ZMod (p ^ d))) +
                (((p ^ (c - 1) * z₂.1.val : ℕ) : ZMod (p ^ c)),
                 ((p ^ (d - 1) * z₂.2.val : ℕ) : ZMod (p ^ d))) := Prod.ext hadd_c hadd_d
            rw [hpair, map_add]; rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro ⟨x, y⟩ hxy
        have hsnd0 : ((p ^ b) • (eH (((p ^ (c - b - 1) * x.val : ℕ) : ZMod (p ^ c)),
                                     ((p ^ (d - b - 1) * y.val : ℕ) : ZMod (p ^ d)))).1).2 = 0 := by
          rw [Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        have hfull0 : (p ^ b) • (eH (((p ^ (c - b - 1) * x.val : ℕ) : ZMod (p ^ c)),
                                     ((p ^ (d - b - 1) * y.val : ℕ) : ZMod (p ^ d)))) = 0 :=
          Subtype.ext (Prod.ext hxy hsnd0)
        rw [← map_nsmul] at hfull0
        have harg0 := eH.injective (hfull0.trans (map_zero eH).symm)
        have hfst0 : ((p ^ (c - 1) * x.val : ℕ) : ZMod (p ^ c)) = 0 := by
          have h1 := congrArg Prod.fst harg0
          change (p ^ b) • ((p ^ (c - b - 1) * x.val : ℕ) : ZMod (p ^ c)) = 0 at h1
          rwa [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
            show b + (c - b - 1) = c - 1 by omega] at h1
        have hsnd0' : ((p ^ (d - 1) * y.val : ℕ) : ZMod (p ^ d)) = 0 := by
          have h1 := congrArg Prod.snd harg0
          change (p ^ b) • ((p ^ (d - b - 1) * y.val : ℕ) : ZMod (p ^ d)) = 0 at h1
          rwa [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
            show b + (d - b - 1) = d - 1 by omega] at h1
        have hx0 : x = 0 := by
          rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at hfst0
          have hpow : p ^ c = p ^ (c - 1) * p := by rw [← pow_succ, show c - 1 + 1 = c by omega]
          rw [hpow] at hfst0
          have hdvd := (Nat.mul_dvd_mul_iff_left (pow_pos hp_pos (c - 1))).mp hfst0
          have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt
          rw [← ZMod.natCast_zmod_val x, hval0, Nat.cast_zero]
        have hy0 : y = 0 := by
          rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at hsnd0'
          have hpow : p ^ d = p ^ (d - 1) * p := by rw [← pow_succ, show d - 1 + 1 = d by omega]
          rw [hpow] at hsnd0'
          have hdvd := (Nat.mul_dvd_mul_iff_left (pow_pos hp_pos (d - 1))).mp hsnd0'
          have hval0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd y.val_lt
          rw [← ZMod.natCast_zmod_val y, hval0, Nat.cast_zero]
        exact Prod.ext hx0 hy0
      have hcyc : IsAddCyclic (ZMod p × ZMod p) := by
        have e_rng : ZMod p × ZMod p ≃+ φ.range :=
          AddEquiv.ofBijective φ.rangeRestrict
            ⟨fun u v h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
        have hrcyc : IsAddCyclic φ.range := inferInstance
        obtain ⟨g, hg⟩ := hrcyc
        refine ⟨e_rng.symm g, fun z => ?_⟩
        obtain ⟨m, hm⟩ := hg (e_rng z)
        exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
      have e_p1 : ZMod (p ^ 1) × ZMod p ≃+ ZMod p × ZMod p :=
        (ZMod.ringEquivCongr (pow_one p)).toAddEquiv.prodCongr (AddEquiv.refl _)
      apply not_isAddCyclic_zmod_pow_prod p 1 le_rfl
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨e_p1.symm g, fun z => ?_⟩
      obtain ⟨m, hm⟩ := hg (e_p1 z)
      exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
  exact ⟨c, d, hd1, hdb, hdc, hca, ⟨eH⟩⟩

/-- Exact count of injective homomorphisms `ZMod (p^c) × ZMod (p^d) ↪ ZMod (p^a) × ZMod (p^b)`
    for `1 ≤ d ≤ b`, `d ≤ c ≤ a`. -/
lemma natCard_inj_rank2 (p a b c d : ℕ) [hp : Fact p.Prime]
    (hd : 1 ≤ d) (hdb : d ≤ b) (hdc : d ≤ c) (hca : c ≤ a) :
    Nat.card {φ : ZMod (p ^ c) × ZMod (p ^ d) →+ ZMod (p ^ a) × ZMod (p ^ b) //
        Function.Injective φ} =
      (p ^ (min c a + min c b) - p ^ (min (c - 1) a + min (c - 1) b)) *
        (p ^ (2 * d - 1) * (p - 1)) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ a) := ⟨(pow_pos hp_pos a).ne'⟩
  haveI : NeZero (p ^ b) := ⟨(pow_pos hp_pos b).ne'⟩
  haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
  haveI : NeZero (p ^ d) := ⟨(pow_pos hp_pos d).ne'⟩
  let G := ZMod (p ^ a) × ZMod (p ^ b)
  let U := {u : G // (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0}
  let V (u : U) := {v : G // (p ^ d) • v = 0 ∧
      (p ^ (d - 1)) • v ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • u.1)}
  have hφ_eval : ∀ (φ : ZMod (p ^ c) × ZMod (p ^ d) →+ G) (x : ZMod (p ^ c)) (y : ZMod (p ^ d)),
      φ (x, y) = x.val • φ (1, 0) + y.val • φ (0, 1) := by
    intro φ x y
    have hxy : (x, y) = x.val • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) +
                        y.val • ((0 : ZMod (p ^ c)), (1 : ZMod (p ^ d))) := by
      ext <;> simp [ZMod.natCast_zmod_val]
    rw [hxy, map_add, map_nsmul, map_nsmul]
  have hmk_hom : ∀ (u v : G), (p ^ c) • u = 0 → (p ^ d) • v = 0 →
      ∃ φ : ZMod (p ^ c) × ZMod (p ^ d) →+ G,
        φ (1, 0) = u ∧ φ (0, 1) = v ∧
        ∀ x y, φ (x, y) = x.val • u + y.val • v := by
    intro u v hu hv
    have hadd_c : ∀ x₁ x₂ : ZMod (p ^ c), (x₁ + x₂).val • u = x₁.val • u + x₂.val • u := by
      intro x₁ x₂
      rw [← add_nsmul]
      have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD p ^ c] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      rw [Nat.ModEq] at hmod
      have hdiv : ∀ n : ℕ, n • u = (n % p ^ c) • u := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p ^ c)]
        rw [add_nsmul, mul_nsmul, hu, smul_zero, zero_add]
      rw [hdiv (x₁ + x₂).val, hmod, ← hdiv (x₁.val + x₂.val)]
    have hadd_d : ∀ y₁ y₂ : ZMod (p ^ d), (y₁ + y₂).val • v = y₁.val • v + y₂.val • v := by
      intro y₁ y₂
      rw [← add_nsmul]
      have hmod : (y₁ + y₂).val ≡ y₁.val + y₂.val [MOD p ^ d] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      rw [Nat.ModEq] at hmod
      have hdiv : ∀ n : ℕ, n • v = (n % p ^ d) • v := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p ^ d)]
        rw [add_nsmul, mul_nsmul, hv, smul_zero, zero_add]
      rw [hdiv (y₁ + y₂).val, hmod, ← hdiv (y₁.val + y₂.val)]
    refine ⟨{ toFun := fun (x, y) => x.val • u + y.val • v
              map_zero' := by simp
              map_add' := fun (x₁, y₁) (x₂, y₂) => by
                change (x₁ + x₂).val • u + (y₁ + y₂).val • v =
                  (x₁.val • u + y₁.val • v) + (x₂.val • u + y₂.val • v)
                rw [hadd_c, hadd_d]; abel }, ?_, ?_, fun _ _ => rfl⟩
    · have h1 : (1 : ZMod (p ^ c)).val = 1 :=
        ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by omega)))
      change (1 : ZMod (p ^ c)).val • u + (0 : ZMod (p ^ d)).val • v = u
      simp [h1]
    · have h1 : (1 : ZMod (p ^ d)).val = 1 :=
        ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by omega)))
      change (0 : ZMod (p ^ c)).val • u + (1 : ZMod (p ^ d)).val • v = v
      simp [h1]
  have hinj_iff : ∀ (φ : ZMod (p ^ c) × ZMod (p ^ d) →+ G),
      Function.Injective φ ↔
        ((p ^ (c - 1)) • φ (1, 0) ≠ 0 ∧
         (p ^ (d - 1)) • φ (0, 1) ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • φ (1, 0))) := by
    intro φ
    constructor
    · intro hφ
      constructor
      · intro h0
        have h1 : φ (((p ^ (c - 1) : ℕ) : ZMod (p ^ c)), (0 : ZMod (p ^ d))) = 0 := by
          have : (((p ^ (c - 1) : ℕ) : ZMod (p ^ c)), (0 : ZMod (p ^ d))) =
              (p ^ (c - 1)) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) := by ext <;> simp
          rw [this, map_nsmul, h0]
        have h2 := hφ (h1.trans (map_zero φ).symm)
        have h3 : ((p ^ (c - 1) : ℕ) : ZMod (p ^ c)) = 0 := congrArg Prod.fst h2
        have hdvd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h3
        have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
        have hlt : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        omega
      · intro hmem
        rw [AddSubgroup.mem_zmultiples_iff] at hmem
        obtain ⟨m, hm⟩ := hmem
        let z : ZMod (p ^ c) × ZMod (p ^ d) :=
          ((-m) • ((p ^ (c - 1)) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))))) +
            ((p ^ (d - 1)) • ((0 : ZMod (p ^ c)), (1 : ZMod (p ^ d))))
        have hφz : φ z = 0 := by
          simp only [z, map_add, map_zsmul, map_nsmul, neg_zsmul, map_neg, hm]
          exact neg_add_cancel _
        have hz0 := hφ (hφz.trans (map_zero φ).symm)
        have hsnd : ((p ^ (d - 1) : ℕ) : ZMod (p ^ d)) = 0 := by
          have := congrArg Prod.snd hz0
          simpa [z, nsmul_eq_mul] using this
        have hdvd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hsnd
        have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
        have hlt : p ^ (d - 1) < p ^ d := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        omega
    · rintro ⟨hu_ne, hv_not⟩
      rw [injective_iff_map_eq_zero]
      intro z hz
      by_cases hz0 : z = 0
      · exact hz0
      · exfalso
        have hz_ne : z ≠ 0 := hz0
        have hcard_dom : Fintype.card (ZMod (p ^ c) × ZMod (p ^ d)) = p ^ (c + d) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
        obtain ⟨m, _, hm⟩ := addOrderOf_eq_prime_pow hcard_dom z
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hm)) hz_ne
          · exact hpos
        let z' := (p ^ (m - 1)) • z
        have hz'_ne : z' ≠ 0 := by
          intro h0
          have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
          rw [hm] at hdvd
          have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
          have hlt : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
          omega
        have hz'_p : p • z' = 0 := by
          change p • ((p ^ (m - 1)) • z) = 0
          rw [← mul_nsmul', mul_comm, ← pow_succ, Nat.sub_add_cancel hm_pos, ← hm,
            addOrderOf_nsmul_eq_zero]
        have hφz' : φ z' = 0 := by
          change φ ((p ^ (m - 1)) • z) = 0
          rw [map_nsmul, hz, smul_zero]
        have hx_dvd : p ^ (c - 1) ∣ z'.1.val := by
          have h1 : (p : ℕ) • z'.1 = 0 := congrArg Prod.fst hz'_p
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val z'.1, ← Nat.cast_mul,
            ZMod.natCast_zmod_eq_zero_iff_dvd] at h1
          have hpow : p ^ c = p * p ^ (c - 1) := by
            rw [mul_comm, ← pow_succ, show c - 1 + 1 = c by omega]
          have h1' : p * p ^ (c - 1) ∣ p * z'.1.val := hpow ▸ h1
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1'
        have hy_dvd : p ^ (d - 1) ∣ z'.2.val := by
          have h1 : (p : ℕ) • z'.2 = 0 := congrArg Prod.snd hz'_p
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val z'.2, ← Nat.cast_mul,
            ZMod.natCast_zmod_eq_zero_iff_dvd] at h1
          have hpow : p ^ d = p * p ^ (d - 1) := by
            rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
          have h1' : p * p ^ (d - 1) ∣ p * z'.2.val := hpow ▸ h1
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1'
        obtain ⟨s, hs⟩ := hx_dvd
        obtain ⟨t, ht⟩ := hy_dvd
        have hs_lt : s < p := by
          have hlt := z'.1.val_lt
          have hpow : p ^ c = p ^ (c - 1) * p := by rw [← pow_succ, show c - 1 + 1 = c by omega]
          rw [hs, hpow] at hlt
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        have ht_lt : t < p := by
          have hlt := z'.2.val_lt
          have hpow : p ^ d = p ^ (d - 1) * p := by rw [← pow_succ, show d - 1 + 1 = d by omega]
          rw [ht, hpow] at hlt
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        rw [hφ_eval φ z'.1 z'.2, hs, ht, mul_nsmul, mul_nsmul] at hφz'
        have hpu : p • ((p ^ (c - 1)) • φ (1, 0)) = 0 := by
          rw [← mul_nsmul', mul_comm, ← pow_succ, show c - 1 + 1 = c by omega, ← map_nsmul]
          have : (p ^ c) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) = 0 := by ext <;> simp
          rw [this, map_zero]
        have hpv : p • ((p ^ (d - 1)) • φ (0, 1)) = 0 := by
          rw [← mul_nsmul', mul_comm, ← pow_succ, show d - 1 + 1 = d by omega, ← map_nsmul]
          have : (p ^ d) • ((0 : ZMod (p ^ c)), (1 : ZMod (p ^ d))) = 0 := by ext <;> simp
          rw [this, map_zero]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [zero_nsmul, add_zero] at hφz'
          have hs_pos : 0 < s := by
            rcases Nat.eq_zero_or_pos s with rfl | hpos
            · exfalso; apply hz'_ne
              ext
              · rw [← ZMod.natCast_zmod_val z'.1, hs]; simp
              · rw [← ZMod.natCast_zmod_val z'.2, ht]; simp
            · exact hpos
          have hcop : Nat.Coprime s p := (hp.out.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt hs_pos hs_lt)).symm
          have hbez : (1 : ℤ) = (s : ℤ) * Nat.gcdA s p + (p : ℤ) * Nat.gcdB s p := by
            have h := Nat.gcd_eq_gcd_ab s p; rw [hcop.gcd_eq_one] at h; simpa using h
          apply hu_ne
          calc (p ^ (c - 1)) • φ (1, 0)
              = (1 : ℤ) • ((p ^ (c - 1)) • φ (1, 0)) := (one_zsmul _).symm
            _ = ((s : ℤ) * Nat.gcdA s p + (p : ℤ) * Nat.gcdB s p) • ((p ^ (c - 1)) • φ (1, 0)) := by
                rw [← hbez]
            _ = Nat.gcdA s p • (s • ((p ^ (c - 1)) • φ (1, 0))) +
                Nat.gcdB s p • (p • ((p ^ (c - 1)) • φ (1, 0))) := by
                rw [add_zsmul, mul_comm (s : ℤ), mul_zsmul, natCast_zsmul,
                  mul_comm (p : ℤ), mul_zsmul, natCast_zsmul]
            _ = 0 := by rw [hφz', hpu, smul_zero, smul_zero, add_zero]
        · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
          have hcop : Nat.Coprime t p := (hp.out.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt ht_pos ht_lt)).symm
          have hbez : (1 : ℤ) = (t : ℤ) * Nat.gcdA t p + (p : ℤ) * Nat.gcdB t p := by
            have h := Nat.gcd_eq_gcd_ab t p; rw [hcop.gcd_eq_one] at h; simpa using h
          apply hv_not
          rw [AddSubgroup.mem_zmultiples_iff]
          refine ⟨-(Nat.gcdA t p * (s : ℤ)), ?_⟩
          have htv : t • ((p ^ (d - 1)) • φ (0, 1)) = -(s • ((p ^ (c - 1)) • φ (1, 0))) :=
            eq_neg_of_add_eq_zero_right hφz'
          calc -(Nat.gcdA t p * (s : ℤ)) • ((p ^ (c - 1)) • φ (1, 0))
              = Nat.gcdA t p • (-(s • ((p ^ (c - 1)) • φ (1, 0)))) := by
                rw [neg_zsmul, mul_zsmul, natCast_zsmul, smul_neg]
            _ = Nat.gcdA t p • (t • ((p ^ (d - 1)) • φ (0, 1))) +
                Nat.gcdB t p • (p • ((p ^ (d - 1)) • φ (0, 1))) := by
                rw [htv, hpv, smul_zero, add_zero]
            _ = ((t : ℤ) * Nat.gcdA t p + (p : ℤ) * Nat.gcdB t p) • ((p ^ (d - 1)) • φ (0, 1)) := by
                rw [add_zsmul, mul_comm (t : ℤ), mul_zsmul, natCast_zsmul,
                  mul_comm (p : ℤ), mul_zsmul, natCast_zsmul]
            _ = (p ^ (d - 1)) • φ (0, 1) := by rw [← hbez, one_zsmul]
  have heq_card_inj :
      Nat.card {φ : ZMod (p ^ c) × ZMod (p ^ d) →+ G // Function.Injective φ} =
        Fintype.card ((u : U) × V u) := by
    let e_inj : {φ : ZMod (p ^ c) × ZMod (p ^ d) →+ G // Function.Injective φ} ≃ (u : U) × V u :=
      { toFun := fun ⟨φ, hφ⟩ =>
          have hpc : (p ^ c) • φ (1, 0) = 0 := by
            rw [← map_nsmul]; have : (p ^ c) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) = 0 := by ext <;> simp
            rw [this, map_zero]
          have hpd : (p ^ d) • φ (0, 1) = 0 := by
            rw [← map_nsmul]; have : (p ^ d) • ((0 : ZMod (p ^ c)), (1 : ZMod (p ^ d))) = 0 := by ext <;> simp
            rw [this, map_zero]
          ⟨⟨φ (1, 0), hpc, ((hinj_iff φ).mp hφ).1⟩,
           ⟨φ (0, 1), hpd, ((hinj_iff φ).mp hφ).2⟩⟩
        invFun := fun ⟨u, v⟩ =>
          let φ := Classical.choose (hmk_hom u.1 v.1 u.2.1 v.2.1)
          have hspec := Classical.choose_spec (hmk_hom u.1 v.1 u.2.1 v.2.1)
          ⟨φ, (hinj_iff φ).mpr ⟨hspec.1.symm ▸ u.2.2, hspec.1.symm ▸ hspec.2.1.symm ▸ v.2.2⟩⟩
        left_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext
          ext ⟨x, y⟩
          · have hspec := Classical.choose_spec (hmk_hom (φ (1, 0)) (φ (0, 1))
              (by rw [← map_nsmul]; have : (p ^ c) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) = 0 := by ext <;> simp
                  rw [this, map_zero])
              (by rw [← map_nsmul]; have : (p ^ d) • ((0 : ZMod (p ^ c)), (1 : ZMod (p ^ d))) = 0 := by ext <;> simp
                  rw [this, map_zero]))
            exact congrArg Prod.fst ((hspec.2.2 x y).trans (hφ_eval φ x y).symm)
          · have hspec := Classical.choose_spec (hmk_hom (φ (1, 0)) (φ (0, 1))
              (by rw [← map_nsmul]; have : (p ^ c) • ((1 : ZMod (p ^ c)), (0 : ZMod (p ^ d))) = 0 := by ext <;> simp
                  rw [this, map_zero])
              (by rw [← map_nsmul]; have : (p ^ d) • ((0 : ZMod (p ^ c)), (1 : ZMod (p ^ d))) = 0 := by ext <;> simp
                  rw [this, map_zero]))
            exact congrArg Prod.snd ((hspec.2.2 x y).trans (hφ_eval φ x y).symm)
        right_inv := fun ⟨u, v⟩ => by
          dsimp only
          have hspec := Classical.choose_spec (hmk_hom u.1 v.1 u.2.1 v.2.1)
          refine Sigma.ext (Subtype.ext hspec.1) ?_
          exact (Subtype.heq_iff_coe_eq (fun g => by dsimp only; rw [hspec.1])).mpr hspec.2.1 }
    rw [Nat.card_congr e_inj, Nat.card_eq_fintype_card]
  rw [heq_card_inj, Fintype.card_sigma]
  have hcard_V : ∀ u : U, Fintype.card (V u) = p ^ (2 * d - 1) * (p - 1) := by
    intro u
    rw [Fintype.card_subtype]
    set S_all := Finset.univ.filter (fun v : G => (p ^ d) • v = 0)
    set S_bad := Finset.univ.filter (fun v : G =>
      (p ^ d) • v = 0 ∧ (p ^ (d - 1)) • v ∈ AddSubgroup.zmultiples ((p ^ (c - 1)) • u.1))
    have hsplit : S_all.card = S_bad.card +
        (Finset.univ.filter (fun v : G =>
          (p ^ d) • v = 0 ∧ (p ^ (d - 1)) • v ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • u.1))).card := by
      have hsub : S_all = S_bad ∪ Finset.univ.filter (fun v : G =>
          (p ^ d) • v = 0 ∧ (p ^ (d - 1)) • v ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • u.1)) := by
        ext v; simp [S_all, S_bad]; tauto
      have hdisj : Disjoint S_bad (Finset.univ.filter (fun v : G =>
          (p ^ d) • v = 0 ∧ (p ^ (d - 1)) • v ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • u.1))) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2.2 h1.2
      rw [hsub, Finset.card_union_of_disjoint hdisj]
    have hS_all : S_all.card = p ^ (2 * d) := by
      have h := card_torsion_zmod_pow_prod p a b d
      have hda : min d a = d := min_eq_left (by omega)
      have hdb' : min d b = d := min_eq_left hdb
      simpa [S_all, hda, hdb', two_mul] using h
    -- Count S_bad via fiberwise sum over zmultiples ((p^(c-1)) • u.1)
    have hS_bad : S_bad.card = p ^ (2 * d - 1) := by
      let w := (p ^ (c - 1)) • u.1
      have hw_p : p • w = 0 := by
        change p • ((p ^ (c - 1)) • u.1) = 0
        rw [← mul_nsmul', mul_comm, ← pow_succ, show c - 1 + 1 = c by omega, u.2.1]
      have hord_w : addOrderOf w = p := by
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hw_p
        rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) u.2.2
        · exact hp'
      -- Map `v ↦ (p^(d-1)) • v` from `G[p^d]` to `G[p]` is surjective with kernel `G[p^(d-1)]`
      have hfib : ∀ z : G, z ∈ AddSubgroup.zmultiples w →
          (S_bad.filter (fun v : G => (p ^ (d - 1)) • v = z)).card = p ^ (2 * (d - 1)) := by
        intro z hz
        rw [AddSubgroup.mem_zmultiples_iff] at hz
        obtain ⟨m, rfl⟩ := hz
        -- Exhibit a preimage `v₀` with `(p^d) • v₀ = 0` and `(p^(d-1)) • v₀ = m • w`
        let v₀ : G := m • ((p ^ (c - d)) • u.1)
        have hv₀_d : (p ^ d) • v₀ = 0 := by
          simp only [v₀, smul_comm (p ^ d) m, ← mul_nsmul', ← pow_add,
            show d + (c - d) = c by omega, u.2.1, smul_zero]
        have hv₀_dm1 : (p ^ (d - 1)) • v₀ = m • w := by
          simp only [v₀, w, smul_comm (p ^ (d - 1)) m, ← mul_nsmul', ← pow_add,
            show d - 1 + (c - d) = c - 1 by omega]
        have heq_fib : S_bad.filter (fun v : G => (p ^ (d - 1)) • v = m • w) =
            (Finset.univ.filter (fun t : G => (p ^ (d - 1)) • t = 0)).image (fun t => v₀ + t) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S_bad]
          constructor
          · rintro ⟨⟨hvd, _⟩, hvz⟩
            refine ⟨v - v₀, ?_, add_sub_cancel v₀ v⟩
            rw [smul_sub, hvz, hv₀_dm1, sub_self]
          · rintro ⟨t, ht, rfl⟩
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [smul_add, hv₀_d, zero_add]
              have : p ^ d = p * p ^ (d - 1) := by
                rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
              rw [this, mul_nsmul', ht, smul_zero]
            · rw [smul_add, hv₀_dm1, ht, add_zero]
              exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩
            · rw [smul_add, hv₀_dm1, ht, add_zero]
        rw [heq_fib, Finset.card_image_of_injective _ (add_right_injective v₀)]
        have h := card_torsion_zmod_pow_prod p a b (d - 1)
        have h1 : min (d - 1) a = d - 1 := min_eq_left (by omega)
        have h2 : min (d - 1) b = d - 1 := min_eq_left (by omega)
        simpa [h1, h2, two_mul] using h
      let W : Finset G := Finset.univ.filter (fun z : G => z ∈ AddSubgroup.zmultiples w)
      have hW_card : W.card = p := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_zmultiples, hord_w]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v : G => (p ^ (d - 1)) • v) (t := W)
        (fun v hv => by simp only [Finset.mem_coe, S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                        simp only [Finset.mem_coe, W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv.2)]
      rw [Finset.sum_congr rfl (fun z hz => hfib z (by simp only [W, Finset.mem_filter] at hz; exact hz.2)),
        Finset.sum_const, smul_eq_mul, hW_card, ← pow_succ', show 2 * (d - 1) + 1 = 2 * d - 1 by omega]
    have hpow_split : p ^ (2 * d) = p ^ (2 * d - 1) * p := by
      rw [← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega]
    rw [hS_all, hS_bad, hpow_split] at hsplit
    have hmul_sub : p ^ (2 * d - 1) * p - p ^ (2 * d - 1) = p ^ (2 * d - 1) * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  simp_rw [hcard_V, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  -- Compute `Fintype.card U`
  rw [Fintype.card_subtype]
  set Sc := Finset.univ.filter (fun u : G => (p ^ c) • u = 0)
  set Scm1 := Finset.univ.filter (fun u : G => (p ^ (c - 1)) • u = 0)
  have hsub : Scm1 ⊆ Sc := by
    intro u hu
    simp only [Sc, Scm1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hpow : p ^ c = p * p ^ (c - 1) := by
      rw [mul_comm, ← pow_succ, show c - 1 + 1 = c by omega]
    rw [hpow, mul_nsmul', hu, smul_zero]
  have hsdiff : Finset.univ.filter (fun u : G => (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0) =
      Sc \ Scm1 := by
    ext u
    simp only [Sc, Scm1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [hsdiff, Finset.card_sdiff hsub, card_torsion_zmod_pow_prod, card_torsion_zmod_pow_prod]

/-- **Theorem A (Exact formula for all rank-2 abelian `p`-groups):**
    For every prime `p` and integers `1 ≤ b ≤ a`,
      `f(ℤ/p^aℤ × ℤ/p^bℤ) = 1 + p(p^{2b} - 1)/(p + 1) - (p - 1)(p^{4b} - 1)/((p^4 - 1) p^{a+b-1})`. -/
theorem f_zmod_pow_mul_zmod_pow (p a b : ℕ) [hp : Fact p.Prime] (hb : 1 ≤ b) (hba : b ≤ a) :
    f (Multiplicative (ZMod (p ^ a) × ZMod (p ^ b))) =
      1 + ((p * (p ^ (2 * b) - 1) : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) -
        (((p - 1) * (p ^ (4 * b) - 1) : ℕ) : ℚ) /
          (((p ^ 4 - 1 : ℕ) : ℚ) * (p ^ (a + b - 1) : ℚ)) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ a) := ⟨(pow_pos hp_pos a).ne'⟩
  haveI : NeZero (p ^ b) := ⟨(pow_pos hp_pos b).ne'⟩
  let G := ZMod (p ^ a) × ZMod (p ^ b)
  rw [f_multiplicative, S_add_eq_card_add_noncyclic]
  -- Partition noncyclic subgroups by their unique invariant factors `(c, d)` with `1 ≤ d ≤ b, d ≤ c ≤ a`
  let Pset : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 b).biUnion (fun d => (Finset.Icc d a).image (fun c => (c, d)))
  let cls (cd : ℕ × ℕ) : Finset (AddSubgroup G) :=
    Finset.univ.filter (fun H : AddSubgroup G =>
      Nonempty (ZMod (p ^ cd.1) × ZMod (p ^ cd.2) ≃+ H))
  have hpart :
      Finset.univ.filter (fun H : AddSubgroup G => ¬ IsAddCyclic H) = Pset.biUnion cls := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pset, cls,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hnc
      obtain ⟨c, d, hd1, hdb, hdc, hca, he⟩ := noncyclic_subgroup_iso_rank2 hb hba H hnc
      exact ⟨(c, d), ⟨d, ⟨hd1, hdb⟩, c, ⟨hdc, hca⟩, rfl⟩, he⟩
    · rintro ⟨⟨c, d⟩, ⟨d', ⟨hd1, _⟩, c', ⟨hdc, _⟩, hcd⟩, ⟨e⟩⟩ hcyc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd.symm
      apply not_isAddCyclic_zmod_pow_prod_pow p c d (by omega) hd1
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨e.symm g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (e x)
      refine ⟨m, ?_⟩
      have h1 : e.symm (m • g) = e.symm (e x) := congrArg e.symm hm
      simpa [map_zsmul] using h1
  have hdisj : Set.PairwiseDisjoint (Pset : Set (ℕ × ℕ)) cls := by
    intro ⟨c₁, d₁⟩ h1 ⟨c₂, d₂⟩ h2 hne
    simp only [Finset.mem_coe, Pset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at h1 h2
    obtain ⟨_, ⟨hd1, _⟩, _, ⟨hdc1, _⟩, hcd1⟩ := h1
    obtain ⟨_, ⟨hd2, _⟩, _, ⟨hdc2, _⟩, hcd2⟩ := h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd1.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcd2.symm
    change Disjoint (cls (c₁, d₁)) (cls (c₂, d₂))
    rw [Finset.disjoint_left]
    intro H hH1 hH2
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hH1 hH2
    obtain ⟨e1⟩ := hH1
    obtain ⟨e2⟩ := hH2
    obtain ⟨hc, hd⟩ := zmod_pow_prod_iso_iff hd1 hdc1 hd2 hdc2 (e1.trans e2.symm)
    exact hne (Prod.ext hc hd)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ cd ∈ Pset,
      ∑ H ∈ cls cd, Nat.card (AddAut H) =
        (p ^ (min cd.1 a + min cd.1 b) - p ^ (min (cd.1 - 1) a + min (cd.1 - 1) b)) *
          (p ^ (2 * cd.2 - 1) * (p - 1)) := by
    rintro ⟨c, d⟩ hcd
    simp only [Pset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hcd
    obtain ⟨_, ⟨hd1, hdb⟩, _, ⟨hdc, hca⟩, hEq⟩ := hcd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
    haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
    haveI : NeZero (p ^ d) := ⟨(pow_pos hp_pos d).ne'⟩
    rw [sum_card_addAut_iso_eq_card_inj, natCard_inj_rank2 p a b c d hd1 hdb hdc hca]
  rw [Finset.sum_congr rfl hterm]
  -- Evaluate the double sum over `1 ≤ d ≤ b` and `d ≤ c ≤ a`
  have hbiu_disj : Set.PairwiseDisjoint (Finset.Icc 1 b : Set ℕ)
      (fun d => (Finset.Icc d a).image (fun c => (c, d))) := by
    intro d₁ _ d₂ _ hne
    change Disjoint ((Finset.Icc d₁ a).image (fun c => (c, d₁)))
      ((Finset.Icc d₂ a).image (fun c => (c, d₂)))
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, hEq⟩ := hx2
    exact hne (congrArg Prod.snd hEq).symm
  rw [Finset.sum_biUnion hbiu_disj]
  have hinner : ∀ d ∈ Finset.Icc 1 b,
      ∑ x ∈ (Finset.Icc d a).image (fun c => (c, d)),
        (p ^ (min x.1 a + min x.1 b) - p ^ (min (x.1 - 1) a + min (x.1 - 1) b)) *
          (p ^ (2 * x.2 - 1) * (p - 1)) =
        (p ^ (a + b) - p ^ (2 * (d - 1))) * (p ^ (2 * d - 1) * (p - 1)) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.sum_image (fun c₁ _ c₂ _ h => congrArg Prod.fst h)]
    simp only
    rw [← Finset.sum_mul]
    congr 1
    -- Telescoping sum over `c ∈ Icc d a`
    have htele : ∀ m : ℕ, d ≤ m → m ≤ a →
        ∑ c ∈ Finset.Icc d m,
          (p ^ (min c a + min c b) - p ^ (min (c - 1) a + min (c - 1) b)) =
          p ^ (min m a + min m b) - p ^ (min (d - 1) a + min (d - 1) b) := by
      intro m hdm hma
      induction m, hdm using Nat.le_induction with
      | base => simp
      | succ m hdm ih =>
        have hIcc : Finset.Icc d (m + 1) = insert (m + 1) (Finset.Icc d m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc d m := by simp
        rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
        have hle1 : p ^ (min (d - 1) a + min (d - 1) b) ≤ p ^ (min m a + min m b) :=
          Nat.pow_le_pow_right hp_pos (by omega)
        have hle2 : p ^ (min m a + min m b) ≤ p ^ (min (m + 1) a + min (m + 1) b) :=
          Nat.pow_le_pow_right hp_pos (by omega)
        simp only [Nat.add_sub_cancel]
        omega
    rw [htele a (by omega) le_rfl]
    have h1 : min a a = a := min_self a
    have h2 : min a b = b := min_eq_right hba
    have h3 : min (d - 1) a = d - 1 := min_eq_left (by omega)
    have h4 : min (d - 1) b = d - 1 := min_eq_left (by omega)
    rw [h1, h2, h3, h4, two_mul]
  rw [Finset.sum_congr rfl hinner]
  -- Cast to `ℚ` and sum the two geometric series cleanly
  have hcardG : Fintype.card G = p ^ (a + b) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
  rw [hcardG]
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hp1_ne : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hp4_ge : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp_pos
  have hp2b_ge : 1 ≤ p ^ (2 * b) := Nat.one_le_pow _ p hp_pos
  have hp4b_ge : 1 ≤ p ^ (4 * b) := Nat.one_le_pow _ p hp_pos
  have hp4_ne : ((p ^ 4 - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 1 < p ^ 4 := one_lt_pow₀ hp.out.one_lt (by decide)
    exact_mod_cast (by omega : p ^ 4 - 1 ≠ 0)
  have hsum_q :
      ((∑ d ∈ Finset.Icc 1 b,
          (p ^ (a + b) - p ^ (2 * (d - 1))) * (p ^ (2 * d - 1) * (p - 1)) : ℕ) : ℚ) =
      (p : ℚ) ^ (a + b) * ((p : ℚ) * ((p : ℚ) ^ (2 * b) - 1) / ((p : ℚ) + 1)) -
        ((p : ℚ) - 1) * (p : ℚ) * ((p : ℚ) ^ (4 * b) - 1) / ((p : ℚ) ^ 4 - 1) := by
    have hcast_term : ∀ d ∈ Finset.Icc 1 b,
        (((p ^ (a + b) - p ^ (2 * (d - 1))) * (p ^ (2 * d - 1) * (p - 1)) : ℕ) : ℚ) =
        (p : ℚ) ^ (a + b) * ((p : ℚ) ^ (2 * d - 1) * ((p : ℚ) - 1)) -
          (p : ℚ) ^ (4 * d - 3) * ((p : ℚ) - 1) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hle : p ^ (2 * (d - 1)) ≤ p ^ (a + b) :=
        Nat.pow_le_pow_right hp_pos (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      have hexp : 2 * (d - 1) + (2 * d - 1) = 4 * d - 3 := by omega
      calc ((p : ℚ) ^ (a + b) - (p : ℚ) ^ (2 * (d - 1))) * ((p : ℚ) ^ (2 * d - 1) * ((p : ℚ) - 1))
          = (p : ℚ) ^ (a + b) * ((p : ℚ) ^ (2 * d - 1) * ((p : ℚ) - 1)) -
            ((p : ℚ) ^ (2 * (d - 1)) * (p : ℚ) ^ (2 * d - 1)) * ((p : ℚ) - 1) := by ring
        _ = (p : ℚ) ^ (a + b) * ((p : ℚ) ^ (2 * d - 1) * ((p : ℚ) - 1)) -
            (p : ℚ) ^ (4 * d - 3) * ((p : ℚ) - 1) := by rw [← pow_add, hexp]
    rw [Nat.cast_sum, Finset.sum_congr rfl hcast_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hgeom1 :
        ∑ d ∈ Finset.Icc 1 b, (p : ℚ) ^ (2 * d - 1) * ((p : ℚ) - 1) =
          (p : ℚ) * ((p : ℚ) ^ (2 * b) - 1) / ((p : ℚ) + 1) := by
      have haux : ∀ m : ℕ,
          (∑ d ∈ Finset.Icc 1 m, (p : ℚ) ^ (2 * d - 1) * ((p : ℚ) - 1)) * ((p : ℚ) + 1) =
            (p : ℚ) * ((p : ℚ) ^ (2 * m) - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
          have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [hexp, show 2 * (m + 1) = 2 * m + 2 by omega]
          ring
      have hne : (p : ℚ) + 1 ≠ 0 := by linarith
      rw [eq_div_iff hne]
      exact haux b
    have hgeom2 :
        ∑ d ∈ Finset.Icc 1 b, (p : ℚ) ^ (4 * d - 3) * ((p : ℚ) - 1) =
          ((p : ℚ) - 1) * (p : ℚ) * ((p : ℚ) ^ (4 * b) - 1) / ((p : ℚ) ^ 4 - 1) := by
      have haux : ∀ m : ℕ,
          (∑ d ∈ Finset.Icc 1 m, (p : ℚ) ^ (4 * d - 3) * ((p : ℚ) - 1)) * ((p : ℚ) ^ 4 - 1) =
            ((p : ℚ) - 1) * (p : ℚ) * ((p : ℚ) ^ (4 * m) - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
          have hexp : 4 * (m + 1) - 3 = 4 * m + 1 := by omega
          rw [hexp, show 4 * (m + 1) = 4 * m + 4 by omega]
          ring
      have hne : (p : ℚ) ^ 4 - 1 ≠ 0 := by
        have : (1 : ℚ) < (p : ℚ) ^ 4 := one_lt_pow₀ hp_gt1 (by decide)
        linarith
      rw [eq_div_iff hne]
      exact haux b
    rw [hgeom1, hgeom2]
  rw [Nat.cast_add, hsum_q]
  simp only [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_sub hp2b_ge,
    Nat.cast_sub hp4b_ge, Nat.cast_sub hp4_ge, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have hab_split : (p : ℚ) ^ (a + b) = (p : ℚ) ^ (a + b - 1) * (p : ℚ) := by
    rw [← pow_succ, show a + b - 1 + 1 = a + b by omega]
  have hp4_q_ne : (p : ℚ) ^ 4 - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) ^ 4 := one_lt_pow₀ hp_gt1 (by decide)
    linarith
  have hp1_q_ne : (p : ℚ) + 1 ≠ 0 := by linarith
  have hpow_ne : (p : ℚ) ^ (a + b - 1) ≠ 0 := pow_ne_zero _ hp_ne
  rw [hab_split]
  field_simp [hp_ne, hp1_q_ne, hp4_q_ne, hpow_ne]
  ring

/-- For every prime `p` and `b ≥ 1`, `1 + p(p^{2b} - 1)/(p + 1)` is an accumulation point of `ImF`. -/
theorem accPt_rank2_in_ImF (p b : ℕ) [hp : Fact p.Prime] (hb : 1 ≤ b) :
    AccPt (1 + ((p * (p ^ (2 * b) - 1) : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) (Filter.principal ImF) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  set L : ℝ := 1 + ((p * (p ^ (2 * b) - 1) : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)
  set C : ℝ := (((p - 1) * (p ^ (4 * b) - 1) : ℕ) : ℝ) / ((p ^ 4 - 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := by
    apply div_pos
    · have h1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
      have h2 : 0 < p ^ (4 * b) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by omega))
      exact_mod_cast Nat.mul_pos h1 h2
    · exact_mod_cast Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by decide : 4 ≠ 0))
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) (inv_lt_one_of_one_lt₀ hp_gt1)
  let a := max (k + 1) b
  have hba : b ≤ a := le_max_right _ _
  haveI : NeZero (p ^ a) := ⟨(pow_pos hp_pos a).ne'⟩
  haveI : NeZero (p ^ b) := ⟨(pow_pos hp_pos b).ne'⟩
  let x : ℝ := (f (Multiplicative (ZMod (p ^ a) × ZMod (p ^ b))) : ℝ)
  have hx_mem : x ∈ ImF :=
    ⟨Multiplicative (ZMod (p ^ a) × ZMod (p ^ b)), inferInstance, inferInstance, rfl⟩
  have hx_eq : x = L - C / (p : ℝ) ^ (a + b - 1) := by
    simp only [x, f_zmod_pow_mul_zmod_pow p a b hb hba, L, C]
    push_cast
    rw [div_div]
  have hdiff_pos : 0 < C / (p : ℝ) ^ (a + b - 1) :=
    div_pos hC_pos (pow_pos (by exact_mod_cast hp_pos) _)
  have hx_ne : x ≠ L := by rw [hx_eq]; linarith
  have hdist : dist x L < ε := by
    rw [Real.dist_eq, hx_eq]
    have : L - C / (p : ℝ) ^ (a + b - 1) - L = -(C / (p : ℝ) ^ (a + b - 1)) := by ring
    rw [this, abs_neg, abs_of_pos hdiff_pos]
    have hk_le : k ≤ a + b - 1 := by omega
    have hpow_le : (p : ℝ) ^ k ≤ (p : ℝ) ^ (a + b - 1) := pow_le_pow_right₀ hp_gt1.le hk_le
    have hinv : ((p : ℝ) ^ (a + b - 1))⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (pow_pos (by exact_mod_cast hp_pos) k) hpow_le
    rw [div_eq_mul_inv]
    calc C * ((p : ℝ) ^ (a + b - 1))⁻¹
        ≤ C * ((p : ℝ) ^ k)⁻¹ := mul_le_mul_of_nonneg_left hinv hC_pos.le
      _ = C * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hk hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact ⟨x, hball hdist, hx_ne, hx_mem⟩

/-! ### Section 4: Theorem B — Arbitrary Rank `ℤ/p^kℤ × (ℤ/pℤ)^r` -/

/-- `ZMod (p^c) × (Fin s → ZMod p)` is noncyclic whenever `c ≥ 1` and `s ≥ 1`. -/
lemma not_isAddCyclic_zmod_pow_mul_elem (p c s : ℕ) [hp : Fact p.Prime] (hc : 1 ≤ c) (hs : 1 ≤ s) :
    ¬ IsAddCyclic (ZMod (p ^ c) × (Fin s → ZMod p)) := by
  intro ⟨g, hg⟩
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
  have hord : (p ^ c) • g = 0 := by
    ext
    · simp only [Prod.smul_fst, Prod.fst_zero]; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · simp only [Prod.smul_snd, Prod.snd_zero, Pi.smul_apply, Pi.zero_apply]; rw [nsmul_eq_mul]
      have hdvd : p ∣ p ^ c := dvd_pow_self p (by omega)
      rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
  have hle : addOrderOf g ≤ p ^ c :=
    Nat.le_of_dvd (pow_pos hp_pos c) (addOrderOf_dvd_of_nsmul_eq_zero hord)
  have hcard : Fintype.card (ZMod (p ^ c) × (Fin s → ZMod p)) = addOrderOf g := by
    have htop : AddSubgroup.zmultiples g = ⊤ := by
      ext x; simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_top, iff_true]; exact hg x
    have h1 := Nat.card_zmultiples g
    rwa [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at h1
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, ← pow_add] at hcard
  have hlt : p ^ c < p ^ (c + s) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  omega

/-- Uniqueness of `(c, s)` for `ZMod (p^c) × (Fin s → ZMod p)` (`c ≥ 1, s ≥ 1`). -/
lemma zmod_pow_mul_elem_iso_iff {p c₁ s₁ c₂ s₂ : ℕ} [hp : Fact p.Prime]
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (e : ZMod (p ^ c₁) × (Fin s₁ → ZMod p) ≃+ ZMod (p ^ c₂) × (Fin s₂ → ZMod p)) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ c₁) := ⟨(pow_pos hp_pos c₁).ne'⟩
  haveI : NeZero (p ^ c₂) := ⟨(pow_pos hp_pos c₂).ne'⟩
  have hcard : c₁ + s₁ = c₂ + s₂ := by
    have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    exact Nat.pow_right_injective hp.out.two_le h
  have hω : ∀ (c s : ℕ), 1 ≤ c →
      Nat.card (torsionSubgroup (ZMod (p ^ c) × (Fin s → ZMod p)) p) = p ^ (s + 1) := by
    intro c s hc
    haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hprod :
        Finset.univ.filter (fun x : ZMod (p ^ c) × (Fin s → ZMod p) => p • x = 0) =
          (Finset.univ.filter (fun x : ZMod (p ^ c) => p • x = 0)) ×ˢ Finset.univ := by
      ext ⟨x, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
        Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
      constructor
      · exact fun h => h.1
      · intro hx
        refine ⟨hx, ?_⟩
        ext i; simp only [Pi.smul_apply, Pi.zero_apply]; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    simp only [mem_torsionSubgroup]
    rw [hprod, Finset.card_product]
    have h1 := card_torsion_zmod_pow p c 1
    have hmin : min 1 c = 1 := min_eq_left hc
    rw [pow_one, hmin, pow_one] at h1
    rw [h1, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ']
  have hs_eq : s₁ + 1 = s₂ + 1 := by
    have h := natCard_torsion_congr e p
    rw [hω c₁ s₁ hc₁, hω c₂ s₂ hc₂] at h
    exact Nat.pow_right_injective hp.out.two_le h
  omega

/-- Every noncyclic subgroup of `ZMod (p^k) × (Fin r → ZMod p)` is isomorphic to
    `ZMod (p^c) × (Fin s → ZMod p)` for some `1 ≤ c ≤ k` and `1 ≤ s ≤ r`. -/
lemma noncyclic_subgroup_iso_elem_ab {p k r : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (H : AddSubgroup (ZMod (p ^ k) × (Fin r → ZMod p))) (hnc : ¬ IsAddCyclic H) :
    ∃ c s, 1 ≤ c ∧ c ≤ k ∧ 1 ≤ s ∧ s ≤ r ∧
      Nonempty (ZMod (p ^ c) × (Fin s → ZMod p) ≃+ H) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  let G := ZMod (p ^ k) × (Fin r → ZMod p)
  let π₁ : H →+ ZMod (p ^ k) := (AddMonoidHom.fst (ZMod (p ^ k)) (Fin r → ZMod p)).comp H.subtype
  let K : AddSubgroup H := π₁.ker
  -- View `K` as an `𝔽_p`-subspace of `Fin r → ZMod p`
  let W : Submodule (ZMod p) (Fin r → ZMod p) :=
    { carrier := {v : Fin r → ZMod p | ((0 : ZMod (p ^ k)), v) ∈ H}
      add_mem' := fun {v₁ v₂} h1 h2 => by simpa using H.add_mem h1 h2
      zero_mem' := H.zero_mem
      smul_mem' := fun a v hv => by
        change ((0 : ZMod (p ^ k)), a • v) ∈ H
        have h1 : ((0 : ZMod (p ^ k)), a • v) = a.val • ((0 : ZMod (p ^ k)), v) := by
          ext
          · simp
          · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
            rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [h1]; exact H.nsmul_mem hv a.val }
  obtain ⟨s0, hs0_le, ⟨eK⟩⟩ : ∃ s0 ≤ r, Nonempty ((Fin s0 → ZMod p) ≃+ K) := by
    let s0 := Module.finrank (ZMod p) W
    have hs0_le : s0 ≤ r := by
      have h1 := Submodule.finrank_le W
      simpa [Module.finrank_fin_fun] using h1
    let eW : W ≃ₗ[ZMod p] (Fin s0 → ZMod p) := (Module.finBasis (ZMod p) W).equivFun
    refine ⟨s0, hs0_le, ⟨{
      toFun := fun v => ⟨⟨(0, (eW.symm v).1), (eW.symm v).2⟩, rfl⟩
      invFun := fun ⟨⟨⟨x, v⟩, hxv⟩, hkx⟩ =>
        have hx0 : x = 0 := hkx
        have hvW : v ∈ W := by change ((0 : ZMod (p ^ k)), v) ∈ H; rwa [← hx0]
        eW ⟨v, hvW⟩
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨⟨x, v⟩, hxv⟩, hkx⟩ => by
        have hx0 : x = 0 := hkx
        subst hx0
        simp
      map_add' := fun v₁ v₂ => by
        apply Subtype.ext; apply Subtype.ext; ext
        · simp
        · change (eW.symm (v₁ + v₂)).1 _ = (eW.symm v₁).1 _ + (eW.symm v₂).1 _
          rw [map_add]; rfl }⟩⟩
  -- Classify `π₁.range ≤ ZMod (p^k)`
  obtain ⟨c0, hc0k, hrange⟩ := addSubgroup_zmod_prime_pow p k π₁.range
  rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
  · -- `π₁ = 0`, so `H ≃+ W ≃+ (Fin s0 → ZMod p)`; noncyclicity forces `s0 ≥ 2`
    have hπ0 : ∀ h : H, h.1.1 = 0 := by
      intro h
      have hmem : h.1.1 ∈ π₁.range := ⟨h, rfl⟩
      rw [hrange, Nat.sub_zero, AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨m, hm⟩ := hmem
      simpa using hm.symm
    have eH0 : (Fin s0 → ZMod p) ≃+ H :=
      { toFun := fun v => (eK v).1
        invFun := fun h => eK.symm ⟨h, hπ0 h⟩
        left_inv := fun v => by simp
        right_inv := fun h => by
          change (eK (eK.symm ⟨h, hπ0 h⟩)).1 = h
          rw [AddEquiv.apply_symm_apply]
        map_add' := fun v₁ v₂ => by simp }
    have hs0_ge2 : 2 ≤ s0 := by
      rcases le_or_gt 2 s0 with h | hs0_lt
      · exact h
      · exfalso
        apply hnc
        rcases (by omega : s0 = 0 ∨ s0 = 1) with h | h
        · haveI : Subsingleton H := by
            have : Subsingleton (Fin s0 → ZMod p) := by rw [h]; infer_instance
            exact (eH0.symm.toEquiv.subsingleton_congr).mpr this
          exact ⟨0, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
        · let e1 : ZMod p ≃+ H :=
            ({ toFun := fun a _ => a
               invFun := fun f => f ⟨0, by omega⟩
               left_inv := fun _ => rfl
               right_inv := fun f => funext fun i => congrArg f (Fin.ext (by have := i.isLt; dsimp only; omega))
               map_add' := fun _ _ => rfl } : ZMod p ≃+ (Fin s0 → ZMod p)).trans eH0
          refine ⟨e1 1, fun x => ⟨((e1.symm x).val : ℤ), ?_⟩⟩
          dsimp only; rw [← map_zsmul]
          have h1 : ((e1.symm x).val : ℤ) • (1 : ZMod p) = e1.symm x := by
            simp [ZMod.natCast_zmod_val]
          rw [h1, AddEquiv.apply_symm_apply]
    refine ⟨1, s0 - 1, le_rfl, hk, by omega, by omega, ⟨?_⟩⟩
    have e_p1 : ZMod (p ^ 1) ≃+ ZMod p := (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
    have e_split : ZMod (p ^ 1) × (Fin (s0 - 1) → ZMod p) ≃+ (Fin s0 → ZMod p) :=
      { toFun := fun (a, v) i =>
          if h : i.1 = 0 then e_p1 a
          else v ⟨i.1 - 1, by omega⟩
        invFun := fun f =>
          (e_p1.symm (f ⟨0, by omega⟩), fun j => f ⟨j.1 + 1, by omega⟩)
        left_inv := fun (a, v) => by
          ext
          · simp
          · simp
        right_inv := fun f => by
          ext i
          by_cases h : i.1 = 0
          · simp only [dif_pos h, AddEquiv.apply_symm_apply]
            congr 1; exact Fin.ext h.symm
          · simp only [dif_neg h]
            congr 1; exact Fin.ext (by dsimp only; omega)
        map_add' := fun (a₁, v₁) (a₂, v₂) => by
          ext i
          by_cases h : i.1 = 0
          · simp only [Prod.fst_add, Pi.add_apply, dif_pos h, map_add]
          · simp only [Prod.snd_add, Pi.add_apply, dif_neg h] }
    exact e_split.trans eH0
  · -- `c0 ≥ 1`: pick `h₀ ∈ H` with `π₁(h₀) = p^(k - c0)`; then `p^c0 • h₀ = 0`, so `H ≃+ ZMod (p^c0) × K`!
    have hs0_ge1 : 1 ≤ s0 := by
      rcases Nat.eq_zero_or_pos s0 with hs0 | hpos
      · exfalso; apply hnc
        have hπ_inj : Function.Injective π₁ := by
          rw [← AddMonoidHom.ker_eq_bot_iff]
          ext h
          simp only [AddSubgroup.mem_bot]
          constructor
          · intro hk_mem
            haveI : Subsingleton K := by
              have : Subsingleton (Fin s0 → ZMod p) := by rw [hs0]; infer_instance
              exact eK.toEquiv.subsingleton_congr.mp this
            exact congrArg Subtype.val (Subsingleton.elim (⟨h, hk_mem⟩ : K) 0)
          · rintro rfl; exact map_zero π₁
        have e_rng : H ≃+ π₁.range :=
          AddEquiv.ofBijective π₁.rangeRestrict
            ⟨fun x y h => hπ_inj (congrArg Subtype.val h), π₁.rangeRestrict_surjective⟩
        have hcyc : IsAddCyclic π₁.range := inferInstance
        obtain ⟨g, hg⟩ := hcyc
        refine ⟨e_rng.symm g, fun x => ?_⟩
        obtain ⟨m, hm⟩ := hg (e_rng x)
        exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
      · exact hpos
    have hgen_mem : ((p ^ (k - c0) : ℕ) : ZMod (p ^ k)) ∈ π₁.range := by
      rw [hrange]; exact AddSubgroup.mem_zmultiples _
    obtain ⟨h₀, hh₀⟩ := hgen_mem
    haveI : NeZero (p ^ c0) := ⟨(pow_pos hp_pos c0).ne'⟩
    have hh₀_ord : (p ^ c0) • h₀ = 0 := by
      apply Subtype.ext; ext
      · change (p ^ c0) • (π₁ h₀) = 0
        rw [hh₀, nsmul_eq_mul, ← Nat.cast_mul, ← pow_add,
          show c0 + (k - c0) = k by omega, ZMod.natCast_self]
      · simp only [AddSubgroup.coe_nsmul, Prod.smul_snd, Pi.smul_apply, ZeroMemClass.coe_zero,
          Prod.snd_zero, Pi.zero_apply]
        rw [nsmul_eq_mul]
        have hdvd : p ∣ p ^ c0 := dvd_pow_self p (by omega)
        rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
    have hadd_c0 : ∀ x₁ x₂ : ZMod (p ^ c0), (x₁ + x₂).val • h₀ = x₁.val • h₀ + x₂.val • h₀ := by
      intro x₁ x₂
      rw [← add_nsmul]
      have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD p ^ c0] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      rw [Nat.ModEq] at hmod
      have hdiv : ∀ n : ℕ, n • h₀ = (n % p ^ c0) • h₀ := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p ^ c0)]
        rw [add_nsmul, mul_nsmul, hh₀_ord, smul_zero, zero_add]
      rw [hdiv (x₁ + x₂).val, hmod, ← hdiv (x₁.val + x₂.val)]
    have heK0 : eK 0 = (0 : K) :=
      add_eq_right.mp ((eK.map_add 0 0).symm.trans (by rw [zero_add]))
    let φ : ZMod (p ^ c0) × (Fin s0 → ZMod p) →+ H :=
      { toFun := fun (x, v) => x.val • h₀ + (eK v).1
        map_zero' := by
          change (0 : ZMod (p ^ c0)).val • h₀ + (eK 0).1 = 0
          rw [ZMod.val_zero, zero_nsmul, zero_add, heK0]; rfl
        map_add' := fun (x₁, v₁) (x₂, v₂) => by
          change (x₁ + x₂).val • h₀ + (eK (v₁ + v₂)).1 =
            (x₁.val • h₀ + (eK v₁).1) + (x₂.val • h₀ + (eK v₂).1)
          rw [hadd_c0, eK.map_add]; change _ + ((eK v₁).1 + (eK v₂).1) = _; abel }
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro ⟨x, v⟩ hxv
        have hfst : π₁ (x.val • h₀ + (eK v).1) = 0 := congrArg π₁ hxv
        rw [map_add, map_nsmul, hh₀, (eK v).2, add_zero, nsmul_eq_mul, ← Nat.cast_mul,
          ZMod.natCast_zmod_eq_zero_iff_dvd] at hfst
        have hpow : p ^ k = p ^ c0 * p ^ (k - c0) := by
          rw [← pow_add, show c0 + (k - c0) = k by omega]
        have hfst' : p ^ c0 * p ^ (k - c0) ∣ x.val * p ^ (k - c0) := hpow ▸ hfst
        have hdvd := (Nat.mul_dvd_mul_iff_right (pow_pos hp_pos (k - c0))).mp hfst'
        have hx0 : x = 0 := by
          have hv0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt
          rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
        have hv0 : v = 0 := by
          have hxv' : x.val • h₀ + (eK v).1 = 0 := hxv
          rw [hx0, ZMod.val_zero, zero_nsmul, zero_add] at hxv'
          have hk0 : eK v = (0 : K) := Subtype.ext hxv'
          exact eK.injective (hk0.trans heK0.symm)
        exact Prod.ext hx0 hv0
      · intro h
        have hmem : π₁ h ∈ AddSubgroup.zmultiples ((p ^ (k - c0) : ℕ) : ZMod (p ^ k)) :=
          hrange ▸ ⟨h, rfl⟩
        rw [AddSubgroup.mem_zmultiples_iff] at hmem
        obtain ⟨m, hm⟩ := hmem
        let x : ZMod (p ^ c0) := (m : ZMod (p ^ c0))
        have hdiff_ker : h - x.val • h₀ ∈ K := by
          change π₁ (h - x.val • h₀) = 0
          rw [map_sub, map_nsmul, hh₀, ← hm, zsmul_eq_mul, nsmul_eq_mul]
          have hzm : (x.val : ℤ) ≡ m [ZMOD (p ^ c0 : ℕ)] := by
            rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
          have hmul : (x.val : ℤ) * ((p ^ (k - c0) : ℕ) : ℤ) ≡
              m * ((p ^ (k - c0) : ℕ) : ℤ) [ZMOD (p ^ k : ℕ)] := by
            rw [Int.modEq_iff_dvd] at hzm ⊢
            have h1 := mul_dvd_mul_right hzm ((p ^ (k - c0) : ℕ) : ℤ)
            have h2 : ((p ^ c0 : ℕ) : ℤ) * ((p ^ (k - c0) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) := by
              exact_mod_cast (show p ^ c0 * p ^ (k - c0) = p ^ k by
                rw [← pow_add, show c0 + (k - c0) = k by omega])
            rw [h2] at h1
            simpa [sub_mul] using h1
          rw [← ZMod.intCast_eq_intCast_iff] at hmul
          have hcast : ((x.val : ℕ) : ZMod (p ^ k)) * ((p ^ (k - c0) : ℕ) : ZMod (p ^ k)) =
              (m : ZMod (p ^ k)) * ((p ^ (k - c0) : ℕ) : ZMod (p ^ k)) := by
            simpa [Int.cast_mul, Int.cast_natCast] using hmul
          rw [hcast, sub_self]
        refine ⟨(x, eK.symm ⟨h - x.val • h₀, hdiff_ker⟩), ?_⟩
        change x.val • h₀ + (eK (eK.symm ⟨h - x.val • h₀, hdiff_ker⟩)).1 = h
        rw [AddEquiv.apply_symm_apply]
        exact add_sub_cancel (x.val • h₀) h
    exact ⟨c0, s0, hc0_pos, hc0k, hs0_ge1, hs0_le, ⟨AddEquiv.ofBijective φ hφ_bij⟩⟩

/-- Number of `s`-tuples of vectors in `Fin (r + 1) → ZMod p` extending a fixed nonzero vector `w`
    to a linearly independent `(s + 1)`-tuple is `∏ j ∈ Icc 1 s, (p^(r+1) - p^j)`. -/
lemma card_linIndep_extensions (p r : ℕ) [hp : Fact p.Prime] (w : Fin (r + 1) → ZMod p)
    (hw : w ≠ 0) :
    ∀ s : ℕ, s ≤ r →
      (Finset.univ.filter (fun v : Fin s → (Fin (r + 1) → ZMod p) =>
        LinearIndependent (ZMod p) (Fin.cons w v))).card =
      ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j) := by
  intro s
  induction s with
  | zero =>
    intro _
    have hli : LinearIndependent (ZMod p) (Fin.cons w (Fin.elim0 : Fin 0 → (Fin (r + 1) → ZMod p))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      rw [Fin.sum_univ_one] at hg
      simp only [Fin.cons_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hw
    have huniv : Finset.univ.filter (fun v : Fin 0 → (Fin (r + 1) → ZMod p) =>
        LinearIndependent (ZMod p) (Fin.cons w v)) = Finset.univ := by
      ext v
      have hv : v = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hli
    rw [huniv, Finset.card_univ]
    simp
  | succ s ih =>
    intro hsr
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm, ← ih (by omega)]
    -- Map `v : Fin (s+1) → V` to `(v ∘ Fin.castSucc, v (Fin.last s))`
    let V := Fin (r + 1) → ZMod p
    let S_prev := Finset.univ.filter (fun v : Fin s → V => LinearIndependent (ZMod p) (Fin.cons w v))
    let S_curr := Finset.univ.filter (fun v : Fin (s + 1) → V =>
      LinearIndependent (ZMod p) (Fin.cons w v))
    have hsplit_li : ∀ (v : Fin (s + 1) → V),
        LinearIndependent (ZMod p) (Fin.cons w v) ↔
        (LinearIndependent (ZMod p) (Fin.cons w (fun i : Fin s => v i.castSucc)) ∧
         v (Fin.last s) ∉ Submodule.span (ZMod p) (Set.range (Fin.cons w (fun i : Fin s => v i.castSucc)))) := by
      intro v
      let e_fin : Fin (s + 2) ≃ Option (Fin (s + 1)) :=
        { toFun := fun i => if h : i.1 < s + 1 then some ⟨i.1, h⟩ else none
          invFun := fun o => match o with
            | some j => j.castSucc
            | none => Fin.last (s + 1)
          left_inv := fun i => by
            by_cases h : i.1 < s + 1
            · simp [dif_pos h]
            · simp only [dif_neg h]
              have hi : i.1 = s + 1 := by have := i.isLt; omega
              exact Fin.ext hi.symm
          right_inv := fun o => by
            cases o with
            | none => simp
            | some j => simp [j.isLt] }
      have hre : (Fin.cons (α := fun _ => V) w v) ∘ e_fin.symm =
          Option.elim' (v (Fin.last s)) (Fin.cons (α := fun _ => V) w (fun i : Fin s => v i.castSucc)) := by
        funext o
        cases o with
        | none =>
          change Fin.cons (α := fun _ => V) w v (Fin.last (s + 1)) = v (Fin.last s)
          rw [show Fin.last (s + 1) = (Fin.last s).succ from rfl, Fin.cons_succ]
        | some j =>
          change Fin.cons (α := fun _ => V) w v j.castSucc =
            Fin.cons (α := fun _ => V) w (fun i : Fin s => v i.castSucc) j
          refine Fin.cases ?_ ?_ j
          · simp
          · intro i
            change Fin.cons (α := fun _ => V) w v i.succ.castSucc =
              Fin.cons (α := fun _ => V) w (fun k : Fin s => v k.castSucc) i.succ
            rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      rw [← linearIndependent_equiv e_fin.symm, hre, linearIndependent_option]
      rfl
    rw [Finset.card_eq_sum_card_fiberwise (f := fun (v : Fin (s + 1) → V) => fun i : Fin s => v i.castSucc)
      (t := S_prev) (fun v hv => by
        simp only [Finset.mem_coe, S_curr, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_coe, S_prev, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((hsplit_li v).mp hv).1)]
    have hfib : ∀ v0 ∈ S_prev,
        (S_curr.filter (fun v : Fin (s + 1) → V => (fun i : Fin s => v i.castSucc) = v0)).card =
          p ^ (r + 1) - p ^ (s + 1) := by
      intro v0 hv0
      simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hv0
      let M := Submodule.span (ZMod p) (Set.range (Fin.cons w v0))
      have heq : S_curr.filter (fun v : Fin (s + 1) → V => (fun i : Fin s => v i.castSucc) = v0) =
          (Finset.univ.filter (fun x : V => x ∉ M)).image (fun x => Fin.snoc (α := fun _ => V) v0 x) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S_curr]
        constructor
        · rintro ⟨hli, rfl⟩
          refine ⟨v (Fin.last s), ((hsplit_li v).mp hli).2, ?_⟩
          exact Fin.snoc_init_self v
        · rintro ⟨x, hx, rfl⟩
          have hinit : (fun i : Fin s => Fin.snoc (α := fun _ => V) v0 x i.castSucc) = v0 := by
            ext i; simp [Fin.snoc_castSucc]
          refine ⟨(hsplit_li _).mpr ⟨?_, ?_⟩, hinit⟩
          · rwa [hinit]
          · rw [hinit, Fin.snoc_last]; exact hx
      rw [heq, Finset.card_image_of_injective _ (fun x₁ x₂ h => by
        have := congrFun h (Fin.last s); simpa [Fin.snoc_last] using this)]
      have hsub_card : (Finset.univ.filter (fun x : V => x ∈ M)).card = p ^ (s + 1) := by
        rw [← Fintype.card_subtype]
        have b : Basis (Fin (s + 1)) (ZMod p) M := Basis.span hv0
        rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have htot : (Finset.univ.filter (fun x : V => x ∈ M)).card +
          (Finset.univ.filter (fun x : V => x ∉ M)).card = Fintype.card V := by
        rw [Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_univ]
      have hV : Fintype.card V = p ^ (r + 1) := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hsub_card, hV] at htot
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Exact count of injective homomorphisms `ZMod (p^c) × (Fin s → ZMod p) ↪ ZMod (p^k) × (Fin r → ZMod p)`
    for `1 ≤ c ≤ k`, `1 ≤ s ≤ r`. -/
lemma natCard_inj_elem_ab (p k r c s : ℕ) [hp : Fact p.Prime]
    (hc : 1 ≤ c) (hck : c ≤ k) (_hs : 1 ≤ s) (hsr : s ≤ r) :
    Nat.card {φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ ZMod (p ^ k) × (Fin r → ZMod p) //
        Function.Injective φ} =
      (Finset.univ.filter (fun u : ZMod (p ^ k) × (Fin r → ZMod p) =>
        (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0)).card *
      ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
  let G := ZMod (p ^ k) × (Fin r → ZMod p)
  let V := Fin (r + 1) → ZMod p
  -- Identify `Ω₁(G)` with `V = Fin (r + 1) → ZMod p`
  let emb1 : ZMod p →+ ZMod (p ^ k) :=
    { toFun := fun a => ((p ^ (k - 1) * a.val : ℕ) : ZMod (p ^ k))
      map_zero' := by simp
      map_add' := fun a₁ a₂ => by
        rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
        have hmod : (a₁ + a₂).val ≡ a₁.val + a₂.val [MOD p] := by
          rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
        have hmul := nat_modEq_mul_left_mod (c := p ^ (k - 1)) hmod
        rwa [← pow_succ, show k - 1 + 1 = k by omega] at hmul }
  have hemb1_inj : Function.Injective emb1 := by
    intro a₁ a₂ h
    change ((p ^ (k - 1) * a₁.val : ℕ) : ZMod (p ^ k)) =
           ((p ^ (k - 1) * a₂.val : ℕ) : ZMod (p ^ k)) at h
    rw [ZMod.natCast_eq_natCast_iff] at h
    have hpow : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    have h' : p ^ (k - 1) * a₁.val ≡ p ^ (k - 1) * a₂.val [MOD p ^ (k - 1) * p] := hpow.symm ▸ h
    have hmod := nat_modEq_cancel_left (pow_pos hp_pos (k - 1)) h'
    exact ZMod.val_injective p (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt a₁.val_lt, Nat.mod_eq_of_lt a₂.val_lt] at hmod; exact hmod)
  have hemb1_p : ∀ a : ZMod p, p • emb1 a = 0 := by
    intro a
    change p • ((p ^ (k - 1) * a.val : ℕ) : ZMod (p ^ k)) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, mul_comm p, ← pow_succ,
      show k - 1 + 1 = k by omega, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hemb1_surj : ∀ x : ZMod (p ^ k), p • x = 0 → ∃ a : ZMod p, emb1 a = x := by
    intro x hx
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
      ZMod.natCast_zmod_eq_zero_iff_dvd] at hx
    have hpow : p ^ k = p * p ^ (k - 1) := by
      rw [mul_comm, ← pow_succ, show k - 1 + 1 = k by omega]
    have hx' : p * p ^ (k - 1) ∣ p * x.val := hpow ▸ hx
    obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left hp_pos).mp hx'
    have hq_lt : q < p := by
      have hxl := x.val_lt
      rw [hq, show p ^ k = p ^ (k - 1) * p by rw [← pow_succ, show k - 1 + 1 = k by omega]] at hxl
      exact lt_of_mul_lt_mul_left hxl (Nat.zero_le _)
    refine ⟨(q : ZMod p), ?_⟩
    change ((p ^ (k - 1) * (q : ZMod p).val : ℕ) : ZMod (p ^ k)) = x
    rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  let ιV : V →+ G :=
    { toFun := fun v => (emb1 (v 0), fun i : Fin r => v i.succ)
      map_zero' := by
        ext
        · change emb1 0 = 0; exact map_zero emb1
        · rfl
      map_add' := fun v₁ v₂ => by
        ext
        · change emb1 (v₁ 0 + v₂ 0) = emb1 (v₁ 0) + emb1 (v₂ 0); exact map_add emb1 _ _
        · rfl }
  have hιV_inj : Function.Injective ιV := by
    intro v₁ v₂ h
    ext i
    refine Fin.cases ?_ ?_ i
    · exact hemb1_inj (congrArg Prod.fst h)
    · intro j; exact congrFun (congrArg Prod.snd h) j
  have hιV_p : ∀ v : V, p • ιV v = 0 := by
    intro v
    ext
    · exact hemb1_p (v 0)
    · rename_i j
      change p • (v j.succ) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hιV_surj : ∀ g : G, p • g = 0 → ∃ v : V, ιV v = g := by
    intro ⟨x, y⟩ hg
    obtain ⟨a, ha⟩ := hemb1_surj x (congrArg Prod.fst hg)
    refine ⟨Fin.cons a y, ?_⟩
    ext
    · change emb1 a = x; exact ha
    · rename_i j
      change Fin.cons (α := fun _ => ZMod p) a y j.succ = y j
      simp
  have hιV_smul : ∀ (a : ZMod p) (v : V), ιV (a • v) = a.val • ιV v := by
    intro a v
    have h1 : a • v = a.val • v := by
      ext i
      change a * v i = a.val • v i
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [h1, map_nsmul]
  -- Bijection between `Inj(ZMod (p^c) × (Fin s → ZMod p), G)` and `(u : U) × {v : Fin s → V // LI (cons w v)}`
  let U := {u : G // (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0}
  have hu_w : ∀ u : U, ∃ w : V, ιV w = (p ^ (c - 1)) • u.1 := fun u =>
    hιV_surj _ (by
      rw [← mul_nsmul', mul_comm, ← pow_succ, show c - 1 + 1 = c by omega, u.2.1])
  let wOf (u : U) : V := Classical.choose (hu_w u)
  have hwOf_spec (u : U) : ιV (wOf u) = (p ^ (c - 1)) • u.1 := Classical.choose_spec (hu_w u)
  have hwOf_ne (u : U) : wOf u ≠ 0 := by
    intro h0; apply u.2.2; rw [← hwOf_spec u, h0, map_zero]
  let T (u : U) := {v : Fin s → V // LinearIndependent (ZMod p) (Fin.cons (wOf u) v)}
  have hφ_eval : ∀ (φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G)
      (x : ZMod (p ^ c)) (y : Fin s → ZMod p),
      φ (x, y) = x.val • φ (1, 0) + ∑ i : Fin s, (y i).val • φ (0, Pi.single i 1) := by
    intro φ x y
    have hxy : (x, y) = x.val • ((1 : ZMod (p ^ c)), (0 : Fin s → ZMod p)) +
        ∑ i : Fin s, (y i).val • ((0 : ZMod (p ^ c)), Pi.single i (1 : ZMod p)) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, smul_zero, Finset.sum_const_zero, add_zero]
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_zero, zero_add, Finset.sum_apply]
        rename_i j
        rw [Finset.sum_eq_single j]
        · rw [nsmul_eq_mul, Pi.single_eq_same, mul_one, ZMod.natCast_zmod_val]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hxy, map_add, map_nsmul, map_sum]
    simp_rw [map_nsmul]
  have hmk : ∀ (u : U) (v : Fin s → V),
      ∃ φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G,
        φ (1, 0) = u.1 ∧ (∀ i : Fin s, φ (0, Pi.single i 1) = ιV (v i)) ∧
        ∀ x y, φ (x, y) = x.val • u.1 + ∑ i : Fin s, (y i).val • ιV (v i) := by
    intro u v
    have hadd_c : ∀ x₁ x₂ : ZMod (p ^ c), (x₁ + x₂).val • u.1 = x₁.val • u.1 + x₂.val • u.1 := by
      intro x₁ x₂
      rw [← add_nsmul]
      have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD p ^ c] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      rw [Nat.ModEq] at hmod
      have hdiv : ∀ n : ℕ, n • u.1 = (n % p ^ c) • u.1 := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p ^ c)]
        rw [add_nsmul, mul_nsmul, u.2.1, smul_zero, zero_add]
      rw [hdiv (x₁ + x₂).val, hmod, ← hdiv (x₁.val + x₂.val)]
    have hadd_p : ∀ (i : Fin s) (a₁ a₂ : ZMod p),
        (a₁ + a₂).val • ιV (v i) = a₁.val • ιV (v i) + a₂.val • ιV (v i) := by
      intro i a₁ a₂
      rw [← hιV_smul, ← hιV_smul, ← hιV_smul, add_smul, map_add]
    refine ⟨{ toFun := fun (x, y) => x.val • u.1 + ∑ i : Fin s, (y i).val • ιV (v i)
              map_zero' := by simp
              map_add' := fun (x₁, y₁) (x₂, y₂) => by
                change (x₁ + x₂).val • u.1 + ∑ i : Fin s, (y₁ i + y₂ i).val • ιV (v i) =
                  (x₁.val • u.1 + ∑ i : Fin s, (y₁ i).val • ιV (v i)) +
                  (x₂.val • u.1 + ∑ i : Fin s, (y₂ i).val • ιV (v i))
                rw [hadd_c]
                simp_rw [hadd_p, Finset.sum_add_distrib]
                abel }, ?_, ?_, fun _ _ => rfl⟩
    · have h1 : (1 : ZMod (p ^ c)).val = 1 :=
        ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by omega)))
      change (1 : ZMod (p ^ c)).val • u.1 + ∑ i : Fin s, ((0 : Fin s → ZMod p) i).val • ιV (v i) = u.1
      simp [h1]
    · intro i
      change (0 : ZMod (p ^ c)).val • u.1 +
        ∑ j : Fin s, (Pi.single (M := fun _ => ZMod p) i (1 : ZMod p) j).val • ιV (v j) = ιV (v i)
      rw [ZMod.val_zero, zero_nsmul, zero_add, Finset.sum_eq_single i]
      · simp [ZMod.val_one]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinj_iff : ∀ (u : U) (v : Fin s → V) (φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G),
      φ (1, 0) = u.1 → (∀ i, φ (0, Pi.single i 1) = ιV (v i)) →
      (Function.Injective φ ↔ LinearIndependent (ZMod p) (Fin.cons (wOf u) v)) := by
    intro u v φ hφ1 hφv
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hφ g hg
      let z : ZMod (p ^ c) × (Fin s → ZMod p) :=
        (((p ^ (c - 1) * (g 0).val : ℕ) : ZMod (p ^ c)), fun i : Fin s => g i.succ)
      have hφz : φ z = 0 := by
        rw [hφ_eval φ z.1 z.2, hφ1]
        simp_rw [hφv]
        have hz1 : z.1.val • u.1 = (g 0).val • ((p ^ (c - 1)) • u.1) := by
          have hlt : p ^ (c - 1) * (g 0).val < p ^ c := by
            rw [show p ^ c = p ^ (c - 1) * p by rw [← pow_succ, show c - 1 + 1 = c by omega]]
            exact Nat.mul_lt_mul_of_pos_left (g 0).val_lt (pow_pos hp_pos _)
          change ((p ^ (c - 1) * (g 0).val : ℕ) : ZMod (p ^ c)).val • u.1 = _
          rw [ZMod.val_natCast_of_lt hlt, mul_nsmul]
        rw [hz1, ← hwOf_spec u, ← hιV_smul]
        simp_rw [← hιV_smul]
        rw [← map_sum, ← map_add]
        have hsum : g 0 • wOf u + ∑ i : Fin s, g i.succ • v i =
            ∑ i : Fin (s + 1), g i • Fin.cons (wOf u) v i := by
          rw [Fin.sum_univ_succ]; simp
        rw [hsum, hg, map_zero]
      have hz0 := hφ (hφz.trans (map_zero φ).symm)
      intro i
      refine Fin.cases ?_ ?_ i
      · have hfst : ((p ^ (c - 1) * (g 0).val : ℕ) : ZMod (p ^ c)) = 0 := congrArg Prod.fst hz0
        rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at hfst
        have hpow : p ^ c = p ^ (c - 1) * p := by rw [← pow_succ, show c - 1 + 1 = c by omega]
        have hfst' : p ^ (c - 1) * p ∣ p ^ (c - 1) * (g 0).val := hpow ▸ hfst
        have hdvd := (Nat.mul_dvd_mul_iff_left (pow_pos hp_pos _)).mp hfst'
        have hv0 : (g 0).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (g 0).val_lt
        rw [← ZMod.natCast_zmod_val (g 0), hv0, Nat.cast_zero]
      · intro j; exact congrFun (congrArg Prod.snd hz0) j
    · intro hli
      rw [injective_iff_map_eq_zero]
      intro z hz
      by_cases hz0 : z = 0
      · exact hz0
      · exfalso
        have hz_ne : z ≠ 0 := hz0
        have hcard_dom : Fintype.card (ZMod (p ^ c) × (Fin s → ZMod p)) = p ^ (c + s) := by
          rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, ← pow_add]
        obtain ⟨m, _, hm⟩ := addOrderOf_eq_prime_pow hcard_dom z
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hm)) hz_ne
          · exact hpos
        let z' := (p ^ (m - 1)) • z
        have hz'_ne : z' ≠ 0 := by
          intro h0
          have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
          rw [hm] at hdvd
          have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
          have hlt : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
          omega
        have hz'_p : p • z' = 0 := by
          change p • ((p ^ (m - 1)) • z) = 0
          rw [← mul_nsmul', mul_comm, ← pow_succ, Nat.sub_add_cancel hm_pos, ← hm,
            addOrderOf_nsmul_eq_zero]
        have hφz' : φ z' = 0 := by
          change φ ((p ^ (m - 1)) • z) = 0
          rw [map_nsmul, hz, smul_zero]
        have hx_dvd : p ^ (c - 1) ∣ z'.1.val := by
          have h1 : (p : ℕ) • z'.1 = 0 := congrArg Prod.fst hz'_p
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val z'.1, ← Nat.cast_mul,
            ZMod.natCast_zmod_eq_zero_iff_dvd] at h1
          have hpow : p ^ c = p * p ^ (c - 1) := by
            rw [mul_comm, ← pow_succ, show c - 1 + 1 = c by omega]
          have h1' : p * p ^ (c - 1) ∣ p * z'.1.val := hpow ▸ h1
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1'
        obtain ⟨q, hq⟩ := hx_dvd
        have hq_lt : q < p := by
          have hlt := z'.1.val_lt
          have hpow : p ^ c = p ^ (c - 1) * p := by rw [← pow_succ, show c - 1 + 1 = c by omega]
          rw [hq, hpow] at hlt
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        let g : Fin (s + 1) → ZMod p := Fin.cons (q : ZMod p) z'.2
        have hsum0 : ∑ i : Fin (s + 1), g i • Fin.cons (α := fun _ => V) (wOf u) v i = 0 := by
          apply hιV_inj
          rw [map_zero, map_sum, Fin.sum_univ_succ]
          simp only [g, Fin.cons_zero, Fin.cons_succ, hιV_smul, hwOf_spec u,
            ZMod.val_natCast_of_lt hq_lt]
          have h1 : q • ((p ^ (c - 1)) • u.1) = z'.1.val • u.1 := by
            rw [hq, mul_nsmul]
          rw [h1]
          simpa [hφ_eval φ z'.1 z'.2, hφ1, hφv] using hφz'
        have hg0 := hli g hsum0
        apply hz'_ne
        ext
        · have hq0 : (q : ZMod p) = 0 := by simpa [g] using hg0 0
          have hqv : q = 0 := by
            have := congrArg ZMod.val hq0
            rwa [ZMod.val_natCast_of_lt hq_lt, ZMod.val_zero] at this
          rw [← ZMod.natCast_zmod_val z'.1, hq, hqv, mul_zero, Nat.cast_zero]; rfl
        · rename_i j
          simpa [g] using hg0 j.succ
  have heq_card_inj :
      Nat.card {φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G // Function.Injective φ} =
        Fintype.card ((u : U) × T u) := by
    let mkHom (u : U) (v : Fin s → V) : ZMod (p ^ c) × (Fin s → ZMod p) →+ G :=
      Classical.choose (hmk u v)
    have hmk_spec (u : U) (v : Fin s → V) :
        mkHom u v (1, 0) = u.1 ∧ (∀ i : Fin s, mkHom u v (0, Pi.single i 1) = ιV (v i)) ∧
        ∀ x y, mkHom u v (x, y) = x.val • u.1 + ∑ i : Fin s, (y i).val • ιV (v i) :=
      Classical.choose_spec (hmk u v)
    let toU (φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G) (hφ : Function.Injective φ) : U :=
      ⟨φ (1, 0),
        by rw [← map_nsmul]
           have : (p ^ c) • ((1 : ZMod (p ^ c)), (0 : Fin s → ZMod p)) = 0 := by ext <;> simp
           rw [this, map_zero],
        by intro h0
           have h1 : φ (((p ^ (c - 1) : ℕ) : ZMod (p ^ c)), 0) = 0 := by
             have : (((p ^ (c - 1) : ℕ) : ZMod (p ^ c)), (0 : Fin s → ZMod p)) =
                 (p ^ (c - 1)) • ((1 : ZMod (p ^ c)), 0) := by ext <;> simp
             rw [this, map_nsmul, h0]
           have h2 := hφ (h1.trans (map_zero φ).symm)
           have h3 : ((p ^ (c - 1) : ℕ) : ZMod (p ^ c)) = 0 := congrArg Prod.fst h2
           have hdvd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h3
           have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
           have hlt : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
           omega⟩
    have hv_ex : ∀ (φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G) (i : Fin s),
        ∃ vi : V, ιV vi = φ (0, Pi.single (M := fun _ => ZMod p) i 1) := fun φ i =>
      hιV_surj _ (by
        rw [← map_nsmul]
        have : p • ((0 : ZMod (p ^ c)), Pi.single (M := fun _ => ZMod p) i (1 : ZMod p)) = 0 := by
          ext
          · simp
          · rename_i j
            simp only [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
            rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [this, map_zero])
    let toV (φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G) : Fin s → V :=
      fun i => Classical.choose (hv_ex φ i)
    have htoV_spec : ∀ φ i, ιV (toV φ i) = φ (0, Pi.single i 1) :=
      fun φ i => Classical.choose_spec (hv_ex φ i)
    let e_inj :
        {φ : ZMod (p ^ c) × (Fin s → ZMod p) →+ G // Function.Injective φ} ≃ (u : U) × T u :=
      { toFun := fun ⟨φ, hφ⟩ =>
          ⟨toU φ hφ, ⟨toV φ, (hinj_iff (toU φ hφ) (toV φ) φ rfl (fun i => (htoV_spec φ i).symm)).mp hφ⟩⟩
        invFun := fun ⟨u, v⟩ =>
          ⟨mkHom u v.1, (hinj_iff u v.1 (mkHom u v.1) (hmk_spec u v.1).1 (hmk_spec u v.1).2.1).mpr v.2⟩
        left_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext
          apply AddMonoidHom.ext
          rintro ⟨x, y⟩
          have h1 := (hmk_spec (toU φ hφ) (toV φ)).2.2 x y
          simp_rw [htoV_spec] at h1
          exact h1.trans (hφ_eval φ x y).symm
        right_inv := fun ⟨u, v⟩ => by
          dsimp only
          have hu_eq : toU (mkHom u v.1) ((hinj_iff u v.1 (mkHom u v.1) (hmk_spec u v.1).1 (hmk_spec u v.1).2.1).mpr v.2) = u :=
            Subtype.ext (hmk_spec u v.1).1
          refine Sigma.ext hu_eq ?_
          refine (Subtype.heq_iff_coe_eq (fun g => by dsimp only; rw [hu_eq])).mpr ?_
          funext i
          apply hιV_inj
          exact (htoV_spec (mkHom u v.1) i).trans ((hmk_spec u v.1).2.1 i) }
    rw [Nat.card_congr e_inj, Nat.card_eq_fintype_card]
  rw [heq_card_inj, Fintype.card_sigma]
  have hT : ∀ u : U, Fintype.card (T u) = ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j) := fun u => by
    rw [Fintype.card_subtype]
    exact card_linIndep_extensions p r (wOf u) (hwOf_ne u) s hsr
  simp_rw [hT, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_subtype]

/-- **Theorem B (Exact formula for arbitrary rank `ℤ/p^kℤ × (ℤ/pℤ)^r`):**
    For every prime `p` and integers `k ≥ 1`, `r ≥ 1`,
      `f(ℤ/p^kℤ × (ℤ/pℤ)^r) = 1 + (1 - 1 / p^{k+r}) * ∑_{s=1}^r ∏_{j=1}^s (p^{r+1} - p^j)`. -/
theorem f_zmod_pow_mul_elem_ab (p k r : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (hr : 1 ≤ r) :
    f (Multiplicative (ZMod (p ^ k) × (Fin r → ZMod p))) =
      1 + (1 - 1 / (p ^ (k + r) : ℚ)) *
        ((∑ s ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j) : ℕ) : ℚ) := by
  have _ := hr
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  let G := ZMod (p ^ k) × (Fin r → ZMod p)
  rw [f_multiplicative, S_add_eq_card_add_noncyclic]
  let Pset : Finset (ℕ × ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc 1 r
  let cls (cs : ℕ × ℕ) : Finset (AddSubgroup G) :=
    Finset.univ.filter (fun H : AddSubgroup G =>
      Nonempty (ZMod (p ^ cs.1) × (Fin cs.2 → ZMod p) ≃+ H))
  have hpart :
      Finset.univ.filter (fun H : AddSubgroup G => ¬ IsAddCyclic H) = Pset.biUnion cls := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pset, cls,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro hnc
      obtain ⟨c, s, hc1, hck, hs1, hsr, he⟩ := noncyclic_subgroup_iso_elem_ab hk H hnc
      exact ⟨(c, s), ⟨⟨hc1, hck⟩, ⟨hs1, hsr⟩⟩, he⟩
    · rintro ⟨⟨c, s⟩, ⟨⟨hc1, _⟩, ⟨hs1, _⟩⟩, ⟨e⟩⟩ hcyc
      apply not_isAddCyclic_zmod_pow_mul_elem p c s hc1 hs1
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨e.symm g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (e x)
      exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
  have hdisj : Set.PairwiseDisjoint (Pset : Set (ℕ × ℕ)) cls := by
    intro ⟨c₁, s₁⟩ h1 ⟨c₂, s₂⟩ h2 hne
    simp only [Finset.mem_coe, Pset, Finset.mem_product, Finset.mem_Icc] at h1 h2
    change Disjoint (cls (c₁, s₁)) (cls (c₂, s₂))
    rw [Finset.disjoint_left]
    intro H hH1 hH2
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hH1 hH2
    obtain ⟨e1⟩ := hH1
    obtain ⟨e2⟩ := hH2
    obtain ⟨hc, hs⟩ := zmod_pow_mul_elem_iso_iff h1.1.1 h2.1.1 (e1.trans e2.symm)
    exact hne (Prod.ext hc hs)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ cs ∈ Pset,
      ∑ H ∈ cls cs, Nat.card (AddAut H) =
        (Finset.univ.filter (fun u : G => (p ^ cs.1) • u = 0 ∧ (p ^ (cs.1 - 1)) • u ≠ 0)).card *
        ∏ j ∈ Finset.Icc 1 cs.2, (p ^ (r + 1) - p ^ j) := by
    rintro ⟨c, s⟩ hcs
    simp only [Pset, Finset.mem_product, Finset.mem_Icc] at hcs
    haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
    rw [sum_card_addAut_iso_eq_card_inj, natCard_inj_elem_ab p k r c s hcs.1.1 hcs.1.2 hcs.2.1 hcs.2.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  -- Sum over `c ∈ Icc 1 k` of `{u : G | p^c • u = 0 ∧ p^(c-1) • u ≠ 0}.card` equals `|G| - 1`
  have hsum_u :
      ∑ c ∈ Finset.Icc 1 k,
        (Finset.univ.filter (fun u : G => (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0)).card =
        p ^ (k + r) - 1 := by
    have hdisj_u : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
        (fun c => Finset.univ.filter (fun u : G => (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0)) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro u _ h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply h2.2
        have hpow : p ^ (c₂ - 1) = p ^ (c₂ - 1 - c₁) * p ^ c₁ := by
          rw [← pow_add, show c₂ - 1 - c₁ + c₁ = c₂ - 1 by omega]
        rw [hpow, mul_nsmul', h1.1, smul_zero]
      · apply h1.2
        have hpow : p ^ (c₁ - 1) = p ^ (c₁ - 1 - c₂) * p ^ c₂ := by
          rw [← pow_add, show c₁ - 1 - c₂ + c₂ = c₁ - 1 by omega]
        rw [hpow, mul_nsmul', h2.1, smul_zero]
    rw [← Finset.card_biUnion hdisj_u]
    have hbiu : (Finset.Icc 1 k).biUnion
        (fun c => Finset.univ.filter (fun u : G => (p ^ c) • u = 0 ∧ (p ^ (c - 1)) • u ≠ 0)) =
        Finset.univ.erase (0 : G) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨c, _, _, hne⟩
        intro hu0; subst hu0; exact hne (smul_zero _)
      · intro hu_ne
        have hord_dvd : addOrderOf u ∣ p ^ k := by
          refine addOrderOf_dvd_of_nsmul_eq_zero ?_
          ext
          · change (p ^ k) • u.1 = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          · rename_i j
            change (p ^ k) • (u.2 j) = 0
            rw [nsmul_eq_mul]
            have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
            rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]
        obtain ⟨c, hck, hc⟩ := (Nat.dvd_prime_pow hp.out).mp hord_dvd
        have hc_pos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hc)) hu_ne
          · exact hpos
        refine ⟨c, ⟨hc_pos, hck⟩, hc ▸ addOrderOf_nsmul_eq_zero u, ?_⟩
        intro h0
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
        rw [hc] at hdvd
        have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
        have hlt : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        omega
    rw [hbiu, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, ← pow_add]
  rw [hsum_u]
  have hcardG : Fintype.card G = p ^ (k + r) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, ← pow_add]
  rw [hcardG]
  have hpkr_pos : 1 ≤ p ^ (k + r) := Nat.one_le_pow _ p hp_pos
  have hpkr_ne : ((p : ℚ) ^ (k + r)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pos.ne')
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpkr_pos, Nat.cast_pow, Nat.cast_one]
  field_simp [hpkr_ne]

/-- For every prime `p` and `r ≥ 1`, `1 + ∑_{s=1}^r ∏_{j=1}^s (p^{r+1} - p^j)` is an accumulation
    point of `ImF`. -/
theorem accPt_elem_ab_in_ImF (p r : ℕ) [hp : Fact p.Prime] (hr : 1 ≤ r) :
    AccPt ((1 + ∑ s ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j) : ℕ) : ℝ)
      (Filter.principal ImF) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  set C : ℕ := ∑ s ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j)
  have hC_pos : 0 < C := by
    have h1 : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    have hle := Finset.single_le_sum (f := fun s => ∏ j ∈ Finset.Icc 1 s, (p ^ (r + 1) - p ^ j))
      (fun _ _ => Nat.zero_le _) h1
    have hterm_pos : 0 < ∏ j ∈ Finset.Icc 1 1, (p ^ (r + 1) - p ^ j) := by
      simp only [Finset.Icc_self, Finset.prod_singleton, pow_one]
      have hlt : p ^ 1 < p ^ (r + 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      rw [pow_one] at hlt
      exact Nat.sub_pos_of_lt hlt
    exact lt_of_lt_of_le hterm_pos hle
  have hCr_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hCr_pos) (inv_lt_one_of_one_lt₀ hp_gt1)
  let k' := max k 1
  have hk'1 : 1 ≤ k' := le_max_right k 1
  haveI : NeZero (p ^ k') := ⟨(pow_pos hp_pos k').ne'⟩
  let x : ℝ := (f (Multiplicative (ZMod (p ^ k') × (Fin r → ZMod p))) : ℝ)
  have hx_mem : x ∈ ImF :=
    ⟨Multiplicative (ZMod (p ^ k') × (Fin r → ZMod p)), inferInstance, inferInstance, rfl⟩
  have hx_eq : x = ((1 + C : ℕ) : ℝ) - (C : ℝ) / (p : ℝ) ^ (k' + r) := by
    simp only [x, f_zmod_pow_mul_elem_ab p k' r hk'1 hr, C]
    push_cast
    ring
  have hdiff_pos : 0 < (C : ℝ) / (p : ℝ) ^ (k' + r) :=
    div_pos hCr_pos (pow_pos (by exact_mod_cast hp_pos) _)
  have hx_ne : x ≠ ((1 + C : ℕ) : ℝ) := by rw [hx_eq]; linarith
  have hdist : dist x ((1 + C : ℕ) : ℝ) < ε := by
    rw [Real.dist_eq, hx_eq]
    have : ((1 + C : ℕ) : ℝ) - (C : ℝ) / (p : ℝ) ^ (k' + r) - ((1 + C : ℕ) : ℝ) =
        -((C : ℝ) / (p : ℝ) ^ (k' + r)) := by ring
    rw [this, abs_neg, abs_of_pos hdiff_pos]
    have hpow_le : (p : ℝ) ^ k ≤ (p : ℝ) ^ (k' + r) := pow_le_pow_right₀ hp_gt1.le (by omega)
    have hinv : ((p : ℝ) ^ (k' + r))⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (pow_pos (by exact_mod_cast hp_pos) k) hpow_le
    rw [div_eq_mul_inv]
    calc (C : ℝ) * ((p : ℝ) ^ (k' + r))⁻¹
        ≤ (C : ℝ) * ((p : ℝ) ^ k)⁻¹ := mul_le_mul_of_nonneg_left hinv hCr_pos.le
      _ = (C : ℝ) * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow]
      _ < (C : ℝ) * (ε / (C : ℝ)) := mul_lt_mul_of_pos_left hk hCr_pos
      _ = ε := mul_div_cancel₀ ε hCr_pos.ne'
  exact ⟨x, hball hdist, hx_ne, hx_mem⟩

end GaussGroupF
