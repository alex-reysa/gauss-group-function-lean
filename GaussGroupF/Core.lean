import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Accumulation Points and Non-Discreteness of the Group-Theoretic Gauss Ratio `f(G)`

This file formally resolves the open problem posed in Remark 3.4 of
Marius Tărnăuceanu, *"On some problems regarding a group-theoretical generalization of the
Gauss formula"* (`arXiv:2611.34371`, November 25, 2026):

> "It remains an open problem to determine the accumulation points of `Im(f)`
> (or to decide whether `Im(f)` is closed and discrete in `[1, ∞)`)."

For a finite group `G`, define
  `S(G) = ∑_{H ≤ G} |Aut(H)|`,   `f(G) = S(G) / |G|`,
and let `ImF ⊆ ℝ` be the set of all values `(f(G) : ℝ)` over finite groups `G`.

## Main Results (all fully proved, using only the standard axioms)
1. **`S_add_zmod_pow_prod_zmod` & `f_zmod_pow_mul_zmod`**: For every prime `p` and every `k ≥ 1`,
     `f(ℤ/p^kℤ × ℤ/pℤ) = p² - p + 1 - (p - 1) / p^k`.
2. **`f_two_pow_mul_two`**: For every `k ≥ 1`,
     `f(ℤ/2^kℤ × ℤ/2ℤ) = 3 - 1 / 2^k`.
3. **`accPt_prime_in_ImF` & `accPt_three_in_ImF`**: For every prime `p`, `p² - p + 1` is an
   accumulation point of `ImF`. In particular, `3` is an accumulation point of `ImF`.
4. **`f_dihedral_five` & `three_mem_ImF`**: `f(D₁₀) = 3`, so `3 ∈ ImF`.
5. **`not_discrete_ImF`**: `¬ DiscreteTopology ImF`, refuting discreteness of `Im(f)` in `[1, ∞)`.
6. **`f_mul_coprime`**: Multiplicativity `f(G₁ × G₂) = f(G₁) * f(G₂)` for coprime-order groups.
7. **`accPt_mul_in_ImF` & `derivedSet_nonempty`**: Every `(p² - p + 1) * f(H)` (with `p ∤ |H|`)
   is an accumulation point of `ImF`, and for every `r : ℕ`, the `r`-th Cantor–Bendixson derived
   set `derivedSet^[r] ImF` is nonempty (so the Cantor–Bendixson rank of `closure ImF` is ≥ ω).
8. **`f_dihedral_four`**: `f(D₈) = 7 / 2` (correcting the arithmetic slip `22 / 8 = 11 / 4` in
   Section 3 & Table 1 of `arXiv:2611.34371`).
-/

open scoped BigOperators
open Classical

namespace GaussGroupF

local instance finiteSubgroup (G : Type*) [Group G] [Fintype G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

local instance finiteAddSubgroup (A : Type*) [AddGroup A] [Fintype A] : Finite (AddSubgroup A) :=
  Finite.of_injective (fun H : AddSubgroup A => (H : Set A)) SetLike.coe_injective

noncomputable local instance fintypeSubgroup (G : Type*) [Group G] [Fintype G] :
    Fintype (Subgroup G) := Fintype.ofFinite _

noncomputable local instance fintypeAddSubgroup (A : Type*) [AddGroup A] [Fintype A] :
    Fintype (AddSubgroup A) := Fintype.ofFinite _

/-! ### Core definitions matching arXiv:2611.34371 word-for-word -/

/-- Sum of automorphism group orders over all subgroups of a finite group `G`. -/
noncomputable def S (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ H : Subgroup G, Nat.card (MulAut H)

/-- The group-theoretic Gauss ratio `f(G) = S(G) / |G|`. -/
noncomputable def f (G : Type*) [Group G] [Fintype G] : ℚ :=
  (S G : ℚ) / (Fintype.card G : ℚ)

/-- Additive version `S_add(A) = ∑_{H ≤ A} |Aut(H)|` for a finite `AddGroup`. -/
noncomputable def S_add (A : Type*) [AddGroup A] [Fintype A] : ℕ :=
  ∑ H : AddSubgroup A, Nat.card (AddAut H)

/-- The image `Im(f) ⊆ ℝ` over all finite groups in `Type`. -/
def ImF : Set ℝ :=
  {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G), (f G : ℝ) = x}

/-- The Cantor–Bendixson derived set (set of accumulation points) of `A ⊆ ℝ`. -/
def derivedSet (A : Set ℝ) : Set ℝ :=
  {x : ℝ | AccPt x (Filter.principal A)}

/-! ### Helper arithmetic lemmas -/

lemma nat_modEq_mul_left_mod {c a b m : ℕ} (h : a ≡ b [MOD m]) :
    c * a ≡ c * b [MOD c * m] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  push_cast
  have : (c : ℤ) * (b : ℤ) - (c : ℤ) * (a : ℤ) = (c : ℤ) * ((b : ℤ) - (a : ℤ)) := by ring
  rw [this]
  exact mul_dvd_mul_left (c : ℤ) h

lemma nat_modEq_cancel_left {c a b m : ℕ} (hc : 0 < c) (h : c * a ≡ c * b [MOD c * m]) :
    a ≡ b [MOD m] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  push_cast at h
  have h1 : (c : ℤ) * (m : ℤ) ∣ (c : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    simpa [mul_sub] using h
  exact (Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hc.ne')).mp h1

/-! ### Section 1: Bridge between multiplicative and additive groups -/

/-- An isomorphism `A ≃+ B` induces an equivalence of automorphism groups. -/
def addAutCongr {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    AddAut A ≃ AddAut B where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by ext x; simp
  right_inv ψ := by ext x; simp

/-- An isomorphism `G₁ ≃* G₂` induces an equivalence of automorphism groups. -/
def mulAutCongr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    MulAut G₁ ≃ MulAut G₂ where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by ext x; simp
  right_inv ψ := by ext x; simp

lemma natCard_addAut_congr {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    Nat.card (AddAut A) = Nat.card (AddAut B) :=
  Nat.card_congr (addAutCongr e)

lemma natCard_mulAut_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Nat.card (MulAut G₁) = Nat.card (MulAut G₂) :=
  Nat.card_congr (mulAutCongr e)

/-- `AddAut H ≃ MulAut (AddSubgroup.toSubgroup H)` for any `AddSubgroup A`. -/
def addAutEquivMulAutToSubgroup {A : Type*} [AddGroup A] (H : AddSubgroup A) :
    AddAut H ≃ MulAut (AddSubgroup.toSubgroup H) where
  toFun φ :=
    { toFun := fun x => ⟨Multiplicative.ofAdd (φ ⟨Multiplicative.toAdd x.1, x.2⟩).1,
        (φ ⟨Multiplicative.toAdd x.1, x.2⟩).2⟩
      invFun := fun x => ⟨Multiplicative.ofAdd (φ.symm ⟨Multiplicative.toAdd x.1, x.2⟩).1,
        (φ.symm ⟨Multiplicative.toAdd x.1, x.2⟩).2⟩
      left_inv := fun ⟨x, hx⟩ => by simp
      right_inv := fun ⟨x, hx⟩ => by simp
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        apply Subtype.ext
        change Multiplicative.ofAdd (φ (⟨Multiplicative.toAdd x, hx⟩ + ⟨Multiplicative.toAdd y, hy⟩)).1 = _
        rw [map_add]
        rfl }
  invFun ψ :=
    { toFun := fun x => ⟨Multiplicative.toAdd (ψ ⟨Multiplicative.ofAdd x.1, x.2⟩).1,
        (ψ ⟨Multiplicative.ofAdd x.1, x.2⟩).2⟩
      invFun := fun x => ⟨Multiplicative.toAdd (ψ.symm ⟨Multiplicative.ofAdd x.1, x.2⟩).1,
        (ψ.symm ⟨Multiplicative.ofAdd x.1, x.2⟩).2⟩
      left_inv := fun ⟨x, hx⟩ => by simp
      right_inv := fun ⟨x, hx⟩ => by simp
      map_add' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        apply Subtype.ext
        change Multiplicative.toAdd (ψ (⟨Multiplicative.ofAdd x, hx⟩ * ⟨Multiplicative.ofAdd y, hy⟩)).1 = _
        rw [map_mul]
        rfl }
  left_inv φ := by ext ⟨x, hx⟩; rfl
  right_inv ψ := by ext ⟨x, hx⟩; rfl

/-- `MulAut H ≃ AddAut (Subgroup.toAddSubgroup H)` for any `Subgroup G`. -/
def mulAutEquivAddAutToAddSubgroup {G : Type*} [Group G] (H : Subgroup G) :
    MulAut H ≃ AddAut (Subgroup.toAddSubgroup H) where
  toFun φ :=
    { toFun := fun x => ⟨Additive.ofMul (φ ⟨Additive.toMul x.1, x.2⟩).1,
        (φ ⟨Additive.toMul x.1, x.2⟩).2⟩
      invFun := fun x => ⟨Additive.ofMul (φ.symm ⟨Additive.toMul x.1, x.2⟩).1,
        (φ.symm ⟨Additive.toMul x.1, x.2⟩).2⟩
      left_inv := fun ⟨x, hx⟩ => by simp
      right_inv := fun ⟨x, hx⟩ => by simp
      map_add' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        apply Subtype.ext
        change Additive.ofMul (φ (⟨Additive.toMul x, hx⟩ * ⟨Additive.toMul y, hy⟩)).1 = _
        rw [map_mul]; rfl }
  invFun ψ :=
    { toFun := fun x => ⟨Additive.toMul (ψ ⟨Additive.ofMul x.1, x.2⟩).1,
        (ψ ⟨Additive.ofMul x.1, x.2⟩).2⟩
      invFun := fun x => ⟨Additive.toMul (ψ.symm ⟨Additive.ofMul x.1, x.2⟩).1,
        (ψ.symm ⟨Additive.ofMul x.1, x.2⟩).2⟩
      left_inv := fun ⟨x, hx⟩ => by simp
      right_inv := fun ⟨x, hx⟩ => by simp
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        apply Subtype.ext
        change Additive.toMul (ψ (⟨Additive.ofMul x, hx⟩ + ⟨Additive.ofMul y, hy⟩)).1 = _
        rw [map_add]; rfl }
  left_inv φ := by ext ⟨x, hx⟩; rfl
  right_inv ψ := by ext ⟨x, hx⟩; rfl

lemma S_multiplicative (A : Type*) [AddGroup A] [Fintype A] :
    S (Multiplicative A) = S_add A := by
  unfold S S_add
  refine Fintype.sum_equiv (@AddSubgroup.toSubgroup A _).toEquiv.symm _ _ (fun H => ?_)
  have hH : AddSubgroup.toSubgroup (AddSubgroup.toSubgroup.symm H) = H :=
    AddSubgroup.toSubgroup.apply_symm_apply H
  have := Nat.card_congr (addAutEquivMulAutToSubgroup (AddSubgroup.toSubgroup.symm H))
  rw [hH] at this
  exact this.symm

lemma f_multiplicative (A : Type*) [AddGroup A] [Fintype A] :
    f (Multiplicative A) = (S_add A : ℚ) / (Fintype.card A : ℚ) := by
  unfold f
  rw [S_multiplicative, Fintype.card_congr Multiplicative.toAdd]

/-! ### Section 2: Generalized Gauss Formula for Cyclic Subgroups -/

/-- For a cyclic finite `AddGroup H` with generator `h₀`, automorphisms of `H` are in bijection
with generators of `H`. -/
lemma natCard_addAut_cyclic_eq_card_gens {A : Type*} [AddGroup A] [Fintype A]
    (H : AddSubgroup A) (hH : IsAddCyclic H) :
    Nat.card (AddAut H) = (Finset.univ.filter (fun a : A => AddSubgroup.zmultiples a = H)).card := by
  obtain ⟨h₀, hh₀⟩ := hH
  have hh₀' : ∀ x : H, ∃ m : ℤ, m • h₀ = x := fun x => hh₀ x
  have hgen_eq : ∀ g : H, (∀ x : H, ∃ m : ℤ, m • g = x) ↔
      AddSubgroup.zmultiples (g : A) = H := by
    intro g
    constructor
    · intro hg
      ext a
      constructor
      · intro ha
        rw [AddSubgroup.mem_zmultiples_iff] at ha
        obtain ⟨m, rfl⟩ := ha
        exact H.zsmul_mem g.2 m
      · intro ha
        obtain ⟨m, hm⟩ := hg ⟨a, ha⟩
        rw [AddSubgroup.mem_zmultiples_iff]
        exact ⟨m, congrArg Subtype.val hm⟩
    · intro hEq x
      have hx : (x : A) ∈ AddSubgroup.zmultiples (g : A) := hEq.symm ▸ x.2
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, Subtype.ext hm⟩
  have hzsmul_add : ∀ (k : ℤ) (x y : H), k • (x + y) = k • x + k • y := by
    intro k x y
    obtain ⟨m, rfl⟩ := hh₀' x
    obtain ⟨n, rfl⟩ := hh₀' y
    rw [← add_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, mul_add]
  let toGen : AddAut H → {a : A // AddSubgroup.zmultiples a = H} := fun φ =>
    ⟨(φ h₀ : A), (hgen_eq (φ h₀)).mp (fun x => by
      obtain ⟨m, hm⟩ := hh₀' (φ.symm x)
      refine ⟨m, ?_⟩
      have := congrArg φ hm
      simpa [map_zsmul] using this)⟩
  have heq : AddAut H ≃ {a : A // AddSubgroup.zmultiples a = H} :=
    Equiv.ofBijective toGen
      ⟨by
        intro φ₁ φ₂ h
        have hval : (φ₁ h₀ : A) = (φ₂ h₀ : A) :=
          congrArg (Subtype.val : {a : A // AddSubgroup.zmultiples a = H} → A) h
        have h0 : φ₁ h₀ = φ₂ h₀ := Subtype.ext hval
        ext x
        obtain ⟨m, rfl⟩ := hh₀' x
        simp [map_zsmul, h0],
       by
        intro ⟨a, ha⟩
        have haH : a ∈ H := ha ▸ AddSubgroup.mem_zmultiples a
        let a' : H := ⟨a, haH⟩
        have ha'_gen : ∀ x : H, ∃ m : ℤ, m • a' = x := (hgen_eq a').mpr ha
        obtain ⟨k, hk⟩ := hh₀' a'
        obtain ⟨l, hl⟩ := ha'_gen h₀
        let φ : AddAut H :=
          { toFun := fun x => k • x
            invFun := fun x => l • x
            left_inv := fun x => by
              obtain ⟨m, rfl⟩ := hh₀' x
              calc l • (k • (m • h₀))
                  = (l * k * m) • h₀ := by rw [← mul_zsmul, ← mul_zsmul, mul_assoc]
                _ = (m * (l * k)) • h₀ := by rw [mul_comm]
                _ = m • (l • (k • h₀)) := by rw [mul_zsmul, mul_zsmul]
                _ = m • h₀ := by rw [hk, hl]
            right_inv := fun x => by
              obtain ⟨m, rfl⟩ := ha'_gen x
              calc k • (l • (m • a'))
                  = (k * l * m) • a' := by rw [← mul_zsmul, ← mul_zsmul, mul_assoc]
                _ = (m * (k * l)) • a' := by rw [mul_comm]
                _ = m • (k • (l • a')) := by rw [mul_zsmul, mul_zsmul]
                _ = m • a' := by rw [hl, hk]
            map_add' := hzsmul_add k }
        refine ⟨φ, Subtype.ext ?_⟩
        change (k • h₀ : H).1 = a
        exact congrArg Subtype.val hk⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Generalized Gauss formula (additive form):
    `∑_{H ≤ A, H cyclic} |Aut(H)| = |A|`. -/
lemma sum_cyclic_card_addAut (A : Type*) [AddGroup A] [Fintype A] :
    ∑ H ∈ Finset.univ.filter (fun H : AddSubgroup A => IsAddCyclic H), Nat.card (AddAut H) =
      Fintype.card A := by
  have hpart :
      (Finset.univ : Finset A).card =
        ∑ H : AddSubgroup A,
          (Finset.univ.filter (fun a : A => AddSubgroup.zmultiples a = H)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a : A => AddSubgroup.zmultiples a)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_univ] at hpart
  rw [hpart, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun H : AddSubgroup A => IsAddCyclic H)]
  have hzero :
      ∑ H ∈ Finset.univ.filter (fun H : AddSubgroup A => ¬ IsAddCyclic H),
        (Finset.univ.filter (fun a : A => AddSubgroup.zmultiples a = H)).card = 0 := by
    refine Finset.sum_eq_zero (fun H hH => ?_)
    rw [Finset.mem_filter] at hH
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ hEq
    apply hH.2
    refine ⟨⟨a, hEq ▸ AddSubgroup.mem_zmultiples a⟩, fun x => ?_⟩
    have hx : (x : A) ∈ AddSubgroup.zmultiples a := hEq.symm ▸ x.2
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, Subtype.ext hm⟩
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl (fun H hH => ?_)
  rw [Finset.mem_filter] at hH
  exact natCard_addAut_cyclic_eq_card_gens H hH.2

/-- Decomposition `S_add(A) = |A| + ∑_{H ≤ A, H noncyclic} |Aut(H)|`. -/
lemma S_add_eq_card_add_noncyclic (A : Type*) [AddGroup A] [Fintype A] :
    S_add A = Fintype.card A +
      ∑ H ∈ Finset.univ.filter (fun H : AddSubgroup A => ¬ IsAddCyclic H),
        Nat.card (AddAut H) := by
  unfold S_add
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun H : AddSubgroup A => IsAddCyclic H), sum_cyclic_card_addAut]

/-- Multiplicative version of the generalized Gauss formula for any finite group `G`. -/
lemma S_eq_card_add_noncyclic (G : Type*) [Group G] [Fintype G] :
    S G = Fintype.card G +
      ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H),
        Nat.card (MulAut H) := by
  have hS : S G = S_add (Additive G) := by
    unfold S S_add
    exact Fintype.sum_equiv (@Subgroup.toAddSubgroup G _).toEquiv _ _
      (fun H => Nat.card_congr (mulAutEquivAddAutToAddSubgroup H))
  rw [hS, S_add_eq_card_add_noncyclic, Fintype.card_congr Additive.toMul]
  congr 1
  refine Finset.sum_nbij' (fun H : AddSubgroup (Additive G) => Subgroup.toAddSubgroup.symm H)
    (fun H : Subgroup G => Subgroup.toAddSubgroup H) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    rw [Finset.mem_filter] at hH ⊢
    refine ⟨Finset.mem_univ _, fun hcyc => hH.2 ?_⟩
    obtain ⟨g, hg⟩ := hcyc
    refine ⟨⟨Additive.ofMul g.1, g.2⟩, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hg ⟨Additive.toMul x.1, x.2⟩
    exact ⟨m, Subtype.ext (congrArg Subtype.val hm)⟩
  · intro H hH
    rw [Finset.mem_filter] at hH ⊢
    refine ⟨Finset.mem_univ _, fun hcyc => hH.2 ?_⟩
    obtain ⟨g, hg⟩ := hcyc
    refine ⟨⟨Additive.toMul g.1, g.2⟩, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hg ⟨Additive.ofMul x.1, x.2⟩
    exact ⟨m, Subtype.ext (congrArg Subtype.val hm)⟩
  · intro H _; exact Subgroup.toAddSubgroup.apply_symm_apply H
  · intro H _; exact Subgroup.toAddSubgroup.symm_apply_apply H
  · intro H _
    have hH : Subgroup.toAddSubgroup (Subgroup.toAddSubgroup.symm H) = H :=
      Subgroup.toAddSubgroup.apply_symm_apply H
    have := Nat.card_congr (mulAutEquivAddAutToAddSubgroup (Subgroup.toAddSubgroup.symm H))
    rw [hH] at this
    exact this.symm

/-! ### Section 3: Exact Automorphism Group Order of `ℤ/p^jℤ × ℤ/pℤ` -/

/-- For a prime `p`, `|Aut(ℤ/pℤ × ℤ/pℤ)| = p * (p - 1)^2 * (p + 1)`. -/
lemma natCard_addAut_zmod_prod_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (AddAut (ZMod p × ZMod p)) = p * (p - 1) ^ 2 * (p + 1) := by
  let D := {m : (ZMod p × ZMod p) × (ZMod p × ZMod p) // m.1.1 * m.2.2 - m.1.2 * m.2.1 ≠ 0}
  have hmul_zmod : ∀ (φ : AddAut (ZMod p × ZMod p)) (x : ZMod p) (v : ZMod p × ZMod p),
      φ (x * v.1, x * v.2) = (x * (φ v).1, x * (φ v).2) := by
    intro φ x v
    have h1 : (x * v.1, x * v.2) = x.val • v := by
      ext <;> simp [ZMod.natCast_zmod_val]
    have h2 : (x * (φ v).1, x * (φ v).2) = x.val • φ v := by
      ext <;> simp [ZMod.natCast_zmod_val]
    rw [h1, map_nsmul, ← h2]
  have hphi_formula : ∀ (φ : AddAut (ZMod p × ZMod p)) (x y : ZMod p),
      φ (x, y) = (x * (φ (1, 0)).1 + y * (φ (0, 1)).1,
                  x * (φ (1, 0)).2 + y * (φ (0, 1)).2) := by
    intro φ x y
    have hxy : (x, y) = (x * 1, x * 0) + (y * 0, y * 1) := by ext <;> simp
    rw [hxy, map_add, hmul_zmod φ x (1, 0), hmul_zmod φ y (0, 1)]
    rfl
  let e : AddAut (ZMod p × ZMod p) ≃ D :=
    { toFun := fun φ =>
        ⟨(φ (1, 0), φ (0, 1)), by
          intro hdet
          set a := (φ (1, 0)).1
          set b := (φ (1, 0)).2
          set c := (φ (0, 1)).1
          set d := (φ (0, 1)).2
          by_cases ha : a = 0
          · by_cases hb : b = 0
            · have h10 : φ (1, 0) = (0, 0) := Prod.ext ha hb
              have := φ.injective (h10.trans (map_zero φ).symm)
              exact one_ne_zero (congrArg Prod.fst this)
            · have hc : c = 0 := by
                have hdet' : a * d - b * c = 0 := hdet
                rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet'
                exact hdet'.resolve_left hb
              have hker : φ (-d, b) = (0, 0) := by
                rw [hphi_formula]
                ext
                · change -d * a + b * c = 0; rw [ha, hc]; ring
                · change -d * b + b * d = 0; ring
              have := φ.injective (hker.trans (map_zero φ).symm)
              exact hb (congrArg Prod.snd this)
          · have hker : φ (-c, a) = (0, 0) := by
              rw [hphi_formula]
              ext
              · change -c * a + a * c = 0; ring
              · change -c * b + a * d = 0
                have hdet' : a * d - b * c = 0 := hdet
                linear_combination hdet'
            have := φ.injective (hker.trans (map_zero φ).symm)
            exact ha (congrArg Prod.snd this)⟩
      invFun := fun ⟨((a, b), (c, d)), hdet⟩ =>
        let det := a * d - b * c
        { toFun := fun (x, y) => (x * a + y * c, x * b + y * d)
          invFun := fun (u, v) => (det⁻¹ * (u * d - v * c), det⁻¹ * (v * a - u * b))
          left_inv := fun (x, y) => by
            ext
            · change det⁻¹ * ((x * a + y * c) * d - (x * b + y * d) * c) = x
              have : (x * a + y * c) * d - (x * b + y * d) * c = det * x := by simp only [det]; ring
              rw [this, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
            · change det⁻¹ * ((x * b + y * d) * a - (x * a + y * c) * b) = y
              have : (x * b + y * d) * a - (x * a + y * c) * b = det * y := by simp only [det]; ring
              rw [this, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
          right_inv := fun (u, v) => by
            ext
            · change det⁻¹ * (u * d - v * c) * a + det⁻¹ * (v * a - u * b) * c = u
              have : det⁻¹ * (u * d - v * c) * a + det⁻¹ * (v * a - u * b) * c =
                  det⁻¹ * det * u := by simp only [det]; ring
              rw [this, inv_mul_cancel₀ hdet, one_mul]
            · change det⁻¹ * (u * d - v * c) * b + det⁻¹ * (v * a - u * b) * d = v
              have : det⁻¹ * (u * d - v * c) * b + det⁻¹ * (v * a - u * b) * d =
                  det⁻¹ * det * v := by simp only [det]; ring
              rw [this, inv_mul_cancel₀ hdet, one_mul]
          map_add' := fun (x₁, y₁) (x₂, y₂) => by ext <;> simp <;> ring }
      left_inv := fun φ => by
        ext ⟨x, y⟩
        · exact congrArg Prod.fst (hphi_formula φ x y).symm
        · exact congrArg Prod.snd (hphi_formula φ x y).symm
      right_inv := fun ⟨((a, b), (c, d)), hdet⟩ => by
        apply Subtype.ext
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcard : Fintype.card D =
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        (Finset.univ.filter (fun d : ZMod p => a * d - b * c ≠ 0)).card := by
    rw [Fintype.card_subtype]
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hcard]
  have hp_pos : 1 ≤ p := hp.out.one_lt.le
  have hne_card : (Finset.univ.filter (fun x : ZMod p => x ≠ 0)).card = p - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have hsum_a : ∀ a : ZMod p,
      ∑ b : ZMod p, ∑ c : ZMod p,
        (Finset.univ.filter (fun d : ZMod p => a * d - b * c ≠ 0)).card =
      if a = 0 then (p - 1) ^ 2 * p else p ^ 2 * (p - 1) := by
    intro a
    split_ifs with ha
    · subst ha
      simp only [zero_mul, zero_sub, neg_ne_zero, mul_ne_zero_iff]
      calc ∑ b : ZMod p, ∑ c : ZMod p,
              (Finset.univ.filter (fun _ : ZMod p => b ≠ 0 ∧ c ≠ 0)).card
          = ∑ b : ZMod p, ∑ c : ZMod p, if b ≠ 0 ∧ c ≠ 0 then p else 0 := by
            congr 1; ext b; congr 1; ext c
            by_cases hbc : b ≠ 0 ∧ c ≠ 0
            · simp [hbc, ZMod.card]
            · simp [hbc]
        _ = ∑ b : ZMod p, if b ≠ 0 then (p - 1) * p else 0 := by
            congr 1; ext b
            by_cases hb : b = 0
            · simp [hb]
            · simp only [ne_eq, hb, not_false_eq_true, true_and, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              simpa [ne_eq] using congrArg (· * p) hne_card
        _ = (p - 1) ^ 2 * p := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hne_card]; ring
    · calc ∑ b : ZMod p, ∑ c : ZMod p,
            (Finset.univ.filter (fun d : ZMod p => a * d - b * c ≠ 0)).card
          = ∑ b : ZMod p, ∑ c : ZMod p, (p - 1) := by
            congr 1; ext b; congr 1; ext c
            have heq_pred : ∀ d : ZMod p, (a * d - b * c ≠ 0) ↔ (d ≠ a⁻¹ * (b * c)) := by
              intro d
              rw [ne_eq, ne_eq, not_iff_not, sub_eq_zero]
              constructor
              · intro h; rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
              · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
            simp_rw [heq_pred]
            rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, ZMod.card]
        _ = p ^ 2 * (p - 1) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring
  simp_rw [hsum_a]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hc0 : (Finset.univ.filter (fun a : ZMod p => a = 0)).card = 1 := by
    rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton]
  have hc1 : (Finset.univ.filter (fun a : ZMod p => ¬ a = 0)).card = p - 1 := by
    simpa [ne_eq] using hne_card
  rw [hc0, hc1, smul_eq_mul, smul_eq_mul, one_mul]
  zify [hp_pos]
  ring

/-- For a prime `p` and `j ≥ 2`, `|Aut(ℤ/p^jℤ × ℤ/pℤ)| = p^(j+1) * (p - 1)^2`. -/
lemma natCard_addAut_zmod_pow_prod_zmod (p j : ℕ) [hp : Fact p.Prime] (hj : 2 ≤ j) :
    Nat.card (AddAut (ZMod (p ^ j) × ZMod p)) = p ^ (j + 1) * (p - 1) ^ 2 := by
  have hp_pos : 0 < p := hp.out.pos
  have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
  haveI : NeZero (p ^ j) := ⟨hpj_pos.ne'⟩
  have hjm1 : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
  have hp_pow_eq : p ^ (j - 1) * p = p ^ j := by rw [← pow_succ, hjm1]
  have hdvd_p : p ∣ p ^ j := dvd_pow_self p (by omega)
  let proj : ZMod (p ^ j) →+* ZMod p := ZMod.castHom hdvd_p (ZMod p)
  let emb : ZMod p →+ ZMod (p ^ j) :=
    { toFun := fun y => ((p ^ (j - 1) * y.val : ℕ) : ZMod (p ^ j))
      map_zero' := by simp
      map_add' := fun y₁ y₂ => by
        rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
        have hmod : (y₁ + y₂).val ≡ y₁.val + y₂.val [MOD p] := by
          rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
        have hmul := nat_modEq_mul_left_mod (c := p ^ (j - 1)) hmod
        rwa [hp_pow_eq] at hmul }
  have hemb_inj : Function.Injective emb := by
    intro y₁ y₂ h
    change ((p ^ (j - 1) * y₁.val : ℕ) : ZMod (p ^ j)) =
           ((p ^ (j - 1) * y₂.val : ℕ) : ZMod (p ^ j)) at h
    rw [ZMod.natCast_eq_natCast_iff] at h
    have h' : p ^ (j - 1) * y₁.val ≡ p ^ (j - 1) * y₂.val [MOD p ^ (j - 1) * p] :=
      hp_pow_eq.symm ▸ h
    have hmod := nat_modEq_cancel_left (pow_pos hp_pos (j - 1)) h'
    exact (ZMod.val_injective p) (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.val_lt, Nat.mod_eq_of_lt y₂.val_lt] at hmod
      exact hmod)
  have hemb_mul : ∀ (c y : ZMod p), emb (c * y) = ((c.val : ZMod (p ^ j)) * emb y) := by
    intro c y
    change ((p ^ (j - 1) * (c * y).val : ℕ) : ZMod (p ^ j)) =
           (c.val : ZMod (p ^ j)) * ((p ^ (j - 1) * y.val : ℕ) : ZMod (p ^ j))
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    have hmod : (c * y).val ≡ c.val * y.val [MOD p] := by
      rw [Nat.ModEq, ZMod.val_mul, Nat.mod_mod]
    have hmul := nat_modEq_mul_left_mod (c := p ^ (j - 1)) hmod
    rw [hp_pow_eq] at hmul
    refine hmul.trans ?_
    have : p ^ (j - 1) * (c.val * y.val) = c.val * (p ^ (j - 1) * y.val) := by ring
    rw [this]
  have hproj_emb : ∀ y : ZMod p, proj (emb y) = 0 := by
    intro y
    change ZMod.castHom hdvd_p (ZMod p) ((p ^ (j - 1) * y.val : ℕ) : ZMod (p ^ j)) = 0
    rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by omega : j - 1 ≠ 0), zero_mul]
  have hker_p : ∀ c : ZMod (p ^ j), (p : ℕ) • c = 0 → ∃ c' : ZMod p, emb c' = c := by
    intro c hc
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val c, ← Nat.cast_mul,
      ZMod.natCast_zmod_eq_zero_iff_dvd] at hc
    have hc' : p * p ^ (j - 1) ∣ p * c.val := by
      rw [mul_comm p (p ^ (j - 1)), hp_pow_eq]; exact hc
    have hdvd : p ^ (j - 1) ∣ c.val := (Nat.mul_dvd_mul_iff_left hp_pos).mp hc'
    obtain ⟨q, hq⟩ := hdvd
    have hq_lt : q < p := by
      have hc_lt : c.val < p ^ j := c.val_lt
      rw [hq, ← hp_pow_eq] at hc_lt
      exact lt_of_mul_lt_mul_left hc_lt (Nat.zero_le _)
    refine ⟨(q : ZMod p), ?_⟩
    change ((p ^ (j - 1) * (q : ZMod p).val : ℕ) : ZMod (p ^ j)) = c
    rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  have hproj_val : ∀ x : ZMod (p ^ j), proj x = (x.val : ZMod p) := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hhom_formula : ∀ (φ : AddAut (ZMod (p ^ j) × ZMod p)) (x : ZMod (p ^ j)) (y : ZMod p),
      φ (x, y) = (x * (φ (1, 0)).1 + (y.val : ZMod (p ^ j)) * (φ (0, 1)).1,
                  proj x * (φ (1, 0)).2 + y * (φ (0, 1)).2) := by
    intro φ x y
    have hxy : (x, y) = x.val • ((1 : ZMod (p ^ j)), (0 : ZMod p)) +
                        y.val • ((0 : ZMod (p ^ j)), (1 : ZMod p)) := by
      ext
      · simp [ZMod.natCast_zmod_val]
      · simp [ZMod.natCast_zmod_val]
    rw [hxy, map_add, map_nsmul, map_nsmul]
    ext
    · simp [ZMod.natCast_zmod_val]
    · simp only [Prod.snd_add, Prod.smul_snd]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, hproj_val]
  have hisUnit_iff : ∀ a : ZMod (p ^ j), IsUnit a ↔ proj a ≠ 0 := by
    intro a
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega : 0 < j) a.val p,
      Nat.coprime_comm, hp.out.coprime_iff_not_dvd, ZMod.natCast_zmod_val, hproj_val, ne_eq,
      ZMod.natCast_zmod_eq_zero_iff_dvd]
  let T := (ZMod (p ^ j))ˣ × ZMod p × ZMod p × (ZMod p)ˣ
  have hcp : ∀ φ : AddAut (ZMod (p ^ j) × ZMod p), (p : ℕ) • (φ (0, 1)).1 = 0 := by
    intro φ
    have h0 : φ ((p : ℕ) • ((0 : ZMod (p ^ j)), (1 : ZMod p))) = (0, 0) := by
      have : (p : ℕ) • ((0 : ZMod (p ^ j)), (1 : ZMod p)) = (0, 0) := by
        ext <;> simp
      rw [this]; exact map_zero φ
    rw [map_nsmul] at h0
    exact congrArg Prod.fst h0
  let fwd : AddAut (ZMod (p ^ j) × ZMod p) → T := fun φ =>
    let a := (φ (1, 0)).1
    let b := (φ (1, 0)).2
    let c := (φ (0, 1)).1
    let d := (φ (0, 1)).2
    let c' : ZMod p := Classical.choose (hker_p c (hcp φ))
    have hc'_spec : emb c' = c := Classical.choose_spec (hker_p c (hcp φ))
    have ha_unit : IsUnit a := by
      rw [hisUnit_iff]
      intro ha0
      obtain ⟨⟨x, y⟩, hxy⟩ := φ.surjective (1, 0)
      have h1 : (φ (x, y)).1 = 1 := congrArg Prod.fst hxy
      rw [hhom_formula] at h1
      have hp1 : proj (1 : ZMod (p ^ j)) = 0 := by
        rw [← h1, map_add, map_mul, map_mul]
        have ha0' : proj (φ (1, 0)).1 = 0 := ha0
        have hc0' : proj (φ (0, 1)).1 = 0 := by
          change proj c = 0; rw [← hc'_spec, hproj_emb]
        rw [ha0', hc0', mul_zero, mul_zero, add_zero]
      rw [map_one] at hp1
      exact one_ne_zero hp1
    have hd_unit : IsUnit d := by
      rw [isUnit_iff_ne_zero]
      intro hd0
      let ua := ha_unit.unit
      let u : ZMod (p ^ j) := -(((ua⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * c)
      have hpu : proj u = 0 := by
        simp only [u, map_neg, map_mul, ← hc'_spec, hproj_emb, mul_zero, neg_zero]
      have hker : φ (u, 1) = (0, 0) := by
        rw [hhom_formula]
        ext
        · change u * a + ((1 : ZMod p).val : ZMod (p ^ j)) * c = 0
          rw [ZMod.val_one, Nat.cast_one, one_mul]
          have hua : (ua : ZMod (p ^ j)) = a := ha_unit.unit_spec
          have h1 : ((ua⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * c * a = c := by
            rw [mul_assoc, mul_comm c a, ← mul_assoc, ← hua, Units.inv_mul, one_mul]
          simp only [u, neg_mul, h1, neg_add_cancel]
        · change proj u * b + 1 * d = 0
          rw [hpu, hd0, zero_mul, mul_zero, add_zero]
      have := φ.injective (hker.trans (map_zero φ).symm)
      exact one_ne_zero (congrArg Prod.snd this)
    (ha_unit.unit, b, c', hd_unit.unit)
  let bwd : T → AddAut (ZMod (p ^ j) × ZMod p) := fun ⟨a, b, c', d⟩ =>
    let ψ : (ZMod (p ^ j) × ZMod p) →+ (ZMod (p ^ j) × ZMod p) :=
      { toFun := fun (x, y) => ((a : ZMod (p ^ j)) * x + emb (c' * y),
                                b * proj x + (d : ZMod p) * y)
        map_zero' := by simp
        map_add' := fun (x₁, y₁) (x₂, y₂) => by
          ext
          · simp only [Prod.fst_add, mul_add, map_add]; ring
          · simp only [Prod.snd_add, map_add, mul_add]; ring }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro ⟨x, y⟩ hxy
      have h1 : (a : ZMod (p ^ j)) * x + emb (c' * y) = 0 := congrArg Prod.fst hxy
      have h2 : b * proj x + (d : ZMod p) * y = 0 := congrArg Prod.snd hxy
      have hpx : proj x = 0 := by
        have := congrArg proj h1
        rw [map_add, map_mul, hproj_emb, add_zero, map_zero] at this
        have hpa : proj (a : ZMod (p ^ j)) ≠ 0 := (hisUnit_iff _).mp a.isUnit
        exact (mul_eq_zero.mp this).resolve_left hpa
      have hy : y = 0 := by
        rw [hpx, mul_zero, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_left (isUnit_iff_ne_zero.mp d.isUnit)
      have hx : x = 0 := by
        rw [hy, mul_zero, map_zero, add_zero] at h1
        have hmul := congrArg (fun z => ((a⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * z) h1
        simp only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at hmul
        exact hmul
      exact Prod.ext hx hy
    AddEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  have heq : AddAut (ZMod (p ^ j) × ZMod p) ≃ T :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun φ => by
        ext ⟨x, y⟩
        · change ((fwd φ).1 : ZMod (p ^ j)) * x + emb ((fwd φ).2.2.1 * y) = (φ (x, y)).1
          rw [hhom_formula φ x y]
          have hc' : emb (fwd φ).2.2.1 = (φ (0, 1)).1 :=
            Classical.choose_spec (hker_p (φ (0, 1)).1 (hcp φ))
          have ha' : ((fwd φ).1 : ZMod (p ^ j)) = (φ (1, 0)).1 := rfl
          have hsym : emb ((fwd φ).2.2.1 * y) = (y.val : ZMod (p ^ j)) * emb (fwd φ).2.2.1 := by
            rw [mul_comm, hemb_mul]
          rw [ha', hsym, hc', mul_comm x]
        · change (fwd φ).2.1 * proj x + ((fwd φ).2.2.2 : ZMod p) * y = (φ (x, y)).2
          rw [hhom_formula φ x y]
          change (φ (1, 0)).2 * proj x + (φ (0, 1)).2 * y = _
          ring
      right_inv := fun ⟨a, b, c', d⟩ => by
        have h10 : bwd (a, b, c', d) (1, 0) = ((a : ZMod (p ^ j)), b) := by
          ext
          · change (a : ZMod (p ^ j)) * 1 + emb (c' * 0) = _; simp
          · change b * proj 1 + (d : ZMod p) * 0 = _; simp
        have h01 : bwd (a, b, c', d) (0, 1) = (emb c', (d : ZMod p)) := by
          ext
          · change (a : ZMod (p ^ j)) * 0 + emb (c' * 1) = _; simp
          · change b * proj 0 + (d : ZMod p) * 1 = _; simp
        apply Prod.ext
        · apply Units.ext; exact congrArg Prod.fst h10
        · apply Prod.ext
          · exact congrArg Prod.snd h10
          · apply Prod.ext
            · apply hemb_inj
              have hspec := Classical.choose_spec (hker_p (bwd (a, b, c', d) (0, 1)).1 (hcp _))
              exact hspec.trans (congrArg Prod.fst h01)
            · apply Units.ext; exact congrArg Prod.snd h01 }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  rw [Nat.totient_prime_pow hp.out (by omega : 0 < j), Nat.totient_prime hp.out]
  have hp_pow2 : p ^ (j - 1) * p * p = p ^ (j + 1) := by
    rw [← pow_succ, hjm1, ← pow_succ]
  calc p ^ (j - 1) * (p - 1) * (p * (p * (p - 1)))
      = (p ^ (j - 1) * p * p) * (p - 1) ^ 2 := by ring
    _ = p ^ (j + 1) * (p - 1) ^ 2 := by rw [hp_pow2]

/-! ### Section 4: Classification of Noncyclic Subgroups of `ℤ/p^kℤ × ℤ/pℤ` -/

/-- The `j`-th noncyclic subgroup `H_j = (p^(k-j) ℤ / p^k ℤ) × (ℤ / p ℤ)` of `ℤ/p^kℤ × ℤ/pℤ`. -/
def Hsub (p k j : ℕ) : AddSubgroup (ZMod (p ^ k) × ZMod p) :=
  (AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k))).prod ⊤

/-- Explicit isomorphism `ℤ/p^jℤ × ℤ/pℤ ≃+ Hsub p k j` for `j ≤ k`. -/
lemma Hsub_equiv (p k j : ℕ) [hp : Fact p.Prime] (hjk : j ≤ k) :
    Nonempty ((ZMod (p ^ j) × ZMod p) ≃+ Hsub p k j) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp_pos j).ne'⟩
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  have hpow : p ^ (k - j) * p ^ j = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
  let ι : ZMod (p ^ j) →+ ZMod (p ^ k) :=
    { toFun := fun x => ((p ^ (k - j) * x.val : ℕ) : ZMod (p ^ k))
      map_zero' := by simp
      map_add' := fun x₁ x₂ => by
        rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
        have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD p ^ j] := by
          rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
        have hmul := nat_modEq_mul_left_mod (c := p ^ (k - j)) hmod
        rwa [hpow] at hmul }
  have hι_mem : ∀ x : ZMod (p ^ j),
      ι x ∈ AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k)) := by
    intro x
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(x.val : ℤ), ?_⟩
    simp [ι, mul_comm]
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ h
    change ((p ^ (k - j) * x₁.val : ℕ) : ZMod (p ^ k)) =
           ((p ^ (k - j) * x₂.val : ℕ) : ZMod (p ^ k)) at h
    rw [ZMod.natCast_eq_natCast_iff] at h
    have h' : p ^ (k - j) * x₁.val ≡ p ^ (k - j) * x₂.val [MOD p ^ (k - j) * p ^ j] :=
      hpow.symm ▸ h
    have hmod := nat_modEq_cancel_left (pow_pos hp_pos (k - j)) h'
    exact (ZMod.val_injective (p ^ j)) (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt x₁.val_lt, Nat.mod_eq_of_lt x₂.val_lt] at hmod
      exact hmod)
  have hι_surj : ∀ z ∈ AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k)),
      ∃ x : ZMod (p ^ j), ι x = z := by
    intro z hz
    rw [AddSubgroup.mem_zmultiples_iff] at hz
    obtain ⟨m, rfl⟩ := hz
    refine ⟨(m : ZMod (p ^ j)), ?_⟩
    change ((p ^ (k - j) * (m : ZMod (p ^ j)).val : ℕ) : ZMod (p ^ k)) =
      m • ((p ^ (k - j) : ℕ) : ZMod (p ^ k))
    rw [zsmul_eq_mul, mul_comm (m : ZMod (p ^ k))]
    have hzm : ((m : ZMod (p ^ j)).val : ℤ) ≡ m [ZMOD (p ^ j : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmul : (p ^ (k - j) : ℤ) * ((m : ZMod (p ^ j)).val : ℤ) ≡
        (p ^ (k - j) : ℤ) * m [ZMOD (p ^ k : ℕ)] := by
      rw [Int.modEq_iff_dvd] at hzm ⊢
      have h1 : ((p ^ (k - j) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) ∣
          ((p ^ (k - j) : ℕ) : ℤ) * (m - ((m : ZMod (p ^ j)).val : ℤ)) :=
        mul_dvd_mul_left _ hzm
      have h2 : ((p ^ (k - j) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) := by
        exact_mod_cast hpow
      rw [h2] at h1
      simpa [mul_sub] using h1
    rw [← ZMod.intCast_eq_intCast_iff] at hmul
    simpa [Nat.cast_mul] using hmul
  let φ : (ZMod (p ^ j) × ZMod p) →+ Hsub p k j :=
    { toFun := fun (x, y) => ⟨(ι x, y), ⟨hι_mem x, trivial⟩⟩
      map_zero' := by ext <;> simp
      map_add' := fun (x₁, y₁) (x₂, y₂) => by ext <;> simp }
  refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    exact Prod.ext (hι_inj (congrArg (fun z => z.1.1) h)) (congrArg (fun z => z.1.2) h)
  · intro ⟨⟨z, y⟩, hz, _⟩
    obtain ⟨x, rfl⟩ := hι_surj z hz
    exact ⟨(x, y), rfl⟩

/-- `ZMod (p^j) × ZMod p` is not cyclic when `p` is prime and `j ≥ 1`. -/
lemma not_isAddCyclic_zmod_pow_prod (p j : ℕ) [hp : Fact p.Prime] (hj : 1 ≤ j) :
    ¬ IsAddCyclic (ZMod (p ^ j) × ZMod p) := by
  intro ⟨g, hg⟩
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp_pos j).ne'⟩
  have hord : (p ^ j : ℕ) • g = 0 := by
    ext
    · simp only [Prod.smul_fst, Prod.fst_zero]
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · simp only [Prod.smul_snd, Prod.snd_zero]
      rw [nsmul_eq_mul]
      have hdvd : p ∣ p ^ j := dvd_pow_self p (by omega)
      rw [(ZMod.natCast_zmod_eq_zero_iff_dvd (p ^ j) p).mpr hdvd, zero_mul]
  have hle : addOrderOf g ≤ p ^ j :=
    Nat.le_of_dvd (pow_pos hp_pos j) (addOrderOf_dvd_of_nsmul_eq_zero hord)
  have hcard : Fintype.card (ZMod (p ^ j) × ZMod p) = addOrderOf g := by
    have htop : AddSubgroup.zmultiples g = ⊤ := by
      ext x
      simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_top, iff_true]
      exact hg x
    have h1 := Nat.card_zmultiples g
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at h1
    exact h1
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at hcard
  have hgt : p ^ j < p ^ j * p := lt_mul_of_one_lt_right (pow_pos hp_pos j) hp.out.one_lt
  omega

/-- Every subgroup of `ZMod (p^k)` has the form `AddSubgroup.zmultiples (p^(k-j))` for some `j ≤ k`. -/
lemma addSubgroup_zmod_prime_pow (p k : ℕ) [hp : Fact p.Prime]
    (I : AddSubgroup (ZMod (p ^ k))) :
    ∃ j ≤ k, I = AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k)) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  have hdvd : Nat.card I ∣ p ^ k := by
    have h := AddSubgroup.card_addSubgroup_dvd_card I
    rw [Nat.card_eq_fintype_card (α := ZMod (p ^ k)), ZMod.card] at h
    exact h
  rw [Nat.dvd_prime_pow hp.out] at hdvd
  obtain ⟨j, hjk, hjcard⟩ := hdvd
  refine ⟨j, hjk, ?_⟩
  have hpow : p ^ (k - j) * p ^ j = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
  have hle : I ≤ AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k)) := by
    intro x hx
    have hord : (Nat.card I) • (⟨x, hx⟩ : I) = 0 := by
      rw [Nat.card_eq_fintype_card]
      obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := (⟨x, hx⟩ : I))
      rw [hq, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hx0 : (p ^ j : ℕ) • x = 0 := by
      rw [← hjcard]
      exact congrArg Subtype.val hord
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
      ZMod.natCast_zmod_eq_zero_iff_dvd] at hx0
    have hx0' : p ^ j * p ^ (k - j) ∣ p ^ j * x.val := by
      rw [mul_comm (p ^ j) (p ^ (k - j)), hpow]; exact hx0
    have hdvd_x : p ^ (k - j) ∣ x.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp_pos j)).mp hx0'
    obtain ⟨q, hq⟩ := hdvd_x
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(q : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm q, ← hq, ZMod.natCast_zmod_val]
  have hcard_rhs : Nat.card (AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k))) = p ^ j := by
    obtain ⟨e⟩ := Hsub_equiv p k j hjk
    have hprod := Nat.card_congr e.toEquiv
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] at hprod
    have hHcard : Fintype.card (Hsub p k j) =
        Fintype.card (AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k))) * p := by
      unfold Hsub
      have e2 : (AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k))).prod (⊤ : AddSubgroup (ZMod p)) ≃
          (AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k))) × ZMod p :=
        { toFun := fun ⟨⟨a, b⟩, ha, _⟩ => (⟨a, ha⟩, b)
          invFun := fun (⟨a, ha⟩, b) => ⟨(a, b), ha, trivial⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
          right_inv := fun (⟨_, _⟩, _) => rfl }
      rw [Fintype.card_congr e2, Fintype.card_prod, ZMod.card]
    rw [hHcard] at hprod
    have := Nat.eq_of_mul_eq_mul_right hp_pos hprod.symm
    rwa [Nat.card_eq_fintype_card]
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_rhs, hjcard])

/-- Exact classification: the noncyclic subgroups of `ℤ/p^kℤ × ℤ/pℤ` are precisely
    `Hsub p k j` for `1 ≤ j ≤ k`. -/
lemma noncyclic_subgroups_zmod_pow_prod (p k : ℕ) [hp : Fact p.Prime] :
    Finset.univ.filter (fun H : AddSubgroup (ZMod (p ^ k) × ZMod p) => ¬ IsAddCyclic H) =
      (Finset.Icc 1 k).image (Hsub p k) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  ext H
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hnc
    let π₁ : H →+ ZMod (p ^ k) := (AddMonoidHom.fst (ZMod (p ^ k)) (ZMod p)).comp H.subtype
    let K : AddSubgroup H := π₁.ker
    let ι₂ : K →+ ZMod p := (AddMonoidHom.snd (ZMod (p ^ k)) (ZMod p)).comp (H.subtype.comp K.subtype)
    have hι₂_inj : Function.Injective ι₂ := by
      intro ⟨⟨⟨x₁, y₁⟩, h1⟩, hk1⟩ ⟨⟨⟨x₂, y₂⟩, h2⟩, hk2⟩ hy
      change y₁ = y₂ at hy
      have hx1 : x₁ = 0 := hk1
      have hx2 : x₂ = 0 := hk2
      subst hx1 hx2 hy; rfl
    have e_ι₂ : K ≃+ ι₂.range :=
      AddEquiv.ofBijective ι₂.rangeRestrict
        ⟨fun a b h => hι₂_inj (congrArg Subtype.val h), ι₂.rangeRestrict_surjective⟩
    have hK_dvd : Nat.card K ∣ p := by
      have hsub := AddSubgroup.card_addSubgroup_dvd_card ι₂.range
      have hcard_range : Nat.card ι₂.range = Nat.card K := (Nat.card_congr e_ι₂.toEquiv).symm
      rw [hcard_range, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at hsub
      exact hsub
    rcases (Nat.dvd_prime hp.out).mp hK_dvd with hK1 | hKp
    · exfalso; apply hnc
      have hπ₁_inj : Function.Injective π₁ := by
        rw [← AddMonoidHom.ker_eq_bot_iff]
        ext x
        simp only [AddSubgroup.mem_bot]
        constructor
        · intro hx
          have hsub1 : Subsingleton K := (Nat.card_eq_one_iff_exists.mp hK1).elim fun c hc =>
            ⟨fun a b => (hc a).trans (hc b).symm⟩
          have : (⟨x, hx⟩ : K) = 0 := Subsingleton.elim _ _
          exact congrArg Subtype.val this
        · rintro rfl; exact map_zero π₁
      have e : H ≃+ π₁.range :=
        AddEquiv.ofBijective π₁.rangeRestrict
          ⟨fun a b h => hπ₁_inj (congrArg Subtype.val h), π₁.rangeRestrict_surjective⟩
      have hcyc : IsAddCyclic π₁.range := inferInstance
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨e.symm g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (e x)
      exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
    · have h0y : ∀ y : ZMod p, ((0 : ZMod (p ^ k)), y) ∈ H := by
        have hrange_card : Nat.card ι₂.range = p := by
          rw [← Nat.card_congr e_ι₂.toEquiv, hKp]
        have hrange_top : ι₂.range = ⊤ :=
          AddSubgroup.eq_top_of_card_eq ι₂.range (by rw [hrange_card, Nat.card_eq_fintype_card, ZMod.card])
        intro y
        have hy : y ∈ ι₂.range := hrange_top.symm ▸ trivial
        obtain ⟨⟨⟨⟨x, y'⟩, hxy⟩, hkx⟩, hy'⟩ := hy
        have hx0 : x = 0 := hkx
        have hy_eq : y' = y := hy'
        subst hx0 hy_eq
        exact hxy
      let I : AddSubgroup (ZMod (p ^ k)) := H.map (AddMonoidHom.fst (ZMod (p ^ k)) (ZMod p))
      obtain ⟨j, hjk, hI⟩ := addSubgroup_zmod_prime_pow p k I
      have hH_eq : H = Hsub p k j := by
        ext ⟨x, y⟩
        change (x, y) ∈ H ↔ x ∈ AddSubgroup.zmultiples ((p ^ (k - j) : ℕ) : ZMod (p ^ k)) ∧ True
        rw [and_true, ← hI]
        constructor
        · intro hxy; exact ⟨(x, y), hxy, rfl⟩
        · rintro ⟨⟨x', y'⟩, hx'y', rfl⟩
          have hdiff : ((0 : ZMod (p ^ k)), y - y') ∈ H := h0y (y - y')
          have hsum := H.add_mem hx'y' hdiff
          simpa using hsum
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exfalso
          apply hnc
          rw [hH_eq]
          obtain ⟨e⟩ := Hsub_equiv p k 0 hjk
          have hsub0 : ∀ x : ZMod (p ^ 0), x = 0 := fun x => by
            have hlt : x.val < 1 := by simpa using x.val_lt
            have hv : x.val = 0 := by omega
            rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]
          have e0 : ZMod p ≃+ Hsub p k 0 :=
            ({ toFun := fun y => (0, y)
               invFun := fun (_, y) => y
               left_inv := fun _ => rfl
               right_inv := fun (x, y) => Prod.ext (hsub0 x).symm rfl
               map_add' := fun _ _ => by ext <;> simp } : ZMod p ≃+ ZMod (p ^ 0) × ZMod p).trans e
          refine ⟨e0 1, fun x => ?_⟩
          refine ⟨((e0.symm x).val : ℤ), ?_⟩
          dsimp only
          rw [← map_zsmul]
          have h1 : ((e0.symm x).val : ℤ) • (1 : ZMod p) = e0.symm x := by
            simp [ZMod.natCast_zmod_val]
          rw [h1, AddEquiv.apply_symm_apply]
        · exact hpos
      exact ⟨j, ⟨hj1, hjk⟩, hH_eq.symm⟩
  · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
    obtain ⟨e⟩ := Hsub_equiv p k j hjk
    intro hcyc
    apply not_isAddCyclic_zmod_pow_prod p j hj1
    obtain ⟨g, hg⟩ := hcyc
    refine ⟨e.symm g, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hg (e x)
    exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩

/-! ### Section 5: Exact Formula for `S(ℤ/p^kℤ × ℤ/pℤ)` and `f(ℤ/p^kℤ × ℤ/pℤ)` -/

/-- Exact integer formula:
    `S(ℤ/p^kℤ × ℤ/pℤ) + p * (p - 1) = p^(k+1) * (p^2 - p + 1)` for all primes `p` and `k ≥ 1`. -/
theorem S_add_zmod_pow_prod_zmod (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    S_add (ZMod (p ^ k) × ZMod p) + p * (p - 1) = p ^ (k + 1) * (p ^ 2 - p + 1) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  rw [S_add_eq_card_add_noncyclic, noncyclic_subgroups_zmod_pow_prod]
  have hinj : Set.InjOn (Hsub p k) (↑(Finset.Icc 1 k) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
    obtain ⟨e₁⟩ := Hsub_equiv p k j₁ hj₁.2
    obtain ⟨e₂⟩ := Hsub_equiv p k j₂ hj₂.2
    have h1 : Nat.card (Hsub p k j₁) = p ^ (j₁ + 1) := by
      rw [← Nat.card_congr e₁.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
        ZMod.card, pow_succ]
    have h2 : Nat.card (Hsub p k j₂) = p ^ (j₂ + 1) := by
      rw [← Nat.card_congr e₂.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
        ZMod.card, pow_succ]
    rw [hEq] at h1
    have hpow := h1.symm.trans h2
    have := Nat.pow_right_injective hp.out.two_le hpow
    omega
  rw [Finset.sum_image hinj]
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      Nat.card (AddAut (Hsub p k j)) =
        if j = 1 then p * (p - 1) ^ 2 * (p + 1) else p ^ (j + 1) * (p - 1) ^ 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨e⟩ := Hsub_equiv p k j hj.2
    rw [← natCard_addAut_congr e]
    split_ifs with hj1
    · subst hj1
      rw [pow_one]
      exact natCard_addAut_zmod_prod_zmod p
    · exact natCard_addAut_zmod_pow_prod_zmod p j (by omega)
  rw [Finset.sum_congr rfl hterm]
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  rw [← Finset.add_sum_erase _ _ h1mem, if_pos rfl]
  have herase : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]
  have hrest : ∀ j ∈ Finset.Icc 2 k,
      (if j = 1 then p * (p - 1) ^ 2 * (p + 1) else p ^ (j + 1) * (p - 1) ^ 2) =
        p ^ (j + 1) * (p - 1) ^ 2 := by
    intro j hj; rw [Finset.mem_Icc] at hj; rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hrest]
  have hcardG : Fintype.card (ZMod (p ^ k) × ZMod p) = p ^ (k + 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, pow_succ]
  rw [hcardG]
  have hgeom : (∑ j ∈ Finset.Icc 2 k, ((p : ℤ) ^ (j + 1) * ((p : ℤ) - 1) ^ 2)) =
      ((p : ℤ) - 1) * ((p : ℤ) ^ (k + 2) - (p : ℤ) ^ 3) := by
    have hsub : ∀ m : ℕ, 1 ≤ m →
        (∑ j ∈ Finset.Icc 2 m, ((p : ℤ) ^ (j + 1) * ((p : ℤ) - 1) ^ 2)) =
          ((p : ℤ) - 1) * ((p : ℤ) ^ (m + 2) - (p : ℤ) ^ 3) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have : Finset.Icc 2 1 = ∅ := by decide
        rw [this, Finset.sum_empty]; ring
      | succ m hm ih =>
        have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hIcc, Finset.sum_insert hnot, ih]
        ring
    exact hsub k hk
  have hp2_ge : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  zify [hp.out.one_lt.le, hp2_ge]
  rw [hgeom]
  ring

/-- Main exact formula (Theorem 1):
    For every prime `p` and every `k ≥ 1`,
      `f(ℤ/p^kℤ × ℤ/pℤ) = p² - p + 1 - (p - 1) / p^k`. -/
theorem f_zmod_pow_mul_zmod (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    f (Multiplicative (ZMod (p ^ k) × ZMod p)) =
      ((p ^ 2 - p + 1 : ℕ) : ℚ) - ((p - 1 : ℕ) : ℚ) / (p ^ k : ℚ) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp_pos k).ne'⟩
  rw [f_multiplicative]
  have hS := S_add_zmod_pow_prod_zmod p k hk
  have hcard : Fintype.card (ZMod (p ^ k) × ZMod p) = p ^ (k + 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, pow_succ]
  rw [hcard]
  set A : ℕ := p ^ 2 - p + 1
  set B : ℕ := p - 1
  have hSq : (S_add (ZMod (p ^ k) × ZMod p) : ℚ) =
      (p : ℚ) ^ (k + 1) * (A : ℚ) - (p : ℚ) * (B : ℚ) := by
    have h1 := congrArg (Nat.cast (R := ℚ)) hS
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h1
    linarith
  rw [hSq]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hpkq : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hpq
  field_simp [hpq, hpkq]
  ring

/-- Specialization `p = 2`: `f(ℤ/2^kℤ × ℤ/2ℤ) = 3 - 1 / 2^k` for all `k ≥ 1`. -/
theorem f_two_pow_mul_two (k : ℕ) (hk : 1 ≤ k) :
    f (Multiplicative (ZMod (2 ^ k) × ZMod 2)) = 3 - 1 / (2 ^ k : ℚ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using f_zmod_pow_mul_zmod 2 k hk

/-! ### Section 6: Accumulation Points & Non-Discreteness of `Im(f)` -/

/-- For every prime `p`, `p² - p + 1` is an accumulation point of `ImF` in `ℝ`. -/
theorem accPt_prime_in_ImF (p : ℕ) [hp : Fact p.Prime] :
    AccPt ((p ^ 2 - p + 1 : ℕ) : ℝ) (Filter.principal ImF) := by
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt : (0 : ℝ) < (p - 1 : ℕ)))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p))
  let k' := max k 1
  have hk'1 : 1 ≤ k' := le_max_right k 1
  haveI : NeZero (p ^ k') := ⟨(pow_pos hp.out.pos k').ne'⟩
  let x : ℝ := (f (Multiplicative (ZMod (p ^ k') × ZMod p)) : ℝ)
  have hx_mem : x ∈ ImF :=
    ⟨Multiplicative (ZMod (p ^ k') × ZMod p), inferInstance, inferInstance, rfl⟩
  have hx_eq : x = ((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ k') := by
    simp only [x, f_zmod_pow_mul_zmod p k' hk'1]
    push_cast
    rfl
  have hdiff_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ k') :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt)
      (pow_pos (by exact_mod_cast hp.out.pos) k')
  have hx_ne : x ≠ ((p ^ 2 - p + 1 : ℕ) : ℝ) := by linarith
  have hdist : dist x ((p ^ 2 - p + 1 : ℕ) : ℝ) < ε := by
    rw [Real.dist_eq, hx_eq]
    have : ((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k' -
        ((p ^ 2 - p + 1 : ℕ) : ℝ) = -(((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') := by ring
    rw [this, abs_neg, abs_of_pos hdiff_pos]
    have hpow_le : (p : ℝ) ^ k ≤ (p : ℝ) ^ k' :=
      pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) (le_max_left k 1)
    have hinv : ((p : ℝ) ^ k')⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (pow_pos (by exact_mod_cast hp.out.pos) k) hpow_le
    rw [div_eq_mul_inv]
    calc ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k')⁻¹
        ≤ ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow]
      _ < ((p - 1 : ℕ) : ℝ) * (ε / ((p - 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left hk (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt)
      _ = ε := mul_div_cancel₀ ε (by exact_mod_cast (Nat.sub_pos_of_lt hp.out.one_lt).ne')
  exact ⟨x, hball hdist, hx_ne, hx_mem⟩

/-- `3` is an accumulation point of `ImF`. -/
theorem accPt_three_in_ImF : AccPt (3 : ℝ) (Filter.principal ImF) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using accPt_prime_in_ImF 2

/-! ### Section 7: Multiplicativity on Coprime Direct Products & Infinite Cantor–Bendixson Rank -/

/-- For coprime-order finite groups `G₁, G₂`, every subgroup of `G₁ × G₂` splits as `H₁.prod H₂`. -/
def subgroupProdEquivOfCoprime {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    Subgroup (G₁ × G₂) ≃ Subgroup G₁ × Subgroup G₂ where
  toFun H := (H.map (MonoidHom.fst G₁ G₂), H.map (MonoidHom.snd G₁ G₂))
  invFun P := P.1.prod P.2
  left_inv H := by
    have hbez : (1 : ℤ) = (Fintype.card G₁ : ℤ) * Nat.gcdA (Fintype.card G₁) (Fintype.card G₂) +
        (Fintype.card G₂ : ℤ) * Nat.gcdB (Fintype.card G₁) (Fintype.card G₂) := by
      have h := Nat.gcd_eq_gcd_ab (Fintype.card G₁) (Fintype.card G₂)
      rw [hcop.gcd_eq_one] at h
      simpa using h
    set a : ℤ := Nat.gcdA (Fintype.card G₁) (Fintype.card G₂)
    set b : ℤ := Nat.gcdB (Fintype.card G₁) (Fintype.card G₂)
    ext ⟨g₁, g₂⟩
    change (g₁, g₂) ∈ (H.map (MonoidHom.fst G₁ G₂)).prod (H.map (MonoidHom.snd G₁ G₂)) ↔
      (g₁, g₂) ∈ H
    simp only [Subgroup.mem_prod, Subgroup.mem_map, MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.exists]
    constructor
    · rintro ⟨⟨x₁, y₁, h₁, rfl⟩, ⟨x₂, y₂, h₂, rfl⟩⟩
      have hg1_pow : ∀ x : G₁, x ^ (Fintype.card G₁ : ℤ) = 1 := fun x => by
        rw [zpow_natCast, pow_card_eq_one]
      have hg2_pow : ∀ y : G₂, y ^ (Fintype.card G₂ : ℤ) = 1 := fun y => by
        rw [zpow_natCast, pow_card_eq_one]
      have hx_mem : (x₁, (1 : G₂)) ∈ H := by
        have hmem := H.zpow_mem h₁ ((Fintype.card G₂ : ℤ) * b)
        have hfst : x₁ ^ ((Fintype.card G₂ : ℤ) * b) = x₁ := by
          have hexp : (Fintype.card G₂ : ℤ) * b = 1 - (Fintype.card G₁ : ℤ) * a := by linarith
          rw [hexp, zpow_sub, zpow_one, zpow_mul, hg1_pow, one_zpow, inv_one, mul_one]
        have hsnd : y₁ ^ ((Fintype.card G₂ : ℤ) * b) = 1 := by
          rw [zpow_mul, hg2_pow, one_zpow]
        simpa [hfst, hsnd] using hmem
      have hy_mem : ((1 : G₁), y₂) ∈ H := by
        have hmem := H.zpow_mem h₂ ((Fintype.card G₁ : ℤ) * a)
        have hfst : x₂ ^ ((Fintype.card G₁ : ℤ) * a) = 1 := by
          rw [zpow_mul, hg1_pow, one_zpow]
        have hsnd : y₂ ^ ((Fintype.card G₁ : ℤ) * a) = y₂ := by
          have hexp : (Fintype.card G₁ : ℤ) * a = 1 - (Fintype.card G₂ : ℤ) * b := by linarith
          rw [hexp, zpow_sub, zpow_one, zpow_mul, hg2_pow, one_zpow, inv_one, mul_one]
        simpa [hfst, hsnd] using hmem
      simpa using H.mul_mem hx_mem hy_mem
    · intro h
      exact ⟨⟨g₁, g₂, h, rfl⟩, ⟨g₁, g₂, h, rfl⟩⟩
  right_inv := fun ⟨H₁, H₂⟩ => by
    apply Prod.ext
    · ext x
      simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_fst]
      exact ⟨fun ⟨⟨a, _⟩, ⟨ha, _⟩, h⟩ => h ▸ ha, fun hx => ⟨(x, 1), ⟨hx, H₂.one_mem⟩, rfl⟩⟩
    · ext y
      simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_snd]
      exact ⟨fun ⟨⟨_, b⟩, ⟨_, hb⟩, h⟩ => h ▸ hb, fun hy => ⟨(1, y), ⟨H₁.one_mem, hy⟩, rfl⟩⟩

/-- For coprime-order finite groups `H₁, H₂`, `MulAut (H₁ × H₂) ≃ MulAut H₁ × MulAut H₂`. -/
def mulAutProdEquivOfCoprime {H₁ H₂ : Type*} [Group H₁] [Group H₂] [Fintype H₁] [Fintype H₂]
    (hcop : Nat.Coprime (Fintype.card H₁) (Fintype.card H₂)) :
    MulAut (H₁ × H₂) ≃ MulAut H₁ × MulAut H₂ := by
  have h1_trivial : ∀ (φ : MulAut (H₁ × H₂)) (x : H₁), (φ (x, 1)).2 = 1 := by
    intro φ x
    have hpow1 : (φ (x, 1)).2 ^ Fintype.card H₁ = 1 := by
      have hx : (x, (1 : H₂)) ^ Fintype.card H₁ = (1, 1) := by
        ext
        · exact pow_card_eq_one
        · simp
      have h1 : φ ((x, (1 : H₂)) ^ Fintype.card H₁) = 1 := by
        rw [hx]; exact map_one φ
      rw [map_pow] at h1
      exact congrArg Prod.snd h1
    have hpow2 : (φ (x, 1)).2 ^ Fintype.card H₂ = 1 := pow_card_eq_one
    have hdvd1 : orderOf (φ (x, 1)).2 ∣ Fintype.card H₁ := orderOf_dvd_of_pow_eq_one hpow1
    have hdvd2 : orderOf (φ (x, 1)).2 ∣ Fintype.card H₂ := orderOf_dvd_of_pow_eq_one hpow2
    have hord1 : orderOf (φ (x, 1)).2 = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
    exact orderOf_eq_one_iff.mp hord1
  have h2_trivial : ∀ (φ : MulAut (H₁ × H₂)) (y : H₂), (φ (1, y)).1 = 1 := by
    intro φ y
    have hpow2 : (φ (1, y)).1 ^ Fintype.card H₂ = 1 := by
      have hy : ((1 : H₁), y) ^ Fintype.card H₂ = (1, 1) := by
        ext
        · simp
        · exact pow_card_eq_one
      have h1 : φ (((1 : H₁), y) ^ Fintype.card H₂) = 1 := by
        rw [hy]; exact map_one φ
      rw [map_pow] at h1
      exact congrArg Prod.fst h1
    have hpow1 : (φ (1, y)).1 ^ Fintype.card H₁ = 1 := pow_card_eq_one
    have hdvd1 : orderOf (φ (1, y)).1 ∣ Fintype.card H₁ := orderOf_dvd_of_pow_eq_one hpow1
    have hdvd2 : orderOf (φ (1, y)).1 ∣ Fintype.card H₂ := orderOf_dvd_of_pow_eq_one hpow2
    have hord1 : orderOf (φ (1, y)).1 = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
    exact orderOf_eq_one_iff.mp hord1
  exact
    { toFun := fun φ =>
        ({ toFun := fun x => (φ (x, 1)).1
           invFun := fun x => (φ.symm (x, 1)).1
           left_inv := fun x => by
             have hpair : ((φ (x, 1)).1, (1 : H₂)) = φ (x, 1) :=
               Prod.ext rfl (h1_trivial φ x).symm
             change (φ.symm ((φ (x, 1)).1, (1 : H₂))).1 = x
             rw [hpair, φ.symm_apply_apply]
           right_inv := fun x => by
             have hpair : ((φ.symm (x, 1)).1, (1 : H₂)) = φ.symm (x, 1) :=
               Prod.ext rfl (h1_trivial φ.symm x).symm
             change (φ ((φ.symm (x, 1)).1, (1 : H₂))).1 = x
             rw [hpair, φ.apply_symm_apply]
           map_mul' := fun x₁ x₂ => by
             have hmul : (x₁ * x₂, (1 : H₂)) = (x₁, 1) * (x₂, 1) := by ext <;> simp
             rw [hmul, map_mul]; rfl },
         { toFun := fun y => (φ (1, y)).2
           invFun := fun y => (φ.symm (1, y)).2
           left_inv := fun y => by
             have hpair : ((1 : H₁), (φ (1, y)).2) = φ (1, y) :=
               Prod.ext (h2_trivial φ y).symm rfl
             change (φ.symm ((1 : H₁), (φ (1, y)).2)).2 = y
             rw [hpair, φ.symm_apply_apply]
           right_inv := fun y => by
             have hpair : ((1 : H₁), (φ.symm (1, y)).2) = φ.symm (1, y) :=
               Prod.ext (h2_trivial φ.symm y).symm rfl
             change (φ ((1 : H₁), (φ.symm (1, y)).2)).2 = y
             rw [hpair, φ.apply_symm_apply]
           map_mul' := fun y₁ y₂ => by
             have hmul : ((1 : H₁), y₁ * y₂) = (1, y₁) * (1, y₂) := by ext <;> simp
             rw [hmul, map_mul]; rfl })
      invFun := fun (φ₁, φ₂) => MulEquiv.prodCongr φ₁ φ₂
      left_inv := fun φ => by
        ext ⟨x, y⟩
        · change (φ (x, 1)).1 = (φ (x, y)).1
          have hxy : (x, y) = (x, 1) * (1, y) := by ext <;> simp
          rw [hxy, map_mul, Prod.fst_mul, h2_trivial φ y, mul_one]
        · change (φ (1, y)).2 = (φ (x, y)).2
          have hxy : (x, y) = (x, 1) * (1, y) := by ext <;> simp
          rw [hxy, map_mul, Prod.snd_mul, h1_trivial φ x, one_mul]
      right_inv := fun (φ₁, φ₂) => by
        apply Prod.ext <;> ext x <;> rfl }

/-- Multiplicativity of `S` on coprime-order direct products. -/
theorem S_mul_coprime (G₁ G₂ : Type*) [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    S (G₁ × G₂) = S G₁ * S G₂ := by
  unfold S
  rw [Fintype.sum_equiv (subgroupProdEquivOfCoprime hcop) _
    (fun P : Subgroup G₁ × Subgroup G₂ => Nat.card (MulAut P.1) * Nat.card (MulAut P.2)) ?_]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    congr 1; ext H₁; rw [Finset.mul_sum]
  · intro H
    set H₁ := H.map (MonoidHom.fst G₁ G₂)
    set H₂ := H.map (MonoidHom.snd G₁ G₂)
    have hH : H = H₁.prod H₂ := ((subgroupProdEquivOfCoprime hcop).left_inv H).symm
    have hcopH : Nat.Coprime (Fintype.card H₁) (Fintype.card H₂) := by
      have hd1 : Fintype.card H₁ ∣ Fintype.card G₁ := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H₁
      have hd2 : Fintype.card H₂ ∣ Fintype.card G₂ := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H₂
      exact (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
    have eprod : (H : Type _) ≃* H₁ × H₂ :=
      (MulEquiv.subgroupCongr hH).trans
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
    rw [natCard_mulAut_congr eprod, Nat.card_congr (mulAutProdEquivOfCoprime hcopH), Nat.card_prod]
    rfl

/-- Multiplicativity of `f` on coprime-order direct products. -/
theorem f_mul_coprime (G₁ G₂ : Type*) [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    f (G₁ × G₂) = f G₁ * f G₂ := by
  unfold f
  rw [S_mul_coprime G₁ G₂ hcop, Fintype.card_prod]
  push_cast
  ring

lemma f_pos (H : Type*) [Group H] [Fintype H] : (0 : ℝ) < (f H : ℝ) := by
  have hSpos : 0 < S H := by
    unfold S
    have h1 : 0 < Nat.card (MulAut (⊥ : Subgroup H)) := Nat.card_pos
    have hle : Nat.card (MulAut (⊥ : Subgroup H)) ≤ ∑ K : Subgroup H, Nat.card (MulAut K) :=
      Finset.single_le_sum (f := fun K : Subgroup H => Nat.card (MulAut K))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⊥ : Subgroup H))
    exact lt_of_lt_of_le h1 hle
  have hcpos : 0 < Fintype.card H := Fintype.card_pos
  exact_mod_cast div_pos (Nat.cast_pos.mpr hSpos) (Nat.cast_pos.mpr hcpos)

/-- For every prime `p` and every finite group `H` with `p ∤ |H|`, `(p² - p + 1) * f(H)` is
    an accumulation point of `ImF`. -/
theorem accPt_mul_in_ImF (p : ℕ) [hp : Fact p.Prime] (H : Type) [Group H] [Fintype H]
    (hcop : Nat.Coprime p (Fintype.card H)) :
    AccPt (((p ^ 2 - p + 1 : ℕ) : ℝ) * (f H : ℝ)) (Filter.principal ImF) := by
  have hfH_pos : (0 : ℝ) < (f H : ℝ) := f_pos H
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  let ε' := ε / (f H : ℝ)
  have hε' : 0 < ε' := div_pos hε hfH_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos hε' (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt : (0 : ℝ) < (p - 1 : ℕ)))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p))
  let k' := max k 1
  have hk'1 : 1 ≤ k' := le_max_right k 1
  haveI : NeZero (p ^ k') := ⟨(pow_pos hp.out.pos k').ne'⟩
  let Gp := Multiplicative (ZMod (p ^ k') × ZMod p)
  have hcopG : Nat.Coprime (Fintype.card Gp) (Fintype.card H) := by
    have hcard : Fintype.card Gp = p ^ (k' + 1) := by
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card, ZMod.card, pow_succ]
    rw [hcard]
    exact hcop.pow_left (k' + 1)
  let x : ℝ := (f (Gp × H) : ℝ)
  have hx_mem : x ∈ ImF := ⟨Gp × H, inferInstance, inferInstance, rfl⟩
  have hx_eq : x = (((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') * (f H : ℝ) := by
    dsimp only [x, Gp]
    rw [f_mul_coprime _ H hcopG, f_zmod_pow_mul_zmod p k' hk'1]
    push_cast
    ring
  have hdiff_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ k') :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt)
      (pow_pos (by exact_mod_cast hp.out.pos) k')
  have hx_ne : x ≠ ((p ^ 2 - p + 1 : ℕ) : ℝ) * (f H : ℝ) := by
    rw [hx_eq]
    intro h
    have := mul_right_cancel₀ hfH_pos.ne' h
    linarith
  have hdist : dist x (((p ^ 2 - p + 1 : ℕ) : ℝ) * (f H : ℝ)) < ε := by
    rw [Real.dist_eq, hx_eq]
    have : (((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') * (f H : ℝ) -
        ((p ^ 2 - p + 1 : ℕ) : ℝ) * (f H : ℝ) =
        -((((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') * (f H : ℝ)) := by ring
    rw [this, abs_neg, abs_of_pos (mul_pos hdiff_pos hfH_pos)]
    have hpow_le : (p : ℝ) ^ k ≤ (p : ℝ) ^ k' :=
      pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) (le_max_left k 1)
    have hinv : ((p : ℝ) ^ k')⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (pow_pos (by exact_mod_cast hp.out.pos) k) hpow_le
    rw [div_eq_mul_inv]
    calc ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k')⁻¹ * (f H : ℝ)
        ≤ ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k)⁻¹ * (f H : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) hfH_pos.le
      _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k * (f H : ℝ) := by rw [inv_pow]
      _ < ((p - 1 : ℕ) : ℝ) * (ε' / ((p - 1 : ℕ) : ℝ)) * (f H : ℝ) :=
          mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hk (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt)) hfH_pos
      _ = ε := by
          rw [mul_div_cancel₀ ε' (by exact_mod_cast (Nat.sub_pos_of_lt hp.out.one_lt).ne')]
          exact div_mul_cancel₀ ε hfH_pos.ne'
  exact ⟨x, hball hdist, hx_ne, hx_mem⟩

/-- If `P` is a finite set of primes and `H` is a finite group with `|H|` coprime to every `p ∈ P`,
    then `(∏ p ∈ P, (p² - p + 1)) * f(H)` belongs to the `|P|`-th derived set `derivedSet^[P.card] ImF`. -/
theorem prod_primes_mem_derivedSet (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ (H : Type) [Group H] [Fintype H], (∀ p ∈ P, Nat.Coprime p (Fintype.card H)) →
      (∏ p ∈ P, ((p ^ 2 - p + 1 : ℕ) : ℝ)) * (f H : ℝ) ∈ derivedSet^[P.card] ImF := by
  induction P using Finset.induction_on with
  | empty =>
    intro H _ _ _
    simp only [Finset.prod_empty, one_mul, Finset.card_empty, Function.iterate_zero, id_eq]
    exact ⟨H, inferInstance, inferInstance, rfl⟩
  | @insert p s hp_not_mem ih =>
    intro H _ _ hcop
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p s)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.card_insert_of_notMem hp_not_mem, Function.iterate_succ_apply',
      Finset.prod_insert hp_not_mem]
    set c : ℝ := (∏ q ∈ s, ((q ^ 2 - q + 1 : ℕ) : ℝ)) * (f H : ℝ)
    have hc_pos : 0 < c := by
      apply mul_pos
      · apply Finset.prod_pos
        intro q hq
        have : 1 ≤ q ^ 2 - q + 1 := Nat.le_add_left 1 _
        exact_mod_cast (by omega : 0 < q ^ 2 - q + 1)
      · exact f_pos H
    rw [mul_assoc]
    change AccPt (((p ^ 2 - p + 1 : ℕ) : ℝ) * c) (Filter.principal (derivedSet^[s.card] ImF))
    rw [accPt_iff_frequently, Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    let ε' := ε / c
    have hε' : 0 < ε' := div_pos hε hc_pos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (div_pos hε' (by exact_mod_cast Nat.sub_pos_of_lt hp_prime.one_lt : (0 : ℝ) < (p - 1 : ℕ)))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt : (1 : ℝ) < p))
    let k' := max k 1
    have hk'1 : 1 ≤ k' := le_max_right k 1
    haveI : NeZero (p ^ k') := ⟨(pow_pos hp_prime.pos k').ne'⟩
    let Gp := Multiplicative (ZMod (p ^ k') × ZMod p)
    have hcard_Gp : Fintype.card Gp = p ^ (k' + 1) := by
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card, ZMod.card, pow_succ]
    have hcop_GpH : Nat.Coprime (Fintype.card Gp) (Fintype.card H) := by
      rw [hcard_Gp]
      exact (hcop p (Finset.mem_insert_self p s)).pow_left (k' + 1)
    have hcop_s : ∀ q ∈ s, Nat.Coprime q (Fintype.card (Gp × H)) := by
      intro q hq
      rw [Fintype.card_prod, hcard_Gp]
      apply Nat.Coprime.mul_right
      · have hne : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
        exact ((Nat.coprime_primes (hs_prime q hq) hp_prime).mpr hne).pow_right (k' + 1)
      · exact hcop q (Finset.mem_insert_of_mem hq)
    have hmem_ih := ih hs_prime (Gp × H) hcop_s
    let x : ℝ := (∏ q ∈ s, ((q ^ 2 - q + 1 : ℕ) : ℝ)) * (f (Gp × H) : ℝ)
    have hx_eq : x = (((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') * c := by
      dsimp only [x, c, Gp]
      rw [f_mul_coprime _ H hcop_GpH, f_zmod_pow_mul_zmod p k' hk'1]
      push_cast
      ring
    have hdiff_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ k') :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp_prime.one_lt)
        (pow_pos (by exact_mod_cast hp_prime.pos) k')
    have hx_ne : x ≠ ((p ^ 2 - p + 1 : ℕ) : ℝ) * c := by
      rw [hx_eq]
      intro h
      have := mul_right_cancel₀ hc_pos.ne' h
      linarith
    have hdist : dist x (((p ^ 2 - p + 1 : ℕ) : ℝ) * c) < ε := by
      rw [Real.dist_eq, hx_eq]
      have : (((p ^ 2 - p + 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') * c -
          ((p ^ 2 - p + 1 : ℕ) : ℝ) * c =
          -((((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ k') * c) := by ring
      rw [this, abs_neg, abs_of_pos (mul_pos hdiff_pos hc_pos)]
      have hpow_le : (p : ℝ) ^ k ≤ (p : ℝ) ^ k' :=
        pow_le_pow_right₀ (by exact_mod_cast hp_prime.one_lt.le) (le_max_left k 1)
      have hinv : ((p : ℝ) ^ k')⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (pow_pos (by exact_mod_cast hp_prime.pos) k) hpow_le
      rw [div_eq_mul_inv]
      calc ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k')⁻¹ * c
          ≤ ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k)⁻¹ * c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) hc_pos.le
        _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k * c := by rw [inv_pow]
        _ < ((p - 1 : ℕ) : ℝ) * (ε' / ((p - 1 : ℕ) : ℝ)) * c :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left hk (by exact_mod_cast Nat.sub_pos_of_lt hp_prime.one_lt)) hc_pos
        _ = ε := by
            rw [mul_div_cancel₀ ε' (by exact_mod_cast (Nat.sub_pos_of_lt hp_prime.one_lt).ne')]
            exact div_mul_cancel₀ ε hc_pos.ne'
    exact ⟨x, hball hdist, hx_ne, hmem_ih⟩

/-- Infinite Cantor–Bendixson rank: for every `r : ℕ`, the `r`-th derived set of `ImF` is nonempty. -/
theorem derivedSet_nonempty (r : ℕ) : (derivedSet^[r] ImF).Nonempty := by
  have hex : ∀ m : ℕ, ∃ P : Finset ℕ, P.card = m ∧ ∀ p ∈ P, p.Prime := by
    intro m
    induction m with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨P, hcard, hpr⟩ := ih
      let M := P.sup id + 1
      obtain ⟨q, hqM, hqp⟩ := Nat.exists_infinite_primes M
      have hq_not : q ∉ P := by
        intro hmem
        have : q ≤ P.sup id := Finset.le_sup (f := id) hmem
        omega
      refine ⟨insert q P, by rw [Finset.card_insert_of_notMem hq_not, hcard], fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxP
      · exact hqp
      · exact hpr x hxP
  obtain ⟨P, hcard, hpr⟩ := hex r
  have hmem := prod_primes_mem_derivedSet P hpr PUnit (fun p _ => by simp)
  rw [hcard] at hmem
  exact ⟨_, hmem⟩

/-! ### Section 8: Exact Values on `D₁₀` and `D₈`, `3 ∈ ImF`, and `¬ DiscreteTopology ImF` -/

/-- Exact automorphism group order of `DihedralGroup 5` (`D₁₀`): `|Aut(D₁₀)| = 20`. -/
lemma natCard_mulAut_dihedral_five : Nat.card (MulAut (DihedralGroup 5)) = 20 := by
  let T := (ZMod 5)ˣ × ZMod 5
  have hr_ord : ∀ g : DihedralGroup 5, orderOf g = 5 ↔ ∃ u : (ZMod 5)ˣ, g = DihedralGroup.r u.1 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro g; cases g with
    | r i =>
      constructor
      · intro h
        have hi0 : i ≠ 0 := by
          intro h0; subst h0; rw [show DihedralGroup.r (0 : ZMod 5) = 1 from rfl, orderOf_one] at h
          omega
        exact ⟨Units.mk0 i hi0, rfl⟩
      · rintro ⟨u, hu⟩
        have hiu : i = u.1 := DihedralGroup.r.inj hu
        subst hiu
        rw [orderOf_eq_iff (by decide)]
        refine ⟨by rw [DihedralGroup.r_pow, ZMod.natCast_self, mul_zero]; rfl, fun m hm1 hm2 => ?_⟩
        intro hpow
        rw [DihedralGroup.r_pow] at hpow
        have hmi : (u : ZMod 5) * (m : ZMod 5) = 0 := DihedralGroup.r.inj hpow
        have hm0 : (m : ZMod 5) = 0 := (mul_eq_zero.mp hmi).resolve_left u.ne_zero
        have hdvd : 5 ∣ m := (ZMod.natCast_zmod_eq_zero_iff_dvd m 5).mp hm0
        have := Nat.le_of_dvd hm2 hdvd
        omega
    | sr i =>
      constructor
      · intro h
        have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by simp [sq]
        have hdvd := orderOf_dvd_of_pow_eq_one h2
        rw [h] at hdvd; norm_num at hdvd
      · rintro ⟨u, hu⟩; cases hu
  have hsr_ord : ∀ g : DihedralGroup 5, orderOf g = 2 ↔ ∃ v : ZMod 5, g = DihedralGroup.sr v := by
    intro g; cases g with
    | r i =>
      constructor
      · intro h
        have h5 : (DihedralGroup.r i) ^ 5 = 1 := by
          rw [DihedralGroup.r_pow, ZMod.natCast_self, mul_zero]; rfl
        have hdvd := orderOf_dvd_of_pow_eq_one h5
        rw [h] at hdvd; norm_num at hdvd
      · rintro ⟨v, hv⟩; cases hv
    | sr i =>
      constructor
      · intro _; exact ⟨i, rfl⟩
      · intro _
        rw [orderOf_eq_iff (by decide)]
        refine ⟨by simp [sq], fun m hm1 hm2 => ?_⟩
        have hm : m = 1 := by omega
        subst hm; rw [pow_one]; change DihedralGroup.sr i ≠ DihedralGroup.r 0; intro h; cases h
  let mkAut : T → MulAut (DihedralGroup 5) := fun ⟨u, v⟩ =>
    { toFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (u.1 * i)
        | DihedralGroup.sr i => DihedralGroup.sr (v + u.1 * i)
      invFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * i)
        | DihedralGroup.sr i => DihedralGroup.sr (((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (i - v))
      left_inv := fun g => by
        cases g with
        | r i => simp only [← mul_assoc, Units.inv_mul, one_mul]
        | sr i => simp only [add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun g => by
        cases g with
        | r i => simp only [← mul_assoc, Units.mul_inv, one_mul]
        | sr i =>
          have h1 : (u : ZMod 5) * (((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * (i - v)) = i - v := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
          simp only [h1, add_sub_cancel]
      map_mul' := fun g₁ g₂ => by
        cases g₁ <;> cases g₂ <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring }
  let e : MulAut (DihedralGroup 5) ≃ T :=
    { toFun := fun φ =>
        have h5 : orderOf (φ (DihedralGroup.r 1)) = 5 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        have h2 : orderOf (φ (DihedralGroup.sr 0)) = 2 := by
          rw [φ.orderOf_eq]; exact (hsr_ord (DihedralGroup.sr 0)).mpr ⟨0, rfl⟩
        (Classical.choose ((hr_ord _).mp h5), Classical.choose ((hsr_ord _).mp h2))
      invFun := mkAut
      left_inv := fun φ => by
        have h5 : orderOf (φ (DihedralGroup.r 1)) = 5 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        have h2 : orderOf (φ (DihedralGroup.sr 0)) = 2 := by
          rw [φ.orderOf_eq]; exact (hsr_ord (DihedralGroup.sr 0)).mpr ⟨0, rfl⟩
        set u := Classical.choose ((hr_ord _).mp h5)
        set v := Classical.choose ((hsr_ord _).mp h2)
        have hu : φ (DihedralGroup.r 1) = DihedralGroup.r u.1 :=
          Classical.choose_spec ((hr_ord _).mp h5)
        have hv : φ (DihedralGroup.sr 0) = DihedralGroup.sr v :=
          Classical.choose_spec ((hsr_ord _).mp h2)
        have hri : ∀ i : ZMod 5, φ (DihedralGroup.r i) = DihedralGroup.r (u.1 * i) := by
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
        · have hv := Classical.choose_spec ((hsr_ord (mkAut (u, v) (DihedralGroup.sr 0))).mp
            (by rw [(mkAut (u, v)).orderOf_eq]; exact (hsr_ord _).mpr ⟨0, rfl⟩))
          change DihedralGroup.sr (v + u.1 * 0) = _ at hv
          rw [mul_zero, add_zero] at hv
          exact (DihedralGroup.sr.inj hv).symm }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- Every proper subgroup of `DihedralGroup 5` is cyclic, so `⊤` is its unique noncyclic subgroup. -/
lemma noncyclic_subgroups_dihedral_five :
    Finset.univ.filter (fun H : Subgroup (DihedralGroup 5) => ¬ IsCyclic H) = {⊤} := by
  ext H
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hnc
    have hdvd : Nat.card H ∣ 10 := by
      have h := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_eq_fintype_card (α := DihedralGroup 5), DihedralGroup.card] at h
      exact h
    have hpos : 0 < Nat.card H := Nat.card_pos
    by_cases h10 : Nat.card H = 10
    · exact Subgroup.eq_top_of_card_eq H (by rw [h10, Nat.card_eq_fintype_card, DihedralGroup.card])
    · exfalso; apply hnc
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 5 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        have hq_le : q ≤ 10 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with h1 | h2 | h5
      · haveI : Subsingleton H :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card h2
      · haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
        exact isCyclic_of_prime_card h5
  · rintro rfl hcyc
    obtain ⟨g, hg⟩ := hcyc
    have hcomm : ∀ x y : (⊤ : Subgroup (DihedralGroup 5)), x * y = y * x := by
      intro x y
      obtain ⟨m, rfl⟩ := hg x
      obtain ⟨n, rfl⟩ := hg y
      rw [← zpow_add, add_comm, zpow_add]
    have hne := congrArg Subtype.val
      (hcomm ⟨DihedralGroup.r 1, trivial⟩ ⟨DihedralGroup.sr 0, trivial⟩)
    revert hne; decide

/-- `f(D₁₀) = 3`. -/
theorem f_dihedral_five : f (DihedralGroup 5) = 3 := by
  unfold f
  rw [S_eq_card_add_noncyclic, noncyclic_subgroups_dihedral_five, Finset.sum_singleton]
  have htop : Nat.card (MulAut (⊤ : Subgroup (DihedralGroup 5))) = 20 := by
    rw [natCard_mulAut_congr Subgroup.topEquiv, natCard_mulAut_dihedral_five]
  rw [htop, DihedralGroup.card]
  norm_num

/-- `3 ∈ ImF`. -/
theorem three_mem_ImF : (3 : ℝ) ∈ ImF :=
  ⟨DihedralGroup 5, inferInstance, inferInstance, by rw [f_dihedral_five]; norm_num⟩

/-- **Main Refutation (Remark 3.4 of arXiv:2611.34371):**
    `Im(f)` is NOT discrete in `[1, ∞)` (equivalently `¬ DiscreteTopology ImF`). -/
theorem not_discrete_ImF : ¬ DiscreteTopology ImF := by
  intro hdisc
  have hopen : IsOpen ({⟨(3 : ℝ), three_mem_ImF⟩} : Set ImF) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_eq⟩ := hopen
  have h3U : (3 : ℝ) ∈ U := by
    have : (⟨(3 : ℝ), three_mem_ImF⟩ : ImF) ∈ Subtype.val ⁻¹' U := by
      rw [hU_eq]; rfl
    exact this
  have hacc := accPt_three_in_ImF
  rw [accPt_iff_frequently, Filter.frequently_iff] at hacc
  obtain ⟨x, hxU, hxne, hxIm⟩ := hacc (hU_open.mem_nhds h3U)
  have hmem : (⟨x, hxIm⟩ : ImF) ∈ Subtype.val ⁻¹' U := hxU
  rw [hU_eq, Set.mem_singleton_iff] at hmem
  exact hxne (congrArg Subtype.val hmem)

/-! ### Section 9: Correction to Table 1 of arXiv:2611.34371 (`f(D₈) = 7/2`, not `11/4`) -/

/-- Exact automorphism group order of `DihedralGroup 4` (`D₈`): `|Aut(D₈)| = 8`. -/
lemma natCard_mulAut_dihedral_four : Nat.card (MulAut (DihedralGroup 4)) = 8 := by
  let T := (ZMod 4)ˣ × ZMod 4
  have hr_ord : ∀ g : DihedralGroup 4, orderOf g = 4 ↔ ∃ u : (ZMod 4)ˣ, g = DihedralGroup.r u.1 := by
    intro g; cases g with
    | r i =>
      fin_cases i
      · constructor
        · intro h
          change orderOf (DihedralGroup.r (0 : ZMod 4)) = 4 at h
          rw [show DihedralGroup.r (0 : ZMod 4) = 1 from rfl, orderOf_one] at h; omega
        · rintro ⟨u, hu⟩; have := DihedralGroup.r.inj hu; fin_cases u <;> cases this
      · constructor
        · intro _; exact ⟨1, rfl⟩
        · intro _; rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩
          interval_cases m <;> decide
      · constructor
        · intro h
          change orderOf (DihedralGroup.r (2 : ZMod 4)) = 4 at h
          have h2 : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by decide
          have hdvd := orderOf_dvd_of_pow_eq_one h2
          rw [h] at hdvd; norm_num at hdvd
        · rintro ⟨u, hu⟩; have := DihedralGroup.r.inj hu; fin_cases u <;> cases this
      · constructor
        · intro _; exact ⟨-1, rfl⟩
        · intro _; rw [orderOf_eq_iff (by decide)]; refine ⟨by decide, fun m hm1 hm2 => ?_⟩
          interval_cases m <;> decide
    | sr i =>
      constructor
      · intro h
        have h2 : (DihedralGroup.sr i) ^ 2 = 1 := by simp [sq]
        have hdvd := orderOf_dvd_of_pow_eq_one h2
        rw [h] at hdvd; norm_num at hdvd
      · rintro ⟨u, hu⟩; cases hu
  have hsr_char : ∀ (φ : MulAut (DihedralGroup 4)), ∃ v : ZMod 4, φ (DihedralGroup.sr 0) = DihedralGroup.sr v := by
    intro φ
    have hord2 : orderOf (φ (DihedralGroup.sr 0)) = 2 := by
      rw [φ.orderOf_eq, orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm1 hm2 => ?_⟩
      have hm : m = 1 := by omega
      subst hm; decide
    have hnot_r2 : φ (DihedralGroup.sr 0) ≠ DihedralGroup.r 2 := by
      intro hEq
      have hcomm : φ (DihedralGroup.sr 0) * φ (DihedralGroup.r 1) =
          φ (DihedralGroup.r 1) * φ (DihedralGroup.sr 0) := by
        rw [hEq]
        cases φ (DihedralGroup.r 1) with
        | r j => simp [DihedralGroup.r_mul_r, add_comm]
        | sr j =>
          fin_cases j <;> decide
      have := φ.injective (by simpa only [← map_mul] using hcomm)
      revert this; decide
    cases h : φ (DihedralGroup.sr 0) with
    | sr v => exact ⟨v, rfl⟩
    | r i =>
      rw [h] at hord2 hnot_r2
      fin_cases i
      · change orderOf (DihedralGroup.r (0 : ZMod 4)) = 2 at hord2
        rw [show DihedralGroup.r (0 : ZMod 4) = 1 from rfl, orderOf_one] at hord2; omega
      · have h4 : orderOf (DihedralGroup.r (1 : ZMod 4)) = 4 := (hr_ord _).mpr ⟨1, rfl⟩
        change orderOf (DihedralGroup.r (1 : ZMod 4)) = 2 at hord2; omega
      · exact absurd rfl hnot_r2
      · have h4 : orderOf (DihedralGroup.r (3 : ZMod 4)) = 4 := (hr_ord _).mpr ⟨-1, rfl⟩
        change orderOf (DihedralGroup.r (3 : ZMod 4)) = 2 at hord2; omega
  let mkAut : T → MulAut (DihedralGroup 4) := fun ⟨u, v⟩ =>
    { toFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (u.1 * i)
        | DihedralGroup.sr i => DihedralGroup.sr (v + u.1 * i)
      invFun := fun g => match g with
        | DihedralGroup.r i => DihedralGroup.r (((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) * i)
        | DihedralGroup.sr i => DihedralGroup.sr (((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) * (i - v))
      left_inv := fun g => by
        cases g with
        | r i => simp [← mul_assoc]
        | sr i => simp only [add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun g => by
        cases g with
        | r i => simp [← mul_assoc]
        | sr i =>
          have h1 : (u : ZMod 4) * (((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) * (i - v)) = i - v := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
          simp [h1]
      map_mul' := fun g₁ g₂ => by
        cases g₁ <;> cases g₂ <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring }
  let e : MulAut (DihedralGroup 4) ≃ T :=
    { toFun := fun φ =>
        have h4 : orderOf (φ (DihedralGroup.r 1)) = 4 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        (Classical.choose ((hr_ord _).mp h4), Classical.choose (hsr_char φ))
      invFun := mkAut
      left_inv := fun φ => by
        have h4 : orderOf (φ (DihedralGroup.r 1)) = 4 := by
          rw [φ.orderOf_eq]; exact (hr_ord (DihedralGroup.r 1)).mpr ⟨1, rfl⟩
        set u := Classical.choose ((hr_ord _).mp h4)
        set v := Classical.choose (hsr_char φ)
        have hu : φ (DihedralGroup.r 1) = DihedralGroup.r u.1 :=
          Classical.choose_spec ((hr_ord _).mp h4)
        have hv : φ (DihedralGroup.sr 0) = DihedralGroup.sr v :=
          Classical.choose_spec (hsr_char φ)
        have hri : ∀ i : ZMod 4, φ (DihedralGroup.r i) = DihedralGroup.r (u.1 * i) := by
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

/-- The two Klein four-subgroups `V_even`, `V_odd` of `DihedralGroup 4` (`D₈`). -/
def V_even : Subgroup (DihedralGroup 4) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := by left; rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

def V_odd : Subgroup (DihedralGroup 4) where
  carrier := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 1, DihedralGroup.sr 3}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := by left; rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

lemma V_even_equiv : Nonempty ((V_even : Type) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let f1 : V_even → Multiplicative (ZMod 2 × ZMod 2) := fun ⟨g, _⟩ =>
    match g with
    | DihedralGroup.r 0 => Multiplicative.ofAdd (0, 0)
    | DihedralGroup.r 2 => Multiplicative.ofAdd (1, 0)
    | DihedralGroup.sr 0 => Multiplicative.ofAdd (0, 1)
    | _ => Multiplicative.ofAdd (1, 1)
  let f2 : Multiplicative (ZMod 2 × ZMod 2) → V_even := fun x =>
    match Multiplicative.toAdd x with
    | (0, 0) => ⟨DihedralGroup.r 0, by simp [V_even]⟩
    | (1, 0) => ⟨DihedralGroup.r 2, by simp [V_even]⟩
    | (0, 1) => ⟨DihedralGroup.sr 0, by simp [V_even]⟩
    | (1, 1) => ⟨DihedralGroup.sr 2, by simp [V_even]⟩
  refine ⟨{
    toFun := f1
    invFun := f2
    left_inv := fun ⟨g, hg⟩ => by rcases hg with rfl | rfl | rfl | rfl <;> rfl
    right_inv := fun x => by
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide }⟩

lemma V_odd_equiv : Nonempty ((V_odd : Type) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let f1 : V_odd → Multiplicative (ZMod 2 × ZMod 2) := fun ⟨g, _⟩ =>
    match g with
    | DihedralGroup.r 0 => Multiplicative.ofAdd (0, 0)
    | DihedralGroup.r 2 => Multiplicative.ofAdd (1, 0)
    | DihedralGroup.sr 1 => Multiplicative.ofAdd (0, 1)
    | _ => Multiplicative.ofAdd (1, 1)
  let f2 : Multiplicative (ZMod 2 × ZMod 2) → V_odd := fun x =>
    match Multiplicative.toAdd x with
    | (0, 0) => ⟨DihedralGroup.r 0, by simp [V_odd]⟩
    | (1, 0) => ⟨DihedralGroup.r 2, by simp [V_odd]⟩
    | (0, 1) => ⟨DihedralGroup.sr 1, by simp [V_odd]⟩
    | (1, 1) => ⟨DihedralGroup.sr 3, by simp [V_odd]⟩
  refine ⟨{
    toFun := f1
    invFun := f2
    left_inv := fun ⟨g, hg⟩ => by rcases hg with rfl | rfl | rfl | rfl <;> rfl
    right_inv := fun x => by
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide }⟩

/-- The noncyclic subgroups of `D₈` are precisely `{V_even, V_odd, ⊤}`. -/
lemma noncyclic_subgroups_dihedral_four :
    Finset.univ.filter (fun H : Subgroup (DihedralGroup 4) => ¬ IsCyclic H) =
      {V_even, V_odd, ⊤} := by
  ext H
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hnc
    have hdvd : Nat.card H ∣ 8 := by
      have h := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_eq_fintype_card (α := DihedralGroup 4), DihedralGroup.card] at h
      exact h
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 8 := by
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 0 < q := by nlinarith
      have hq_le : q ≤ 8 := by nlinarith
      interval_cases q <;> omega
    rcases hcases with h1 | h2 | h4 | h8
    · exfalso; apply hnc
      haveI : Subsingleton H :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, h1])
      exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
    · exfalso; apply hnc
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card h2
    · have hr1 : DihedralGroup.r 1 ∉ H := by
        intro hmem; apply hnc
        have hsub : Subgroup.zpowers (⟨DihedralGroup.r 1, hmem⟩ : H) = ⊤ := by
          refine Subgroup.eq_top_of_card_eq _ ?_
          rw [Nat.card_zpowers, Subgroup.orderOf_mk, h4]
          rw [orderOf_eq_iff (by decide)]
          refine ⟨by decide, fun m hm1 hm2 => ?_⟩
          interval_cases m <;> decide
        refine ⟨⟨DihedralGroup.r 1, hmem⟩, fun x => ?_⟩
        have hx : x ∈ Subgroup.zpowers (⟨DihedralGroup.r 1, hmem⟩ : H) := hsub.symm ▸ trivial
        exact Subgroup.mem_zpowers_iff.mp hx
      have hr3 : DihedralGroup.r 3 ∉ H := by
        intro hmem; apply hr1
        have : (DihedralGroup.r (3 : ZMod 4))⁻¹ = DihedralGroup.r 1 := by decide
        rw [← this]; exact H.inv_mem hmem
      have hno01 : ¬ (DihedralGroup.sr 0 ∈ H ∧ DihedralGroup.sr 1 ∈ H) := by
        rintro ⟨h0, h1⟩; apply hr1
        have : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by decide
        rw [← this]; exact H.mul_mem h0 h1
      have hno03 : ¬ (DihedralGroup.sr 0 ∈ H ∧ DihedralGroup.sr 3 ∈ H) := by
        rintro ⟨h0, h3⟩; apply hr3
        have : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 3 = DihedralGroup.r 3 := by decide
        rw [← this]; exact H.mul_mem h0 h3
      have hno21 : ¬ (DihedralGroup.sr 2 ∈ H ∧ DihedralGroup.sr 1 ∈ H) := by
        rintro ⟨h2, h1⟩; apply hr3
        have : DihedralGroup.sr (2 : ZMod 4) * DihedralGroup.sr 1 = DihedralGroup.r 3 := by decide
        rw [← this]; exact H.mul_mem h2 h1
      have hno23 : ¬ (DihedralGroup.sr 2 ∈ H ∧ DihedralGroup.sr 3 ∈ H) := by
        rintro ⟨h2, h3⟩; apply hr1
        have : DihedralGroup.sr (2 : ZMod 4) * DihedralGroup.sr 3 = DihedralGroup.r 1 := by decide
        rw [← this]; exact H.mul_mem h2 h3
      by_cases hev : DihedralGroup.sr 0 ∈ H ∨ DihedralGroup.sr 2 ∈ H
      · left
        have hle : H ≤ V_even := by
          intro g hg
          cases g with
          | r i =>
            fin_cases i
            · simp [V_even]
            · exact absurd hg hr1
            · simp [V_even]
            · exact absurd hg hr3
          | sr i =>
            fin_cases i
            · simp [V_even]
            · rcases hev with h0 | h2
              · exact absurd ⟨h0, hg⟩ hno01
              · exact absurd ⟨h2, hg⟩ hno21
            · simp [V_even]
            · rcases hev with h0 | h2
              · exact absurd ⟨h0, hg⟩ hno03
              · exact absurd ⟨h2, hg⟩ hno23
        have hcard_ev : Nat.card V_even = 4 := by
          obtain ⟨e⟩ := V_even_equiv
          rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
            Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_ev, h4])
      · right; left
        push_neg at hev
        have hle : H ≤ V_odd := by
          intro g hg
          cases g with
          | r i =>
            fin_cases i
            · simp [V_odd]
            · exact absurd hg hr1
            · simp [V_odd]
            · exact absurd hg hr3
          | sr i =>
            fin_cases i
            · exact absurd hg hev.1
            · simp [V_odd]
            · exact absurd hg hev.2
            · simp [V_odd]
        have hcard_odd : Nat.card V_odd = 4 := by
          obtain ⟨e⟩ := V_odd_equiv
          rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
            Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_odd, h4])
    · right; right
      exact Subgroup.eq_top_of_card_eq H (by rw [h8, Nat.card_eq_fintype_card, DihedralGroup.card])
  · rintro (rfl | rfl | rfl) hcyc
    · obtain ⟨e⟩ := V_even_equiv
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply not_isAddCyclic_zmod_pow_prod 2 1 le_rfl
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨Multiplicative.toAdd (e g), fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (e.symm (Multiplicative.ofAdd x))
      refine ⟨m, ?_⟩
      have := congrArg (fun z => Multiplicative.toAdd (e z)) hm
      simpa using this
    · obtain ⟨e⟩ := V_odd_equiv
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply not_isAddCyclic_zmod_pow_prod 2 1 le_rfl
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨Multiplicative.toAdd (e g), fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (e.symm (Multiplicative.ofAdd x))
      refine ⟨m, ?_⟩
      have := congrArg (fun z => Multiplicative.toAdd (e z)) hm
      simpa using this
    · obtain ⟨g, hg⟩ := hcyc
      have hcomm : ∀ x y : (⊤ : Subgroup (DihedralGroup 4)), x * y = y * x := by
        intro x y
        obtain ⟨m, rfl⟩ := hg x
        obtain ⟨n, rfl⟩ := hg y
        rw [← zpow_add, add_comm, zpow_add]
      have hne := congrArg Subtype.val
        (hcomm ⟨DihedralGroup.r 1, trivial⟩ ⟨DihedralGroup.sr 0, trivial⟩)
      revert hne; decide

/-- Correction to Section 3 & Table 1 of `arXiv:2611.34371`: `f(D₈) = 7 / 2` (not `11 / 4`). -/
theorem f_dihedral_four : f (DihedralGroup 4) = 7 / 2 := by
  unfold f
  rw [S_eq_card_add_noncyclic, noncyclic_subgroups_dihedral_four]
  have hne1 : V_even ≠ V_odd := by
    intro h
    have : DihedralGroup.sr 0 ∈ V_odd := h ▸ (by simp [V_even])
    revert this; simp [V_odd]; decide
  have hne2 : V_even ≠ ⊤ := by
    intro h
    have : DihedralGroup.r 1 ∈ V_even := h.symm ▸ trivial
    revert this; simp [V_even]; decide
  have hne3 : V_odd ≠ ⊤ := by
    intro h
    have : DihedralGroup.r 1 ∈ V_odd := h.symm ▸ trivial
    revert this; simp [V_odd]; decide
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hV4 : Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 2))) = 6 := by
    have e : AddAut (ZMod 2 × ZMod 2) ≃ MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
      { toFun := fun φ =>
          { toFun := fun x => Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
            invFun := fun x => Multiplicative.ofAdd (φ.symm (Multiplicative.toAdd x))
            left_inv := fun x => by simp
            right_inv := fun x => by simp
            map_mul' := fun x y => by change Multiplicative.ofAdd (φ (_ + _)) = _; rw [map_add]; rfl }
        invFun := fun ψ =>
          { toFun := fun x => Multiplicative.toAdd (ψ (Multiplicative.ofAdd x))
            invFun := fun x => Multiplicative.toAdd (ψ.symm (Multiplicative.ofAdd x))
            left_inv := fun x => by simp
            right_inv := fun x => by simp
            map_add' := fun x y => by change Multiplicative.toAdd (ψ (_ * _)) = _; rw [map_mul]; rfl }
        left_inv := fun φ => by ext ⟨a, b⟩ <;> rfl
        right_inv := fun ψ => by ext ⟨a, b⟩ <;> rfl }
    rw [← Nat.card_congr e, natCard_addAut_zmod_prod_zmod 2]
    norm_num
  have hev : Nat.card (MulAut V_even) = 6 := by
    obtain ⟨e⟩ := V_even_equiv
    rw [natCard_mulAut_congr e, hV4]
  have hodd : Nat.card (MulAut V_odd) = 6 := by
    obtain ⟨e⟩ := V_odd_equiv
    rw [natCard_mulAut_congr e, hV4]
  have htop : Nat.card (MulAut (⊤ : Subgroup (DihedralGroup 4))) = 8 := by
    rw [natCard_mulAut_congr Subgroup.topEquiv, natCard_mulAut_dihedral_four]
  rw [hev, hodd, htop, DihedralGroup.card]
  norm_num

end GaussGroupF
