import GaussGroupF.Embedding

/-!
# Classification of Finite Abelian Groups with `f(G) < 3` (Theorem D)

This module proves:
* `S_add_abelian_pgroup_lower_bound`: For any finite abelian `p`-group `P` (`|P| = p^n`),
  `S_add P ≥ |P| + (|P| - 1) * (|Ω₁(P)| - p)`.
* `f_abelian_pgroup_ge`: A direct, Hillar–Rhea-free proof of `[FT23, Theorem 1.4]` showing
  that for any finite noncyclic abelian `p`-group `P`,
  `f(Multiplicative P) ≥ 1 + (p + 1)(p - 1)² / p ≥ 5 / 2` (and `> 3` whenever `p ≥ 3`
  or `|Ω₁(P)| ≥ p³`).
* `f_abelian_2group_lt_three`: Every finite abelian `2`-group `P` with `f(Multiplicative P) < 3`
  is either cyclic or isomorphic to `ℤ/2^kℤ × ℤ/2ℤ` for some `k ≥ 1`.
* `f_abelian_lt_three`: Every finite abelian group `G` with `f(G) < 3` is either cyclic (`f(G) = 1`)
  or isomorphic to `(ℤ/2^kℤ × ℤ/2ℤ) × ℤ/mℤ` with `k ≥ 1` and `m` odd (`f(G) = 3 - 2^{-k}`).
* `accPt_three_in_ImFAbelian`, `no_accPt_ImFAbelian_lt_three`: `3` is an accumulation point of
  `ImFAbelian`, and no `x < 3` is an accumulation point of `ImFAbelian`.
-/

namespace GaussGroupF

open scoped BigOperators DirectSum
open Classical

local instance finiteSubgroupAC (G : Type*) [Group G] [Fintype G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

local instance finiteAddSubgroupAC (A : Type*) [AddGroup A] [Fintype A] : Finite (AddSubgroup A) :=
  Finite.of_injective (fun H : AddSubgroup A => (H : Set A)) SetLike.coe_injective

noncomputable local instance fintypeSubgroupAC (G : Type*) [Group G] [Fintype G] :
    Fintype (Subgroup G) := Fintype.ofFinite _

noncomputable local instance fintypeAddSubgroupAC (A : Type*) [AddGroup A] [Fintype A] :
    Fintype (AddSubgroup A) := Fintype.ofFinite _

/-- `f` is invariant under group isomorphism `e : G₁ ≃* G₂`. -/
lemma f_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (e : G₁ ≃* G₂) : f G₁ = f G₂ := by
  unfold f S
  let eSub : Subgroup G₁ ≃ Subgroup G₂ :=
    { toFun := fun H => H.map e.toMonoidHom
      invFun := fun K => K.map e.symm.toMonoidHom
      left_inv := fun H => by
        ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩; rw [e.symm_apply_apply] at hy; exact hy ▸ hz
        · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      right_inv := fun K => by
        ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, hx⟩; rw [e.apply_symm_apply] at hx; exact hx ▸ hz
        · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩ }
  have hS : ∑ H : Subgroup G₁, Nat.card (MulAut H) = ∑ H : Subgroup G₂, Nat.card (MulAut H) := by
    refine Fintype.sum_equiv eSub _ _ (fun H => ?_)
    let eH : H ≃* (H.map e.toMonoidHom) :=
      { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨e.symm y.1, by
          obtain ⟨z, hz, hzy⟩ := y.2
          change e z = y.1 at hzy
          rw [← hzy, e.symm_apply_apply]; exact hz⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x₁ x₂ => Subtype.ext (e.map_mul x₁.1 x₂.1) }
    exact natCard_mulAut_congr eH
  rw [hS, Fintype.card_congr e.toEquiv]

/-- Canonical isomorphism `Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B`. -/
private def mulProdEquiv (A B : Type*) [AddGroup A] [AddGroup B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
              Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-! ### Section 1: Universal Embedding Lower Bound for Finite Abelian `p`-Groups -/

/-- Exact count of injective homomorphisms `ZMod (p^c) × ZMod p ↪ P` for a finite abelian `p`-group `P`. -/
lemma natCard_inj_zmod_pow_mul_zmod {P : Type*} [AddCommGroup P] [Fintype P] {p n c : ℕ}
    [hp : Fact p.Prime] (_hcard : Fintype.card P = p ^ n) (hc : 1 ≤ c) :
    Nat.card {φ : ZMod (p ^ c) × ZMod p →+ P // Function.Injective φ} =
      (Finset.univ.filter (fun u : P => addOrderOf u = p ^ c)).card *
        (Nat.card (torsionSubgroup P p) - p) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
  let U := {u : P // addOrderOf u = p ^ c}
  let V (u : U) := {v : P // p • v = 0 ∧ v ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • u.1)}
  have hu_pc : ∀ u : U, (p ^ c) • u.1 = 0 := fun u => addOrderOf_dvd_iff_nsmul_eq_zero.mp u.2.dvd
  have hu_pcm1 : ∀ u : U, (p ^ (c - 1)) • u.1 ≠ 0 := fun u h0 => by
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [u.2] at hdvd
    have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
    have hlt : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  have hφ_eval : ∀ (φ : ZMod (p ^ c) × ZMod p →+ P) (x : ZMod (p ^ c)) (y : ZMod p),
      φ (x, y) = x.val • φ (1, 0) + y.val • φ (0, 1) := by
    intro φ x y
    have hxy : (x, y) = x.val • ((1 : ZMod (p ^ c)), (0 : ZMod p)) +
        y.val • ((0 : ZMod (p ^ c)), (1 : ZMod p)) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hxy, map_add, map_nsmul, map_nsmul]
  have hmk : ∀ (u v : P), (p ^ c) • u = 0 → p • v = 0 →
      ∃ φ : ZMod (p ^ c) × ZMod p →+ P,
        φ (1, 0) = u ∧ φ (0, 1) = v ∧ ∀ x y, φ (x, y) = x.val • u + y.val • v := by
    intro u v hu hv
    have hadd_c : ∀ x₁ x₂ : ZMod (p ^ c), (x₁ + x₂).val • u = x₁.val • u + x₂.val • u := by
      intro x₁ x₂
      rw [← add_nsmul]
      have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD p ^ c] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      rw [Nat.ModEq] at hmod
      have hdiv : ∀ m : ℕ, m • u = (m % p ^ c) • u := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m (p ^ c)]
        rw [add_nsmul, mul_nsmul, hu, smul_zero, zero_add]
      rw [hdiv (x₁ + x₂).val, hmod, ← hdiv (x₁.val + x₂.val)]
    have hadd_p : ∀ y₁ y₂ : ZMod p, (y₁ + y₂).val • v = y₁.val • v + y₂.val • v := by
      intro y₁ y₂
      rw [← add_nsmul]
      have hmod : (y₁ + y₂).val ≡ y₁.val + y₂.val [MOD p] := by
        rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
      rw [Nat.ModEq] at hmod
      have hdiv : ∀ m : ℕ, m • v = (m % p) • v := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m p]
        rw [add_nsmul, mul_nsmul, hv, smul_zero, zero_add]
      rw [hdiv (y₁ + y₂).val, hmod, ← hdiv (y₁.val + y₂.val)]
    refine ⟨{ toFun := fun (x, y) => x.val • u + y.val • v
              map_zero' := by simp
              map_add' := fun (x₁, y₁) (x₂, y₂) => by
                change (x₁ + x₂).val • u + (y₁ + y₂).val • v =
                  (x₁.val • u + y₁.val • v) + (x₂.val • u + y₂.val • v)
                rw [hadd_c, hadd_p]; abel }, ?_, ?_, fun _ _ => rfl⟩
    · have h1 : (1 : ZMod (p ^ c)).val = 1 :=
        ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by omega)))
      change (1 : ZMod (p ^ c)).val • u + (0 : ZMod p).val • v = u
      simp [h1]
    · change (0 : ZMod (p ^ c)).val • u + (1 : ZMod p).val • v = v
      simp [ZMod.val_one]
  have hinj_iff : ∀ (φ : ZMod (p ^ c) × ZMod p →+ P),
      Function.Injective φ ↔
        (addOrderOf (φ (1, 0)) = p ^ c ∧
         φ (0, 1) ∉ AddSubgroup.zmultiples ((p ^ (c - 1)) • φ (1, 0))) := by
    intro φ
    constructor
    · intro hφ
      have hpc : (p ^ c) • φ (1, 0) = 0 := by
        rw [← map_nsmul]
        have : (p ^ c) • ((1 : ZMod (p ^ c)), (0 : ZMod p)) = 0 := by ext <;> simp
        rw [this, map_zero]
      have hpcm1 : (p ^ (c - 1)) • φ (1, 0) ≠ 0 := by
        intro h0
        have h1 : φ (((p ^ (c - 1) : ℕ) : ZMod (p ^ c)), (0 : ZMod p)) = 0 := by
          have : (((p ^ (c - 1) : ℕ) : ZMod (p ^ c)), (0 : ZMod p)) =
              (p ^ (c - 1)) • ((1 : ZMod (p ^ c)), (0 : ZMod p)) := by ext <;> simp
          rw [this, map_nsmul, h0]
        have h2 := hφ (h1.trans (map_zero φ).symm)
        have h3 : ((p ^ (c - 1) : ℕ) : ZMod (p ^ c)) = 0 := congrArg Prod.fst h2
        have hdvd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h3
        have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
        have hlt : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        omega
      have hord : addOrderOf (φ (1, 0)) = p ^ c := by
        obtain ⟨k, hkc, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hpc)
        by_cases hkc' : k = c
        · rw [hk, hkc']
        · exfalso; apply hpcm1
          have hle : k ≤ c - 1 := by omega
          have hpow : p ^ (c - 1) = p ^ (c - 1 - k) * p ^ k := by
            rw [← pow_add, show c - 1 - k + k = c - 1 by omega]
          rw [hpow, mul_nsmul', ← hk, addOrderOf_nsmul_eq_zero, smul_zero]
      refine ⟨hord, fun hmem => ?_⟩
      rw [AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨m, hm⟩ := hmem
      let z : ZMod (p ^ c) × ZMod p :=
        ((-m) • ((p ^ (c - 1)) • ((1 : ZMod (p ^ c)), (0 : ZMod p)))) + ((0 : ZMod (p ^ c)), (1 : ZMod p))
      have hφz : φ z = 0 := by
        simp only [z, map_add, map_zsmul, map_nsmul, neg_zsmul, map_neg, hm]
        exact neg_add_cancel _
      have hz0 := hφ (hφz.trans (map_zero φ).symm)
      have hsnd : (1 : ZMod p) = 0 := by
        have := congrArg Prod.snd hz0
        simp only [z, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_zero] at this
        exact this
      exact one_ne_zero hsnd
    · rintro ⟨hord, hv_not⟩
      have hu_ne : (p ^ (c - 1)) • φ (1, 0) ≠ 0 := fun h0 => by
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
        rw [hord] at hdvd
        have hle := Nat.le_of_dvd (pow_pos hp_pos _) hdvd
        have hlt : p ^ (c - 1) < p ^ c := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        omega
      rw [injective_iff_map_eq_zero]
      intro z hz
      by_cases hz0 : z = 0
      · exact hz0
      · exfalso
        have hcard_dom : Fintype.card (ZMod (p ^ c) × ZMod p) = p ^ (c + 1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, pow_succ]
        obtain ⟨m, _, hm⟩ := addOrderOf_eq_prime_pow hcard_dom z
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hm)) hz0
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
          change φ ((p ^ (m - 1)) • z) = 0; rw [map_nsmul, hz, smul_zero]
        have hx_dvd : p ^ (c - 1) ∣ z'.1.val := by
          have h1 : (p : ℕ) • z'.1 = 0 := congrArg Prod.fst hz'_p
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val z'.1, ← Nat.cast_mul,
            ZMod.natCast_zmod_eq_zero_iff_dvd] at h1
          have hpow : p ^ c = p * p ^ (c - 1) := by
            rw [mul_comm, ← pow_succ, show c - 1 + 1 = c by omega]
          have h1' : p * p ^ (c - 1) ∣ p * z'.1.val := hpow ▸ h1
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1'
        obtain ⟨s, hs⟩ := hx_dvd
        have hs_lt : s < p := by
          have hlt := z'.1.val_lt
          have hpow : p ^ c = p ^ (c - 1) * p := by rw [← pow_succ, show c - 1 + 1 = c by omega]
          rw [hs, hpow] at hlt
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        have hpu : p • ((p ^ (c - 1)) • φ (1, 0)) = 0 := by
          rw [← mul_nsmul', mul_comm, ← pow_succ, show c - 1 + 1 = c by omega]
          exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hord.dvd
        have hpv : p • φ (0, 1) = 0 := by
          rw [← map_nsmul]
          have : p • ((0 : ZMod (p ^ c)), (1 : ZMod p)) = 0 := by ext <;> simp
          rw [this, map_zero]
        rw [hφ_eval φ z'.1 z'.2, hs, mul_nsmul] at hφz'
        by_cases hy0 : z'.2 = 0
        · rw [hy0, ZMod.val_zero, zero_nsmul, add_zero] at hφz'
          have hs_pos : 0 < s := by
            rcases Nat.eq_zero_or_pos s with rfl | hpos
            · exfalso; apply hz'_ne
              ext
              · rw [← ZMod.natCast_zmod_val z'.1, hs]; simp
              · exact hy0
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
        · have ht_pos : 0 < z'.2.val := by
            rcases Nat.eq_zero_or_pos z'.2.val with h0 | hpos
            · exfalso; apply hy0; rw [← ZMod.natCast_zmod_val z'.2, h0, Nat.cast_zero]
            · exact hpos
          have hcop : Nat.Coprime z'.2.val p := (hp.out.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt ht_pos z'.2.val_lt)).symm
          have hbez : (1 : ℤ) = (z'.2.val : ℤ) * Nat.gcdA z'.2.val p + (p : ℤ) * Nat.gcdB z'.2.val p := by
            have h := Nat.gcd_eq_gcd_ab z'.2.val p; rw [hcop.gcd_eq_one] at h; simpa using h
          apply hv_not
          rw [AddSubgroup.mem_zmultiples_iff]
          refine ⟨-(Nat.gcdA z'.2.val p * (s : ℤ)), ?_⟩
          have htv : z'.2.val • φ (0, 1) = -(s • ((p ^ (c - 1)) • φ (1, 0))) :=
            eq_neg_of_add_eq_zero_right hφz'
          calc -(Nat.gcdA z'.2.val p * (s : ℤ)) • ((p ^ (c - 1)) • φ (1, 0))
              = Nat.gcdA z'.2.val p • (-(s • ((p ^ (c - 1)) • φ (1, 0)))) := by
                rw [neg_zsmul, mul_zsmul, natCast_zsmul, smul_neg]
            _ = Nat.gcdA z'.2.val p • (z'.2.val • φ (0, 1)) +
                Nat.gcdB z'.2.val p • (p • φ (0, 1)) := by
                rw [htv, hpv, smul_zero, add_zero]
            _ = ((z'.2.val : ℤ) * Nat.gcdA z'.2.val p + (p : ℤ) * Nat.gcdB z'.2.val p) • φ (0, 1) := by
                rw [add_zsmul, mul_comm (z'.2.val : ℤ), mul_zsmul, natCast_zsmul,
                  mul_comm (p : ℤ), mul_zsmul, natCast_zsmul]
            _ = φ (0, 1) := by rw [← hbez, one_zsmul]
  have heq_card_inj :
      Nat.card {φ : ZMod (p ^ c) × ZMod p →+ P // Function.Injective φ} =
        Fintype.card ((u : U) × V u) := by
    let e_inj : {φ : ZMod (p ^ c) × ZMod p →+ P // Function.Injective φ} ≃ (u : U) × V u :=
      { toFun := fun ⟨φ, hφ⟩ =>
          have hpv : p • φ (0, 1) = 0 := by
            rw [← map_nsmul]; have : p • ((0 : ZMod (p ^ c)), (1 : ZMod p)) = 0 := by ext <;> simp
            rw [this, map_zero]
          ⟨⟨φ (1, 0), ((hinj_iff φ).mp hφ).1⟩, ⟨φ (0, 1), hpv, ((hinj_iff φ).mp hφ).2⟩⟩
        invFun := fun ⟨u, v⟩ =>
          let φ := Classical.choose (hmk u.1 v.1 (hu_pc u) v.2.1)
          have hspec := Classical.choose_spec (hmk u.1 v.1 (hu_pc u) v.2.1)
          ⟨φ, (hinj_iff φ).mpr ⟨hspec.1.symm ▸ u.2, hspec.1.symm ▸ hspec.2.1.symm ▸ v.2.2⟩⟩
        left_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext; ext ⟨x, y⟩
          have hspec := Classical.choose_spec (hmk (φ (1, 0)) (φ (0, 1))
            (by have h := ((hinj_iff φ).mp hφ).1; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd)
            (by rw [← map_nsmul]; have : p • ((0 : ZMod (p ^ c)), (1 : ZMod p)) = 0 := by ext <;> simp
                rw [this, map_zero]))
          exact (hspec.2.2 x y).trans (hφ_eval φ x y).symm
        right_inv := fun ⟨u, v⟩ => by
          dsimp only
          have hspec := Classical.choose_spec (hmk u.1 v.1 (hu_pc u) v.2.1)
          refine Sigma.ext (Subtype.ext hspec.1) ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hspec.1])).mpr hspec.2.1 }
    rw [Nat.card_congr e_inj, Nat.card_eq_fintype_card]
  rw [heq_card_inj, Fintype.card_sigma]
  have hcard_V : ∀ u : U, Fintype.card (V u) = Nat.card (torsionSubgroup P p) - p := by
    intro u
    rw [Fintype.card_subtype]
    let w : P := (p ^ (c - 1)) • u.1
    have hw_p : p • w = 0 := by
      change p • ((p ^ (c - 1)) • u.1) = 0
      rw [← mul_nsmul', mul_comm, ← pow_succ, show c - 1 + 1 = c by omega, hu_pc u]
    have hord_w : addOrderOf w = p := by
      rcases (Nat.dvd_prime hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hw_p) with h1 | hp'
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) (hu_pcm1 u)
      · exact hp'
    set S_all := Finset.univ.filter (fun v : P => p • v = 0)
    set S_sub := Finset.univ.filter (fun v : P => v ∈ AddSubgroup.zmultiples w)
    have hsub : S_sub ⊆ S_all := by
      intro v hv
      simp only [S_sub, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
      rw [smul_comm, hw_p, smul_zero]
    have hsdiff : Finset.univ.filter (fun v : P => p • v = 0 ∧ v ∉ AddSubgroup.zmultiples w) =
        S_all \ S_sub := by
      ext v; simp only [S_all, S_sub, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hsdiff, Finset.card_sdiff hsub]
    have hS_all : S_all.card = Nat.card (torsionSubgroup P p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    have hS_sub : S_sub.card = p := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_zmultiples, hord_w]
    rw [hS_all, hS_sub]
  rw [Finset.sum_congr rfl (fun u _ => hcard_V u), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_subtype]

/-- **Universal Lower Bound for Abelian `p`-Groups:**
    For any finite abelian `p`-group `P`,
      `S_add P ≥ |P| + (|P| - 1) * (|Ω₁(P)| - p)`. -/
theorem S_add_abelian_pgroup_lower_bound {P : Type*} [AddCommGroup P] [Fintype P] {p n : ℕ}
    [hp : Fact p.Prime] (hcard : Fintype.card P = p ^ n) :
    Fintype.card P + (Fintype.card P - 1) * (Nat.card (torsionSubgroup P p) - p) ≤ S_add P := by
  have hp_pos : 0 < p := hp.out.pos
  rw [S_add_eq_card_add_noncyclic]
  apply Nat.add_le_add_left
  let cls (c : ℕ) : Finset (AddSubgroup P) :=
    Finset.univ.filter (fun H : AddSubgroup P => Nonempty (ZMod (p ^ c) × ZMod p ≃+ H))
  have hsub : (Finset.Icc 1 n).biUnion cls ⊆
      Finset.univ.filter (fun H : AddSubgroup P => ¬ IsAddCyclic H) := by
    intro H hH
    simp only [Finset.mem_biUnion, Finset.mem_Icc, cls, Finset.mem_filter, Finset.mem_univ,
      true_and] at hH ⊢
    obtain ⟨c, ⟨hc1, _⟩, ⟨e⟩⟩ := hH
    intro ⟨g, hg⟩
    apply not_isAddCyclic_zmod_pow_prod p c hc1
    refine ⟨e.symm g, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hg (e x)
    exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) cls := by
    intro c₁ h1 c₂ h2 hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2
    change Disjoint (cls c₁) (cls c₂)
    rw [Finset.disjoint_left]
    intro H hH1 hH2
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hH1 hH2
    obtain ⟨e1⟩ := hH1; obtain ⟨e2⟩ := hH2
    have e_p1 : ZMod (p ^ 1) ≃+ ZMod p := (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
    have e_iso : ZMod (p ^ c₁) × ZMod (p ^ 1) ≃+ ZMod (p ^ c₂) × ZMod (p ^ 1) :=
      ((AddEquiv.refl _).prodCongr e_p1).trans ((e1.trans e2.symm).trans ((AddEquiv.refl _).prodCongr e_p1.symm))
    exact hne (zmod_pow_prod_iso_iff le_rfl h1.1 le_rfl h2.1 e_iso).1
  have hle_sum : ∑ H ∈ (Finset.Icc 1 n).biUnion cls, Nat.card (AddAut H) ≤
      ∑ H ∈ Finset.univ.filter (fun H : AddSubgroup P => ¬ IsAddCyclic H), Nat.card (AddAut H) :=
    Finset.sum_le_sum_of_subset hsub
  refine le_trans ?_ hle_sum
  rw [Finset.sum_biUnion hdisj]
  have hterm : ∀ c ∈ Finset.Icc 1 n,
      ∑ H ∈ cls c, Nat.card (AddAut H) =
        (Finset.univ.filter (fun u : P => addOrderOf u = p ^ c)).card *
          (Nat.card (torsionSubgroup P p) - p) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    haveI : NeZero (p ^ c) := ⟨(pow_pos hp_pos c).ne'⟩
    rw [sum_card_addAut_iso_eq_card_inj, natCard_inj_zmod_pow_mul_zmod hcard hc.1]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hdisj_u : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (fun c => Finset.univ.filter (fun u : P => addOrderOf u = p ^ c)) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    exact hne (Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2))
  rw [← Finset.card_biUnion hdisj_u]
  have hbiu : (Finset.Icc 1 n).biUnion
      (fun c => Finset.univ.filter (fun u : P => addOrderOf u = p ^ c)) =
      Finset.univ.erase (0 : P) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨c, ⟨hc1, _⟩, hord⟩ hu0
      subst hu0; rw [addOrderOf_zero] at hord
      have hgt : 1 < p ^ c := one_lt_pow₀ hp.out.one_lt (by omega)
      omega
    · intro hu_ne
      obtain ⟨c, hcn, hc⟩ := addOrderOf_eq_prime_pow hcard u
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | hpos
        · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hc)) hu_ne
        · exact hpos
      exact ⟨c, ⟨hc1, hcn⟩, hc⟩
  rw [hbiu, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- **3-Line Proof of `[FT23, Theorem 1.4]`:**
    Every finite noncyclic abelian `p`-group `P` satisfies
      `f(Multiplicative P) ≥ 1 + (p + 1)(p - 1)² / p ≥ 5 / 2`. -/
theorem f_abelian_pgroup_ge {P : Type*} [AddCommGroup P] [Fintype P] {p n : ℕ}
    [hp : Fact p.Prime] (hcard : Fintype.card P = p ^ n) (hnc : ¬ IsAddCyclic P) :
    1 + (((p + 1) * (p - 1) ^ 2 : ℕ) : ℚ) / (p : ℚ) ≤ f (Multiplicative P) := by
  have hp_pos : 0 < p := hp.out.pos
  have hω_dvd : Nat.card (torsionSubgroup P p) ∣ p ^ n := by
    have hd := AddSubgroup.card_addSubgroup_dvd_card (torsionSubgroup P p)
    rwa [Nat.card_eq_fintype_card (α := P), hcard] at hd
  obtain ⟨r, hrn, hω_eq⟩ := (Nat.dvd_prime_pow hp.out).mp hω_dvd
  have hr2 : 2 ≤ r := by
    rcases le_or_gt 2 r with h | hlt
    · exact h
    · exfalso; apply hnc
      refine isAddCyclic_of_card_omega1_le hcard ?_
      rw [hω_eq]
      calc p ^ r ≤ p ^ 1 := Nat.pow_le_pow_right hp_pos (by omega)
        _ = p := pow_one p
  have hω_ge : p ^ 2 ≤ Nat.card (torsionSubgroup P p) := by
    rw [hω_eq]; exact Nat.pow_le_pow_right hp_pos hr2
  have hP_ge : p ^ 2 ≤ Fintype.card P := by
    rw [hcard]; exact Nat.pow_le_pow_right hp_pos (le_trans hr2 hrn)
  have hP_pos : 0 < Fintype.card P := by
    have : 0 < p ^ 2 := pow_pos hp_pos 2; omega
  have hlb := S_add_abelian_pgroup_lower_bound hcard
  rw [f_multiplicative]
  have hP_q : (0 : ℚ) < (Fintype.card P : ℚ) := by exact_mod_cast hP_pos
  have hp_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos
  have hstep1 : ((Fintype.card P + (Fintype.card P - 1) * (Nat.card (torsionSubgroup P p) - p) : ℕ) : ℚ) /
      (Fintype.card P : ℚ) ≤ (S_add P : ℚ) / (Fintype.card P : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlb) hP_q.le
  refine le_trans ?_ hstep1
  have hP_ge_q : ((p : ℚ) ^ 2) ≤ (Fintype.card P : ℚ) := by exact_mod_cast hP_ge
  have hω_ge_q : ((p : ℚ) ^ 2 - (p : ℚ)) ≤ ((Nat.card (torsionSubgroup P p) - p : ℕ) : ℚ) := by
    have hp_le_ω : p ≤ Nat.card (torsionSubgroup P p) :=
      le_trans (by nlinarith [hp.out.two_le]) hω_ge
    rw [Nat.cast_sub hp_le_ω]
    have : ((p : ℚ) ^ 2) ≤ (Nat.card (torsionSubgroup P p) : ℚ) := by exact_mod_cast hω_ge
    linarith
  have hinv_le : (1 : ℚ) / (Fintype.card P : ℚ) ≤ 1 / (p : ℚ) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hp_q 2) hP_ge_q
  have h1_sub : 1 - 1 / (p : ℚ) ^ 2 ≤ ((Fintype.card P - 1 : ℕ) : ℚ) / (Fintype.card P : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card P), Nat.cast_one, sub_div, div_self hP_q.ne']
    linarith
  have h_lhs : 1 + (((p + 1) * (p - 1) ^ 2 : ℕ) : ℚ) / (p : ℚ) =
      1 + ((p : ℚ) ^ 2 - (p : ℚ)) * (1 - 1 / (p : ℚ) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    field_simp [hp_q.ne']
    ring
  rw [h_lhs, Nat.cast_add, Nat.cast_mul, add_div, div_self hP_q.ne', mul_div_right_comm]
  apply add_le_add_left
  have hnonneg1 : 0 ≤ (p : ℚ) ^ 2 - (p : ℚ) := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
    nlinarith
  have hnonneg2 : 0 ≤ (1 : ℚ) - 1 / (p : ℚ) ^ 2 := by
    have : (1 : ℚ) ≤ (p : ℚ) ^ 2 := by
      have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
      nlinarith
    have : 1 / (p : ℚ) ^ 2 ≤ 1 := (div_le_one (pow_pos hp_q 2)).mpr this
    linarith
  calc ((p : ℚ) ^ 2 - (p : ℚ)) * (1 - 1 / (p : ℚ) ^ 2)
      ≤ ((Nat.card (torsionSubgroup P p) - p : ℕ) : ℚ) * (1 - 1 / (p : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_right hω_ge_q hnonneg2
    _ ≤ ((Nat.card (torsionSubgroup P p) - p : ℕ) : ℚ) *
        (((Fintype.card P - 1 : ℕ) : ℚ) / (Fintype.card P : ℚ)) :=
        mul_le_mul_of_nonneg_left h1_sub (le_trans hnonneg1 hω_ge_q)
    _ = (((Fintype.card P - 1 : ℕ) : ℚ) / (Fintype.card P : ℚ)) *
        ((Nat.card (torsionSubgroup P p) - p : ℕ) : ℚ) := mul_comm _ _

/-- Every noncyclic abelian `p`-group for an odd prime `p` has `f(P) > 3`. -/
lemma f_abelian_odd_pgroup_gt_three {P : Type*} [AddCommGroup P] [Fintype P] {p n : ℕ}
    [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hcard : Fintype.card P = p ^ n) (hnc : ¬ IsAddCyclic P) :
    3 < f (Multiplicative P) := by
  have hge := f_abelian_pgroup_ge hcard hnc
  have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have h1 : (3 : ℚ) < 1 + (((p + 1) * (p - 1) ^ 2 : ℕ) : ℚ) / (p : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    have hdiv : (2 : ℚ) < ((p : ℚ) + 1) * ((p : ℚ) - 1) ^ 2 / (p : ℚ) := by
      rw [lt_div_iff₀ (by linarith : (0 : ℚ) < (p : ℚ))]
      nlinarith
    linarith
  linarith

/-! ### Section 2: Classification of Finite Abelian `2`-Groups with `f(P) < 3` -/

/-- For every finite abelian `2`-group `P` with `f(Multiplicative P) < 3`, either `P` is cyclic
    or `P ≃+ ZMod (2^k) × ZMod 2` for some `k ≥ 1`. -/
theorem f_abelian_2group_lt_three {P : Type*} [AddCommGroup P] [Fintype P] {n : ℕ}
    (hcard : Fintype.card P = 2 ^ n) (hlt : f (Multiplicative P) < 3) :
    IsAddCyclic P ∨ ∃ k ≥ 1, Nonempty (P ≃+ ZMod (2 ^ k) × ZMod 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hcyc : IsAddCyclic P
  · exact Or.inl hcyc
  · right
    -- Step 1: `|Ω₁(P)| = 4` (if `|Ω₁(P)| ≥ 8`, universal bound gives `f(P) ≥ 25/4 > 3`)
    have hω_dvd : Nat.card (torsionSubgroup P 2) ∣ 2 ^ n := by
      have hd := AddSubgroup.card_addSubgroup_dvd_card (torsionSubgroup P 2)
      rwa [Nat.card_eq_fintype_card (α := P), hcard] at hd
    obtain ⟨r, hrn, hω_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hω_dvd
    have hr2 : 2 ≤ r := by
      rcases le_or_gt 2 r with h | hlt'
      · exact h
      · exfalso; apply hcyc
        refine isAddCyclic_of_card_omega1_le hcard ?_
        rw [hω_eq]
        calc 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 := pow_one 2
    have hr_eq2 : r = 2 := by
      rcases eq_or_lt_of_le hr2 with rfl | hr3
      · rfl
      · exfalso
        have hω8 : 8 ≤ Nat.card (torsionSubgroup P 2) := by
          rw [hω_eq]; exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr3)
        have hP8 : 8 ≤ Fintype.card P := by
          rw [hcard]; exact le_trans (by decide : 8 ≤ 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) (le_trans hr3 hrn))
        have hlb := S_add_abelian_pgroup_lower_bound hcard
        rw [f_multiplicative] at hlt
        have hP_q : (0 : ℚ) < (Fintype.card P : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card P)
        have hS_lt : (S_add P : ℚ) < 3 * (Fintype.card P : ℚ) := (div_lt_iff₀ hP_q).mp hlt
        have hlb_q : (Fintype.card P : ℚ) + ((Fintype.card P - 1 : ℕ) : ℚ) *
            ((Nat.card (torsionSubgroup P 2) - 2 : ℕ) : ℚ) ≤ (S_add P : ℚ) := by exact_mod_cast hlb
        have h6 : (6 : ℚ) ≤ ((Nat.card (torsionSubgroup P 2) - 2 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 6 ≤ Nat.card (torsionSubgroup P 2) - 2)
        have h7 : ((Fintype.card P : ℚ) - 1) = ((Fintype.card P - 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card P), Nat.cast_one]
        have hP8_q : (8 : ℚ) ≤ (Fintype.card P : ℚ) := by exact_mod_cast hP8
        nlinarith
    -- Step 2: By the structure theorem, `|Ω₁(P)| = 4` implies `P ≃+ ZMod (2^a) × ZMod (2^b)` with `1 ≤ b ≤ a`
    obtain ⟨ι, hι, q, hq, e, ⟨iso0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite P
    let ι' := {i : ι // e i ≠ 0}
    haveI : Fintype ι' := Subtype.fintype _
    have hqi : ∀ i : ι', q i.1 = 2 := by
      intro ⟨i, hi⟩
      haveI : NeZero (q i ^ e i) := ⟨(pow_pos (hq i).pos _).ne'⟩
      let inj_i : ZMod (q i ^ e i) →+ P :=
        iso0.symm.toAddMonoidHom.comp (DirectSum.of (fun j : ι => ZMod (q j ^ e j)) i)
      have hinj_i : Function.Injective inj_i :=
        iso0.symm.injective.comp (DirectSum.of_injective i)
      have h1 : q i ^ e i ∣ 2 ^ n := by
        have e_rng : ZMod (q i ^ e i) ≃+ inj_i.range :=
          AddEquiv.ofBijective inj_i.rangeRestrict
            ⟨fun x y h => hinj_i (congrArg Subtype.val h), inj_i.rangeRestrict_surjective⟩
        have hd := AddSubgroup.card_addSubgroup_dvd_card inj_i.range
        rw [← Nat.card_congr e_rng.toEquiv, Nat.card_eq_fintype_card, ZMod.card,
          Nat.card_eq_fintype_card (α := P), hcard] at hd
        exact hd
      have h2 : q i ∣ 2 ^ n := (dvd_pow_self (q i) hi).trans h1
      exact (Nat.prime_dvd_prime_iff_eq (hq i) Nat.prime_two).mp ((hq i).dvd_of_dvd_pow h2)
    let e_filt : (⨁ i : ι, ZMod (q i ^ e i)) ≃+ ((i : ι') → ZMod (2 ^ e i.1)) :=
      (DirectSum.addEquivProd (fun i : ι => ZMod (q i ^ e i))).trans
        { toFun := fun f i => (ZMod.ringEquivCongr (congrArg (· ^ e i.1) (hqi i))).toAddEquiv (f i.1)
          invFun := fun g i =>
            if h : e i = 0 then
              haveI : Subsingleton (ZMod (q i ^ e i)) := by rw [h, pow_zero]; infer_instance
              0
            else (ZMod.ringEquivCongr (congrArg (· ^ e i) (hqi ⟨i, h⟩))).toAddEquiv.symm (g ⟨i, h⟩)
          left_inv := fun f => by
            ext i; by_cases h : e i = 0
            · simp only [dif_pos h]
              haveI : Subsingleton (ZMod (q i ^ e i)) := by rw [h, pow_zero]; infer_instance
              exact Subsingleton.elim _ _
            · simp only [dif_neg h, AddEquiv.symm_apply_apply]
          right_inv := fun g => by ext ⟨i, hi⟩; simp only [dif_neg hi, AddEquiv.apply_symm_apply]
          map_add' := fun f₁ f₂ => by
            ext ⟨i, hi⟩
            change (ZMod.ringEquivCongr _).toAddEquiv (f₁ i + f₂ i) = _
            exact map_add _ (f₁ i) (f₂ i) }
    let iso : P ≃+ ((i : ι') → ZMod (2 ^ e i.1)) := iso0.trans e_filt
    have hω_pi : Nat.card (torsionSubgroup ((i : ι') → ZMod (2 ^ e i.1)) 2) = 2 ^ Fintype.card ι' := by
      have heq : torsionSubgroup ((i : ι') → ZMod (2 ^ e i.1)) 2 ≃
          ((i : ι') → torsionSubgroup (ZMod (2 ^ e i.1)) 2) :=
        { toFun := fun ⟨f, hf⟩ i => ⟨f i, congrFun hf i⟩
          invFun := fun g => ⟨fun i => (g i).1, by ext i; exact (g i).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_pi]
      have hfac : ∀ i : ι', Fintype.card (torsionSubgroup (ZMod (2 ^ e i.1)) 2) = 2 := by
        intro ⟨i, hi⟩
        haveI : NeZero (2 ^ e i) := ⟨(pow_pos (by decide : 0 < 2) _).ne'⟩
        rw [Fintype.card_subtype]
        have h1 := card_torsion_zmod_pow 2 (e i) 1
        have hmin : min 1 (e i) = 1 := min_eq_left (Nat.one_le_iff_ne_zero.mpr hi)
        simpa [pow_one, hmin] using h1
      simp_rw [hfac, Finset.prod_const, Finset.card_univ]
    have hcard_eq2 : Fintype.card ι' = 2 := by
      have h1 := natCard_torsion_congr iso 2
      rw [hω_eq, hr_eq2, hω_pi] at h1
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h1.symm
    have efin : Fin 2 ≃ ι' := (Fintype.equivFinOfCardEq hcard_eq2).symm
    let e0 := e (efin 0).1
    let e1 := e (efin 1).1
    have he0_pos : 1 ≤ e0 := Nat.one_le_iff_ne_zero.mpr (efin 0).2
    have he1_pos : 1 ≤ e1 := Nat.one_le_iff_ne_zero.mpr (efin 1).2
    have h01 : ∀ i : ι', i = efin 0 ∨ i = efin 1 := by
      intro i; have h := efin.apply_symm_apply i
      generalize h' : efin.symm i = j; rw [h'] at h
      fin_cases j
      · left; exact h.symm
      · right; exact h.symm
    have hne01 : efin 1 ≠ efin 0 := fun h => absurd (efin.injective h) (by decide)
    have hcongr_self : ∀ (m : ℕ) (h : m = m) (z : ZMod m),
        (ZMod.ringEquivCongr h).toAddEquiv z = z := fun m h z => by cases m <;> rfl
    have hiso2 : P ≃+ ZMod (2 ^ e0) × ZMod (2 ^ e1) :=
      iso.trans
        { toFun := fun f => (f (efin 0), f (efin 1))
          invFun := fun pxy i =>
            if h : i = efin 0 then (ZMod.ringEquivCongr (by rw [h])).toAddEquiv pxy.1
            else (ZMod.ringEquivCongr (by rw [(h01 i).resolve_left h])).toAddEquiv pxy.2
          left_inv := fun f => by
            ext i; rcases h01 i with rfl | rfl
            · change (if h : efin 0 = efin 0 then _ else _) = f (efin 0)
              rw [dif_pos rfl]; exact hcongr_self (2 ^ e0) _ _
            · change (if h : efin 1 = efin 0 then _ else _) = f (efin 1)
              rw [dif_neg hne01]; exact hcongr_self (2 ^ e1) _ _
          right_inv := fun pxy => by
            ext
            · change (if h : efin 0 = efin 0 then _ else _) = pxy.1
              rw [dif_pos rfl]; exact hcongr_self (2 ^ e0) _ _
            · change (if h : efin 1 = efin 0 then _ else _) = pxy.2
              rw [dif_neg hne01]; exact hcongr_self (2 ^ e1) _ _
          map_add' := fun _ _ => rfl }
    have hord_ab : ∃ a b, 1 ≤ b ∧ b ≤ a ∧ Nonempty (P ≃+ ZMod (2 ^ a) × ZMod (2 ^ b)) := by
      by_cases hle : e1 ≤ e0
      · exact ⟨e0, e1, he1_pos, hle, ⟨hiso2⟩⟩
      · push_neg at hle
        exact ⟨e1, e0, he0_pos, hle.le, ⟨hiso2.trans AddEquiv.prodComm⟩⟩
    obtain ⟨a, b, hb1, hba, ⟨eP⟩⟩ := hord_ab
    -- Step 3: Theorem A (`f_zmod_pow_mul_zmod_pow`) immediately forces `b = 1`!
    have hb_eq1 : b = 1 := by
      rcases eq_or_lt_of_le hb1 with rfl | hb2
      · rfl
      · exfalso
        haveI : NeZero (2 ^ a) := ⟨(pow_pos (by decide : 0 < 2) a).ne'⟩
        haveI : NeZero (2 ^ b) := ⟨(pow_pos (by decide : 0 < 2) b).ne'⟩
        have hf_eq : f (Multiplicative P) = f (Multiplicative (ZMod (2 ^ a) × ZMod (2 ^ b))) := by
          have emul : Multiplicative P ≃* Multiplicative (ZMod (2 ^ a) × ZMod (2 ^ b)) :=
            AddEquiv.toMultiplicative eP
          exact f_congr emul
        rw [hf_eq, f_zmod_pow_mul_zmod_pow 2 a b hb1 hba] at hlt
        -- Show `1 + 2(2^{2b} - 1)/3 - (2^{4b} - 1)/(15 * 2^{a+b-1}) > 3` for `2 ≤ b ≤ a`
        have h2b_ge : (16 : ℚ) ≤ (2 : ℚ) ^ (2 * b) := by
          have : 16 ≤ 2 ^ (2 * b) := le_trans (by decide : 16 ≤ 2 ^ 4)
            (Nat.pow_le_pow_right (by decide) (by omega))
          exact_mod_cast this
        have hab_ge : (2 : ℚ) ^ (2 * b - 1) ≤ (2 : ℚ) ^ (a + b - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * b - 1 ≤ a + b - 1)
        have hpos_den : (0 : ℚ) < (2 : ℚ) ^ (2 * b - 1) := by positivity
        have h4b_ge : 1 ≤ 2 ^ (4 * b) := Nat.one_le_pow _ 2 (by decide)
        have h2b1_ge : 1 ≤ 2 ^ (2 * b) := Nat.one_le_pow _ 2 (by decide)
        have h24_ge : 1 ≤ 2 ^ 4 := by decide
        rw [Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by decide : 1 ≤ 2), Nat.cast_sub h2b1_ge,
          Nat.cast_sub h4b_ge, Nat.cast_sub h24_ge,
          Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_one] at hlt
        norm_num at hlt
        have herr_le : ((2 : ℚ) ^ (4 * b) - 1) / ((15 : ℚ) * (2 : ℚ) ^ (a + b - 1)) ≤
            ((2 : ℚ) ^ (4 * b)) / ((15 : ℚ) * (2 : ℚ) ^ (2 * b - 1)) := by
          calc ((2 : ℚ) ^ (4 * b) - 1) / ((15 : ℚ) * (2 : ℚ) ^ (a + b - 1))
              ≤ ((2 : ℚ) ^ (4 * b)) / ((15 : ℚ) * (2 : ℚ) ^ (a + b - 1)) := by
                apply div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ ((2 : ℚ) ^ (4 * b)) / ((15 : ℚ) * (2 : ℚ) ^ (2 * b - 1)) := by
                apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have hratio : ((2 : ℚ) ^ (4 * b)) / ((15 : ℚ) * (2 : ℚ) ^ (2 * b - 1)) =
            (2 : ℚ) * (2 : ℚ) ^ (2 * b) / 15 := by
          have hexp : (2 : ℚ) ^ (4 * b) = (2 : ℚ) * (2 : ℚ) ^ (2 * b) * (2 : ℚ) ^ (2 * b - 1) := by
            rw [mul_assoc, ← pow_add, ← pow_succ', show 2 * b + (2 * b - 1) + 1 = 4 * b by omega]
          rw [hexp]
          have hne : (2 : ℚ) ^ (2 * b - 1) ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hratio] at herr_le
        linarith
    subst hb_eq1
    have e2 : ZMod (2 ^ 1) ≃+ ZMod 2 := (ZMod.ringEquivCongr (pow_one 2)).toAddEquiv
    exact ⟨a, hba, ⟨eP.trans ((AddEquiv.refl _).prodCongr e2)⟩⟩

/-! ### Section 3: Primary Splitting & Full Classification of Abelian Groups with `f(G) < 3` -/

/-- Split a finite direct sum `⨁ i : ι, M i` along a predicate `P : ι → Prop`. -/
private noncomputable def directSumSplitEquiv {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] (P : ι → Prop) :
    (⨁ i : ι, M i) ≃+ ((i : {i : ι // P i}) → M i.1) × ((i : {i : ι // ¬ P i}) → M i.1) :=
  (DirectSum.addEquivProd M).trans
    { toFun := fun f => (fun i => f i.1, fun i => f i.1)
      invFun := fun (g₁, g₂) i => if h : P i then g₁ ⟨i, h⟩ else g₂ ⟨i, h⟩
      left_inv := fun f => by ext i; by_cases h : P i <;> simp [h]
      right_inv := fun (g₁, g₂) => by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi]
      map_add' := fun _ _ => rfl }

/-- For any finite group `G`, `1 ≤ f G`. -/
lemma one_le_f (G : Type*) [Group G] [Fintype G] : (1 : ℚ) ≤ f G := by
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hpos : (0 : ℚ) < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos (α := G)
  rw [Nat.cast_add, add_div, div_self hpos.ne']
  have hnn : (0 : ℚ) ≤ ((∑ H ∈ Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H),
      Nat.card (MulAut H) : ℕ) : ℚ) / (Fintype.card G : ℚ) := by positivity
  linarith

/-- A cyclic finite group has `f G = 1`. -/
lemma f_eq_one_of_isCyclic (G : Type*) [Group G] [Fintype G] [IsCyclic G] : f G = 1 := by
  unfold f
  rw [S_eq_card_add_noncyclic]
  have hemp : Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H) = ∅ := by
    ext H; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
    infer_instance
  rw [hemp, Finset.sum_empty, add_zero]
  have hpos : (0 : ℚ) < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos (α := G)
  exact div_self hpos.ne'

/-- Product of two finite cyclic groups of coprime orders is cyclic. -/
private lemma isAddCyclic_prod_of_coprime {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (hA : IsAddCyclic A) (hB : IsAddCyclic B)
    (hcop : Nat.Coprime (Fintype.card A) (Fintype.card B)) :
    IsAddCyclic (A × B) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have horda : addOrderOf a = Fintype.card A := by
    have htop : AddSubgroup.zmultiples a = ⊤ :=
      (AddSubgroup.eq_top_iff' _).mpr (fun x => AddSubgroup.mem_zmultiples_iff.mpr (ha x))
    have h1 := Nat.card_zmultiples a
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hordb : addOrderOf b = Fintype.card B := by
    have htop : AddSubgroup.zmultiples b = ⊤ :=
      (AddSubgroup.eq_top_iff' _).mpr (fun x => AddSubgroup.mem_zmultiples_iff.mpr (hb x))
    have h1 := Nat.card_zmultiples b
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hordab : addOrderOf (a, b) = Fintype.card (A × B) := by
    have h1 : addOrderOf (a, b) = Nat.lcm (addOrderOf a) (addOrderOf b) := by
      have hdvd_a : addOrderOf a ∣ addOrderOf (a, b) :=
        addOrderOf_dvd_of_nsmul_eq_zero (congrArg Prod.fst (addOrderOf_nsmul_eq_zero (a, b)))
      have hdvd_b : addOrderOf b ∣ addOrderOf (a, b) :=
        addOrderOf_dvd_of_nsmul_eq_zero (congrArg Prod.snd (addOrderOf_nsmul_eq_zero (a, b)))
      have hlcm_dvd : Nat.lcm (addOrderOf a) (addOrderOf b) ∣ addOrderOf (a, b) :=
        Nat.lcm_dvd hdvd_a hdvd_b
      have hdvd_lcm : addOrderOf (a, b) ∣ Nat.lcm (addOrderOf a) (addOrderOf b) := by
        refine addOrderOf_dvd_of_nsmul_eq_zero ?_
        ext
        · change Nat.lcm (addOrderOf a) (addOrderOf b) • a = 0
          obtain ⟨k, hk⟩ := Nat.dvd_lcm_left (addOrderOf a) (addOrderOf b)
          rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
        · change Nat.lcm (addOrderOf a) (addOrderOf b) • b = 0
          obtain ⟨k, hk⟩ := Nat.dvd_lcm_right (addOrderOf a) (addOrderOf b)
          rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      exact Nat.dvd_antisymm hdvd_lcm hlcm_dvd
    rw [h1, horda, hordb, hcop.lcm_eq_mul, Fintype.card_prod]
  have htop : AddSubgroup.zmultiples (a, b) = ⊤ := by
    refine AddSubgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zmultiples, hordab, Nat.card_eq_fintype_card]
  exact ⟨(a, b), fun x => AddSubgroup.mem_zmultiples_iff.mp (htop.symm ▸ trivial)⟩

/-- Any finite additive cyclic group `A` is isomorphic to `ZMod (Fintype.card A)`. -/
private lemma addEquiv_zmod_of_isAddCyclic {A : Type*} [AddCommGroup A] [Fintype A]
    (hcyc : IsAddCyclic A) : Nonempty (A ≃+ ZMod (Fintype.card A)) := by
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨g, hg⟩ := hcyc
  have hord : addOrderOf g = Fintype.card A := by
    have htop : AddSubgroup.zmultiples g = ⊤ :=
      (AddSubgroup.eq_top_iff' _).mpr (fun x => AddSubgroup.mem_zmultiples_iff.mpr (hg x))
    have h1 := Nat.card_zmultiples g
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hadd : ∀ x₁ x₂ : ZMod (Fintype.card A), (x₁ + x₂).val • g = x₁.val • g + x₂.val • g := by
    intro x₁ x₂
    rw [← add_nsmul]
    have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD Fintype.card A] := by
      rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
    rw [Nat.ModEq] at hmod
    have hdiv : ∀ m : ℕ, m • g = (m % Fintype.card A) • g := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (Fintype.card A)]
      rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
    rw [hdiv (x₁ + x₂).val, hmod, ← hdiv (x₁.val + x₂.val)]
  let φ : ZMod (Fintype.card A) →+ A :=
    { toFun := fun x => x.val • g
      map_zero' := by simp
      map_add' := hadd }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x.val • g = 0 := hx
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hx'
    rw [hord] at hdvd
    have hv0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt
    rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
  have hφ_bij : Function.Bijective φ := by
    refine ⟨hφ_inj, ?_⟩
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ZMod.card _⟩ |>.2
  exact ⟨(AddEquiv.ofBijective φ hφ_bij).symm⟩

/-- **Theorem D (Full Classification of Finite Abelian Groups with `f(G) < 3`):**
    For any finite abelian group `G` with `f(G) < 3`, either:
    1. `G` is cyclic (`f(G) = 1`), or
    2. `G ≃* Multiplicative (ZMod (2^k) × ZMod 2) × Multiplicative (ZMod m)` for some `k ≥ 1`
       and odd `m ≥ 1`, in which case `f(G) = 3 - 1 / 2^k`. -/
theorem f_abelian_lt_three (G : Type*) [CommGroup G] [Fintype G] (hlt : f G < 3) :
    (IsCyclic G ∧ f G = 1) ∨
      ∃ k ≥ 1, ∃ m : ℕ, Odd m ∧
        Nonempty (G ≃* Multiplicative (ZMod (2 ^ k) × ZMod 2) × Multiplicative (ZMod m)) ∧
        f G = 3 - 1 / (2 ^ k : ℚ) := by
  let A := Additive G
  have hGA : Multiplicative A ≃* G := MulEquiv.refl G
  have hfA : f (Multiplicative A) = f G := f_congr hGA
  obtain ⟨ι, hι, q, hq, e, ⟨iso0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  haveI : ∀ i : ι, NeZero (q i ^ e i) := fun i => ⟨(pow_pos (hq i).pos (e i)).ne'⟩
  -- Helper: for any prime `p`, splitting `A` into `p`-part and `p'`-part yields coprime orders
  have hsplit_p : ∀ p : ℕ, p.Prime →
      let Ap := (i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1)
      let Ap' := (i : {i : ι // q i ≠ p}) → ZMod (q i.1 ^ e i.1)
      Nonempty (A ≃+ Ap × Ap') ∧
      (∃ s : ℕ, Fintype.card Ap = p ^ s) ∧
      Nat.Coprime (Fintype.card Ap) (Fintype.card Ap') := by
    intro p hp
    refine ⟨⟨iso0.trans (directSumSplitEquiv (fun i => ZMod (q i ^ e i)) (fun i => q i = p))⟩, ?_, ?_⟩
    · refine ⟨∑ i : {i : ι // q i = p}, e i.1, ?_⟩
      have hfac : ∀ i : {i : ι // q i = p}, Fintype.card (ZMod (q i.1 ^ e i.1)) = p ^ e i.1 := by
        intro ⟨i, hi⟩
        haveI : NeZero (q i ^ e i) := ⟨(pow_pos (hq i).pos _).ne'⟩
        rw [ZMod.card, hi]
      rw [Fintype.card_pi]
      simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
    · have hcard1 : Fintype.card ((i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1)) =
          p ^ (∑ i : {i : ι // q i = p}, e i.1) := by
        have hfac : ∀ i : {i : ι // q i = p}, Fintype.card (ZMod (q i.1 ^ e i.1)) = p ^ e i.1 := by
          intro ⟨i, hi⟩
          haveI : NeZero (q i ^ e i) := ⟨(pow_pos (hq i).pos _).ne'⟩
          rw [ZMod.card, hi]
        rw [Fintype.card_pi]; simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
      rw [hcard1]
      apply Nat.Coprime.pow_left
      rw [Fintype.card_pi]
      refine Nat.Coprime.prod_right (fun i _ => ?_)
      haveI : NeZero (q i.1 ^ e i.1) := ⟨(pow_pos (hq i.1).pos _).ne'⟩
      rw [ZMod.card]
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp (hq i.1)).mpr (Ne.symm i.2)
  -- Step 1: Every odd primary part `Ap` is cyclic (otherwise `f(G) = f(Ap) * f(Ap') > 3`)
  have hodd_cyc : ∀ p : ℕ, p.Prime → 3 ≤ p →
      IsAddCyclic ((i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1)) := by
    intro p hp hp3
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨⟨eSplit⟩, ⟨s, hcs⟩, hcop⟩ := hsplit_p p hp
    by_cases hcyc : IsAddCyclic ((i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1))
    · exact hcyc
    · exfalso
      have hgt : 3 < f (Multiplicative ((i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1))) :=
        f_abelian_odd_pgroup_gt_three hp3 hcs hcyc
      have hge1 : (1 : ℚ) ≤ f (Multiplicative ((i : {i : ι // q i ≠ p}) → ZMod (q i.1 ^ e i.1))) :=
        one_le_f _
      have hf_prod : f G =
          f (Multiplicative ((i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1))) *
          f (Multiplicative ((i : {i : ι // q i ≠ p}) → ZMod (q i.1 ^ e i.1))) := by
        rw [← hfA]
        have emul : Multiplicative A ≃*
            Multiplicative ((i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1)) ×
            Multiplicative ((i : {i : ι // q i ≠ p}) → ZMod (q i.1 ^ e i.1)) :=
          (AddEquiv.toMultiplicative eSplit).trans (mulProdEquiv _ _)
        rw [f_congr emul]
        exact f_mul_coprime _ _ (by
          rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd]
          exact hcop)
      nlinarith
  -- Step 2: Split `A ≃+ A2 × Aodd` at `p = 2`
  let A2 := (i : {i : ι // q i = 2}) → ZMod (q i.1 ^ e i.1)
  let Aodd := (i : {i : ι // q i ≠ 2}) → ZMod (q i.1 ^ e i.1)
  obtain ⟨⟨e2split⟩, ⟨n2, hcardA2⟩, hcop2⟩ := hsplit_p 2 Nat.prime_two
  -- Prove `Aodd` is cyclic by grouping indices by distinct odd primes
  have hAodd_cyc : IsAddCyclic Aodd := by
    -- Induction on a `Finset ℕ` of odd primes covering `{q i | i : ι, q i ≠ 2}`
    let S_primes : Finset ℕ := Finset.univ.image (fun i : {i : ι // q i ≠ 2} => q i.1)
    have hcov : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 3 ≤ p) →
        IsAddCyclic ((i : {i : ι // q i ∈ T}) → ZMod (q i.1 ^ e i.1)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        haveI : Subsingleton ((i : {i : ι // q i ∈ (∅ : Finset ℕ)}) → ZMod (q i.1 ^ e i.1)) :=
          ⟨fun f g => funext (fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _))⟩
        exact ⟨0, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      | insert p T hpT ih =>
        intro hT
        have hp_mem : p ∈ insert p T := Finset.mem_insert_self p T
        obtain ⟨hp_prime, hp3⟩ := hT p hp_mem
        have hT' : ∀ r ∈ T, r.Prime ∧ 3 ≤ r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
        have ih' := ih hT'
        let B1 := (i : {i : ι // q i = p}) → ZMod (q i.1 ^ e i.1)
        let B2 := (i : {i : ι // q i ∈ T}) → ZMod (q i.1 ^ e i.1)
        have hB1 : IsAddCyclic B1 := hodd_cyc p hp_prime hp3
        have hcopB : Nat.Coprime (Fintype.card B1) (Fintype.card B2) := by
          rw [Fintype.card_pi, Fintype.card_pi]
          refine Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_right (fun j _ => ?_))
          rw [ZMod.card, ZMod.card]
          apply Nat.Coprime.pow
          have hne : q i.1 ≠ q j.1 := fun hEq => hpT (by rw [← i.2, hEq]; exact j.2)
          exact (Nat.coprime_primes (hq i.1) (hq j.1)).mpr hne
        have hprod_cyc : IsAddCyclic (B1 × B2) := isAddCyclic_prod_of_coprime hB1 ih' hcopB
        have e_ins : ((i : {i : ι // q i ∈ insert p T}) → ZMod (q i.1 ^ e i.1)) ≃+ B1 × B2 :=
          { toFun := fun f =>
              (fun i => f ⟨i.1, Finset.mem_insert.mpr (Or.inl i.2)⟩,
               fun j => f ⟨j.1, Finset.mem_insert.mpr (Or.inr j.2)⟩)
            invFun := fun (g₁, g₂) i =>
              if h : q i.1 = p then g₁ ⟨i.1, h⟩
              else g₂ ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
            left_inv := fun f => by
              ext ⟨i, hi⟩
              by_cases h : q i = p <;> simp [h]
            right_inv := fun (g₁, g₂) => by
              ext ⟨i, hi⟩
              · simp [hi]
              · have hne : q i ≠ p := fun hEq => hpT (hEq ▸ hi)
                simp [hne]
            map_add' := fun _ _ => rfl }
        obtain ⟨g, hg⟩ := hprod_cyc
        refine ⟨e_ins.symm g, fun x => ?_⟩
        obtain ⟨m, hm⟩ := hg (e_ins x)
        exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
    have hSp : ∀ p ∈ S_primes, p.Prime ∧ 3 ≤ p := by
      intro p hp
      simp only [S_primes, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨i, hi⟩, rfl⟩ := hp
      dsimp only
      have hpr := hq i
      have hge2 := hpr.two_le
      exact ⟨hpr, by omega⟩
    have hcyc_S := hcov S_primes hSp
    have e_odd : Aodd ≃+ ((i : {i : ι // q i ∈ S_primes}) → ZMod (q i.1 ^ e i.1)) :=
      { toFun := fun f ⟨i, hi⟩ =>
          have hne2 : q i ≠ 2 := fun h2 => by
            have := (hSp (q i) hi).2; omega
          f ⟨i, hne2⟩
        invFun := fun g ⟨i, hi⟩ =>
          g ⟨i, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    obtain ⟨g, hg⟩ := hcyc_S
    refine ⟨e_odd.symm g, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hg (e_odd x)
    exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
  -- Step 3: `f(Aodd) = 1`, so `f(G) = f(A2) < 3`, and apply `f_abelian_2group_lt_three`
  have hAodd_odd : Odd (Fintype.card Aodd) := by
    have hcop_odd : Nat.Coprime 2 (Fintype.card Aodd) := by
      rw [Fintype.card_pi]
      refine Nat.Coprime.prod_right (fun ⟨i, hi⟩ _ => ?_)
      rw [ZMod.card]
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two (hq i)).mpr (Ne.symm hi)
    have hndvd : ¬ 2 ∣ Fintype.card Aodd := Nat.prime_two.coprime_iff_not_dvd.mp hcop_odd
    rw [Nat.odd_iff]
    omega
  haveI : IsCyclic (Multiplicative Aodd) := by
    obtain ⟨g, hg⟩ := hAodd_cyc
    exact ⟨Multiplicative.ofAdd g, fun x => hg (Multiplicative.toAdd x)⟩
  have hfAodd : f (Multiplicative Aodd) = 1 := f_eq_one_of_isCyclic _
  have hf_eq_A2 : f G = f (Multiplicative A2) := by
    rw [← hfA]
    have emul : Multiplicative A ≃* Multiplicative A2 × Multiplicative Aodd :=
      (AddEquiv.toMultiplicative e2split).trans (mulProdEquiv _ _)
    rw [f_congr emul, f_mul_coprime _ _ (by
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd]
      exact hcop2), hfAodd, mul_one]
  rw [hf_eq_A2] at hlt
  rcases f_abelian_2group_lt_three hcardA2 hlt with hA2_cyc | ⟨k, hk1, ⟨eA2⟩⟩
  · left
    have hA_cyc : IsAddCyclic A := by
      have hprod := isAddCyclic_prod_of_coprime hA2_cyc hAodd_cyc hcop2
      obtain ⟨g, hg⟩ := hprod
      refine ⟨e2split.symm g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (e2split x)
      exact ⟨m, by dsimp only at hm ⊢; rw [← map_zsmul, hm, AddEquiv.symm_apply_apply]⟩
    haveI hG_cyc : IsCyclic G := by
      obtain ⟨g, hg⟩ := hA_cyc
      exact ⟨hGA (Multiplicative.ofAdd g), fun x => by
        obtain ⟨m, hm⟩ := hg (Multiplicative.toAdd (hGA.symm x))
        exact ⟨m, by
          change (hGA (Multiplicative.ofAdd g)) ^ m = x
          rw [← map_zpow]; exact (congrArg hGA hm).trans (hGA.apply_symm_apply x)⟩⟩
    exact ⟨hG_cyc, f_eq_one_of_isCyclic G⟩
  · right
    obtain ⟨eAodd⟩ := addEquiv_zmod_of_isAddCyclic hAodd_cyc
    have emul : G ≃* Multiplicative (ZMod (2 ^ k) × ZMod 2) × Multiplicative (ZMod (Fintype.card Aodd)) :=
      hGA.symm.trans (((AddEquiv.toMultiplicative e2split).trans (mulProdEquiv _ _)).trans
        ((AddEquiv.toMultiplicative eA2).prodCongr (AddEquiv.toMultiplicative eAodd)))
    have hf_val : f G = 3 - 1 / (2 ^ k : ℚ) := by
      rw [hf_eq_A2, f_congr (AddEquiv.toMultiplicative eA2), f_two_pow_mul_two k hk1]
    exact ⟨k, hk1, Fintype.card Aodd, hAodd_odd, ⟨emul⟩, hf_val⟩

/-! ### Section 4: `3` is the Smallest Accumulation Point on Finite Abelian Groups -/

/-- The image of `f` restricted to finite abelian groups. -/
def ImFAbelian : Set ℝ :=
  {x : ℝ | ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G), (f G : ℝ) = x}

/-- `3` is an accumulation point of `ImFAbelian`. -/
theorem accPt_three_in_ImFAbelian : AccPt (3 : ℝ) (Filter.principal ImFAbelian) := by
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let k' := max k 1
  have hk'1 : 1 ≤ k' := le_max_right k 1
  haveI : NeZero (2 ^ k') := ⟨(pow_pos (by decide : 0 < 2) k').ne'⟩
  let x : ℝ := (f (Multiplicative (ZMod (2 ^ k') × ZMod 2)) : ℝ)
  have hx_mem : x ∈ ImFAbelian :=
    ⟨Multiplicative (ZMod (2 ^ k') × ZMod 2), inferInstance, inferInstance, rfl⟩
  have hx_eq : x = 3 - (1 / 2 : ℝ) ^ k' := by
    simp only [x, f_two_pow_mul_two k' hk'1]
    push_cast
    rw [one_div_pow]
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k' := by positivity
  have hx_ne : x ≠ 3 := by rw [hx_eq]; linarith
  have hdist : dist x 3 < ε := by
    rw [Real.dist_eq, hx_eq]
    have : 3 - (1 / 2 : ℝ) ^ k' - 3 = -((1 / 2 : ℝ) ^ k') := by ring
    rw [this, abs_neg, abs_of_pos hpow_pos]
    calc (1 / 2 : ℝ) ^ k' ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k 1)
      _ < ε := hk
  exact ⟨x, hball hdist, hx_ne, hx_mem⟩

/-- **Minimality of `3` on Abelian Groups:** No real number `x < 3` is an accumulation point
    of `ImFAbelian`. -/
theorem no_accPt_ImFAbelian_lt_three (x : ℝ) (hx : x < 3) :
    ¬ AccPt x (Filter.principal ImFAbelian) := by
  intro hacc
  -- Every point of `ImFAbelian` in `(-∞, (x + 3) / 2)` belongs to a finite set `F`
  have hgap : 0 < (3 - x) / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1 / 2 : ℝ) < 1)
  let F : Finset ℝ := insert 1 ((Finset.Icc 1 N).image (fun k => (3 : ℝ) - (1 / 2 : ℝ) ^ k))
  let F' : Finset ℝ := F.erase x
  have hε_ex : ∃ ε > 0, ε ≤ (3 - x) / 2 ∧ ∀ y ∈ F', ε ≤ dist y x := by
    by_cases hne : F'.Nonempty
    · let dmin := F'.inf' hne (fun y => dist y x)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        exact dist_pos.mpr (Finset.ne_of_mem_erase hy)
      refine ⟨min ((3 - x) / 2) dmin, lt_min hgap hdmin_pos, min_le_left _ _, fun y hy => ?_⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le (fun y => dist y x) hy)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨(3 - x) / 2, hgap, le_rfl, fun y hy => absurd (hne ▸ hy) (Finset.notMem_empty y)⟩
  obtain ⟨ε, hε_pos, hε_le, hε_dist⟩ := hε_ex
  rw [accPt_iff_frequently, Filter.frequently_iff] at hacc
  obtain ⟨y, hy_ball, hy_ne, hy_mem⟩ := hacc (Metric.ball_mem_nhds x hε_pos)
  obtain ⟨G, instCG, instFin, rfl⟩ := hy_mem
  have hy_lt : (f G : ℝ) < (x + 3) / 2 := by
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball
    have := (abs_lt.mp hy_ball).2
    linarith
  have hf_lt3 : f G < 3 := by
    have : (f G : ℝ) < (3 : ℝ) := by linarith
    exact_mod_cast this
  have hy_in_F : (f G : ℝ) ∈ F := by
    rcases f_abelian_lt_three G hf_lt3 with ⟨_, hf1⟩ | ⟨k, hk1, _, _, _, hfk⟩
    · rw [hf1]; simp [F]
    · have hfk_r : (f G : ℝ) = 3 - (1 / 2 : ℝ) ^ k := by
        rw [hfk]; push_cast; rw [one_div_pow]
      have hk_le_N : k ≤ N := by
        by_contra hgt; push_neg at hgt
        have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le
        linarith
      rw [hfk_r]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le_N⟩, rfl⟩)
  have hy_in_F' : (f G : ℝ) ∈ F' := Finset.mem_erase.mpr ⟨hy_ne, hy_in_F⟩
  have hge := hε_dist (f G : ℝ) hy_in_F'
  rw [Metric.mem_ball] at hy_ball
  linarith

end GaussGroupF
