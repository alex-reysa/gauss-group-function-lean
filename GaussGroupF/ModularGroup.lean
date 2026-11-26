import GaussGroupF.Core

/-!
# Exact Formula for the Modular `p`-Groups `M_{p^n}` and Linear Prime Accumulation Points

This module establishes **Theorem C**: for every prime `p` and integer `n ≥ 3` (with `n ≥ 4` when
`p = 2`), the nonabelian modular `p`-group
  `M_{p^n} = ⟨a, b | a^{p^{n-1}} = b^p = 1, b⁻¹ a b = a^{1 + p^{n-2}}⟩`
satisfies:
1. **`natCard_mulAut_modularPGroup`**: `|Aut(M_{p^n})| = p^n * (p - 1)`.
2. **`f_modularPGroup`**: `f(M_{p^n}) = (2p - 1) - (p - 1) / p^{n-1}`.
3. **`accPt_two_mul_prime_sub_one`**: For every prime `p`, `2p - 1` is an accumulation point of
   `ImF` (producing an infinite linear family of accumulation points `3, 5, 9, 13, 21, ...`).
-/

open scoped BigOperators
open Classical

namespace GaussGroupF

local instance finiteSubgroupMod (G : Type*) [Group G] [Fintype G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable local instance fintypeSubgroupMod (G : Type*) [Group G] [Fintype G] :
    Fintype (Subgroup G) := Fintype.ofFinite _

/-- Elements of the modular `p`-group `M_{p^n}` represented as `(a, b) ∈ ZMod (p^(n-1)) × ZMod p`,
    corresponding to `x^a y^b` with `y x y⁻¹ = x^{1 + p^{n-2}}`. -/
@[ext]
structure ModularPGroup (p n : ℕ) where
  a : ZMod (p ^ (n - 1))
  b : ZMod p
  deriving DecidableEq

namespace ModularPGroup

variable {p n : ℕ}

/-- The embedding `b ↦ p^(n-2) * b.val (mod p^(n-1))` used in the semidirect twist. -/
def modEmb (p n : ℕ) (b : ZMod p) : ZMod (p ^ (n - 1)) :=
  ((p ^ (n - 2) * b.val : ℕ) : ZMod (p ^ (n - 1)))

lemma modEmb_zero (p n : ℕ) : modEmb p n 0 = 0 := by simp [modEmb]

lemma modEmb_add [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (b₁ b₂ : ZMod p) :
    modEmb p n (b₁ + b₂) = modEmb p n b₁ + modEmb p n b₂ := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  unfold modEmb
  rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
  have hmod : (b₁ + b₂).val ≡ b₁.val + b₂.val [MOD p] := by
    rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
  have hmul := nat_modEq_mul_left_mod (c := p ^ (n - 2)) hmod
  have hpow : p ^ (n - 2) * p = p ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
  rwa [hpow] at hmul

lemma modEmb_neg [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (b : ZMod p) :
    modEmb p n (-b) = -modEmb p n b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← modEmb_add, neg_add_cancel, modEmb_zero]

lemma modEmb_mul_modEmb [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (b₁ b₂ : ZMod p) :
    modEmb p n b₁ * modEmb p n b₂ = 0 := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  unfold modEmb
  rw [← Nat.cast_mul, ZMod.natCast_zmod_eq_zero_iff_dvd]
  have hle : n - 1 ≤ (n - 2) + (n - 2) := by have := hn.out; omega
  have hdvd : p ^ (n - 1) ∣ p ^ (n - 2) * p ^ (n - 2) := by
    rw [← pow_add]; exact pow_dvd_pow p hle
  have hre : p ^ (n - 2) * b₁.val * (p ^ (n - 2) * b₂.val) =
      (p ^ (n - 2) * p ^ (n - 2)) * (b₁.val * b₂.val) := by ring
  rw [hre]
  exact hdvd.trans (dvd_mul_right _ _)

lemma modEmb_inj [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] :
    Function.Injective (modEmb p n) := by
  intro b₁ b₂ h
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  unfold modEmb at h
  rw [ZMod.natCast_eq_natCast_iff] at h
  have hpow : p ^ (n - 2) * p = p ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
  have h' : p ^ (n - 2) * b₁.val ≡ p ^ (n - 2) * b₂.val [MOD p ^ (n - 2) * p] := hpow.symm ▸ h
  have hmod := nat_modEq_cancel_left (pow_pos hp_pos (n - 2)) h'
  exact ZMod.val_injective p (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt b₁.val_lt, Nat.mod_eq_of_lt b₂.val_lt] at hmod; exact hmod)

lemma modEmb_nsmul [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (m : ℕ) (b : ZMod p) :
    modEmb p n (m • b) = (m : ZMod (p ^ (n - 1))) * modEmb p n b := by
  induction m with
  | zero => simp [modEmb_zero]
  | succ m ih =>
    rw [succ_nsmul, modEmb_add, ih, Nat.cast_succ, add_mul, one_mul]

lemma modEmb_mul_p [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (b : ZMod p) :
    (p : ZMod (p ^ (n - 1))) * modEmb p n b = 0 := by
  have h := modEmb_nsmul (p := p) (n := n) p b
  have hp0 : (p : ℕ) • b = 0 := by simp [nsmul_eq_mul]
  rw [hp0, modEmb_zero] at h
  exact h.symm

lemma modEmb_surj [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (x : ZMod (p ^ (n - 1)))
    (hx : (p : ℕ) • x = 0) : ∃ b : ZMod p, modEmb p n b = x := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
    ZMod.natCast_zmod_eq_zero_iff_dvd] at hx
  have hpow : p ^ (n - 1) = p * p ^ (n - 2) := by
    rw [mul_comm, ← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
  have hx' : p * p ^ (n - 2) ∣ p * x.val := hpow ▸ hx
  obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left hp_pos).mp hx'
  have hq_lt : q < p := by
    have hxl := x.val_lt
    have hpow2 : p ^ (n - 1) = p ^ (n - 2) * p := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
    rw [hq, hpow2] at hxl
    exact lt_of_mul_lt_mul_left hxl (Nat.zero_le _)
  refine ⟨(q : ZMod p), ?_⟩
  unfold modEmb
  rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]

instance [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] : Group (ModularPGroup p n) where
  mul g₁ g₂ := ⟨g₁.a + g₂.a + modEmb p n g₁.b * g₂.a, g₁.b + g₂.b⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.a + modEmb p n g.b * g.a, -g.b⟩
  mul_assoc g₁ g₂ g₃ := by
    ext
    · change (g₁.a + g₂.a + modEmb p n g₁.b * g₂.a) + g₃.a +
          modEmb p n (g₁.b + g₂.b) * g₃.a =
        g₁.a + (g₂.a + g₃.a + modEmb p n g₂.b * g₃.a) +
          modEmb p n g₁.b * (g₂.a + g₃.a + modEmb p n g₂.b * g₃.a)
      rw [modEmb_add]
      have h0 : modEmb p n g₁.b * (modEmb p n g₂.b * g₃.a) = 0 := by
        rw [← mul_assoc, modEmb_mul_modEmb, zero_mul]
      linear_combination -h0
    · change (g₁.b + g₂.b) + g₃.b = g₁.b + (g₂.b + g₃.b); ring
  one_mul g := by
    ext
    · change 0 + g.a + modEmb p n 0 * g.a = g.a; rw [modEmb_zero]; ring
    · change 0 + g.b = g.b; ring
  mul_one g := by
    ext
    · change g.a + 0 + modEmb p n g.b * 0 = g.a; ring
    · change g.b + 0 = g.b; ring
  inv_mul_cancel g := by
    ext
    · change (-g.a + modEmb p n g.b * g.a) + g.a + modEmb p n (-g.b) * g.a = 0
      rw [modEmb_neg]; ring
    · change -g.b + g.b = 0; ring

@[simp] lemma mul_a [Fact p.Prime] [Fact (3 ≤ n)] (g₁ g₂ : ModularPGroup p n) :
    (g₁ * g₂).a = g₁.a + g₂.a + modEmb p n g₁.b * g₂.a := rfl

@[simp] lemma mul_b [Fact p.Prime] [Fact (3 ≤ n)] (g₁ g₂ : ModularPGroup p n) :
    (g₁ * g₂).b = g₁.b + g₂.b := rfl

@[simp] lemma one_a [Fact p.Prime] [Fact (3 ≤ n)] : (1 : ModularPGroup p n).a = 0 := rfl
@[simp] lemma one_b [Fact p.Prime] [Fact (3 ≤ n)] : (1 : ModularPGroup p n).b = 0 := rfl

def equivProd (p n : ℕ) : ModularPGroup p n ≃ ZMod (p ^ (n - 1)) × ZMod p where
  toFun g := (g.a, g.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [hp : Fact p.Prime] [Fact (3 ≤ n)] : Fintype (ModularPGroup p n) :=
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  Fintype.ofEquiv _ (equivProd p n).symm

lemma card [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] :
    Fintype.card (ModularPGroup p n) = p ^ n := by
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  rw [Fintype.card_congr (equivProd p n), Fintype.card_prod, ZMod.card, ZMod.card, ← pow_succ,
    show n - 1 + 1 = n by have := hn.out; omega]

lemma pow_eq [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (g : ModularPGroup p n) (m : ℕ) :
    g ^ m = ⟨(m : ZMod (p ^ (n - 1))) * g.a +
      ((m.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * modEmb p n g.b * g.a,
      (m : ZMod p) * g.b⟩ := by
  induction m with
  | zero => ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext
    · simp only [mul_a, Nat.cast_succ]
      have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hmb : modEmb p n ((m : ZMod p) * g.b) = (m : ZMod (p ^ (n - 1))) * modEmb p n g.b := by
        rw [← nsmul_eq_mul, modEmb_nsmul]
      rw [hchoose, Nat.cast_add, hmb]
      ring
    · simp only [mul_b, Nat.cast_succ]; ring

/-- Under `p = 2 → 4 ≤ n`, `g ^ p = 1 ↔ p • g.a = 0`. -/
lemma pow_p_eq_one_iff [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (hn2 : p = 2 → 4 ≤ n)
    (g : ModularPGroup p n) : g ^ p = 1 ↔ (p : ℕ) • g.a = 0 := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  rw [pow_eq, ModularPGroup.ext_iff]
  simp only [one_a, one_b, ZMod.natCast_self, zero_mul, and_true, nsmul_eq_mul]
  by_cases hp2 : p = 2
  · subst hp2
    have hn4 : 4 ≤ n := hn2 rfl
    have hch : Nat.choose 2 2 = 1 := rfl
    rw [hch, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have hfac : (2 : ZMod (2 ^ (n - 1))) * g.a + modEmb 2 n g.b * g.a =
        ((1 + 2 ^ (n - 3) * g.b.val : ℕ) : ZMod (2 ^ (n - 1))) * ((2 : ZMod (2 ^ (n - 1))) * g.a) := by
      unfold modEmb
      have hpow : 2 ^ (n - 2) = 2 ^ (n - 3) * 2 := by rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
      rw [hpow]; push_cast; ring
    have hunit : IsUnit ((1 + 2 ^ (n - 3) * g.b.val : ℕ) : ZMod (2 ^ (n - 1))) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < n - 1),
        Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hdvd
      have h2 : 2 ∣ 2 ^ (n - 3) * g.b.val := (dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2).mp hdvd
      norm_num at h1
    rw [hfac]
    exact ⟨fun h => by
      have := congrArg (fun z => ((hunit.unit⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) : ZMod (2 ^ (n - 1))) * z) h
      simpa [← mul_assoc, hunit.unit_spec] using this,
      fun h => by rw [h, mul_zero]⟩
  · have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have hdvd : p ∣ p.choose 2 := by
      obtain ⟨t, ht⟩ := hodd
      have hch : p.choose 2 = p * t := by
        have h1 := Nat.choose_two_right p
        rw [h1, ht, show 2 * t + 1 - 1 = 2 * t by omega, mul_comm (2 * t + 1),
          show 2 * t * (2 * t + 1) = 2 * (t * (2 * t + 1)) by ring, Nat.mul_div_right _ (by decide)]
        ring
      rw [hch]; exact dvd_mul_right p t
    obtain ⟨q, hq⟩ := hdvd
    have h0 : ((p.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * modEmb p n g.b = 0 := by
      rw [hq, Nat.cast_mul, mul_comm (p : ZMod (p ^ (n - 1))), mul_assoc, modEmb_mul_p, mul_zero]
    rw [h0, zero_mul, add_zero]

/-- Under `p = 2 → 4 ≤ n`, `g ^ (p ^ (n - 2)) = ⟨p^(n-2) * g.a, 0⟩`. -/
lemma pow_pm2 [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (hn2 : p = 2 → 4 ≤ n)
    (g : ModularPGroup p n) :
    g ^ (p ^ (n - 2)) = ⟨((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * g.a, 0⟩ := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  rw [pow_eq]
  ext
  · have h0 : (((p ^ (n - 2)).choose 2 : ℕ) : ZMod (p ^ (n - 1))) * modEmb p n g.b = 0 := by
      have hdvd : p ∣ (p ^ (n - 2)).choose 2 := by
        rw [Nat.choose_two_right]
        by_cases hp2 : p = 2
        · subst hp2
          have hn4 : 4 ≤ n := hn2 rfl
          have hpow : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
            congr 1; omega
          rw [hpow, show 4 * 2 ^ (n - 4) * (4 * 2 ^ (n - 4) - 1) =
              2 * (2 * 2 ^ (n - 4) * (4 * 2 ^ (n - 4) - 1)) by ring,
            Nat.mul_div_right _ (by decide)]
          exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
        · have hodd : Odd (p ^ (n - 2)) := (hp.out.odd_of_ne_two hp2).pow
          obtain ⟨t, ht⟩ := hodd
          have hsub : p ^ (n - 2) - 1 = 2 * t := by omega
          rw [hsub, show p ^ (n - 2) * (2 * t) = 2 * (p ^ (n - 2) * t) by ring,
            Nat.mul_div_right _ (by decide)]
          exact (dvd_pow_self p (by have := hn.out; omega)).trans (dvd_mul_right _ _)
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Nat.cast_mul, mul_comm (p : ZMod (p ^ (n - 1))), mul_assoc, modEmb_mul_p, mul_zero]
    rw [h0, zero_mul, add_zero]
  · have hdvd : p ∣ p ^ (n - 2) := dvd_pow_self p (by have := hn.out; omega)
    rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, zero_mul]

lemma pow_pm1_eq_one [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (hn2 : p = 2 → 4 ≤ n)
    (g : ModularPGroup p n) : g ^ (p ^ (n - 1)) = 1 := by
  have hpow : p ^ (n - 1) = p ^ (n - 2) * p := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
  rw [hpow, pow_mul, pow_pm2 hn2, pow_eq]
  ext
  · simp only [one_a, modEmb_zero, mul_zero, zero_mul, add_zero, ← mul_assoc, ← Nat.cast_mul,
      mul_comm p, ← hpow, ZMod.natCast_self]
  · simp

lemma isUnit_iff_not_dvd_p [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (a : ZMod (p ^ (n - 1))) :
    IsUnit a ↔ ¬ p ∣ a.val := by
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by have := hn.out; omega : 0 < n - 1),
    Nat.coprime_comm, hp.out.coprime_iff_not_dvd]

/-- `orderOf g = p^(n-1) ↔ IsUnit g.a`. -/
lemma orderOf_eq_pm1_iff [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (hn2 : p = 2 → 4 ≤ n)
    (g : ModularPGroup p n) : orderOf g = p ^ (n - 1) ↔ IsUnit g.a := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  have hdvd_pm1 : orderOf g ∣ p ^ (n - 1) := orderOf_dvd_of_pow_eq_one (pow_pm1_eq_one hn2 g)
  have hne_pm2 : g ^ (p ^ (n - 2)) ≠ 1 ↔ IsUnit g.a := by
    rw [pow_pm2 hn2, ne_eq, ModularPGroup.ext_iff, isUnit_iff_not_dvd_p]
    simp only [one_a, one_b, and_true]
    conv_lhs => rw [← ZMod.natCast_zmod_val g.a]
    rw [← Nat.cast_mul, ZMod.natCast_zmod_eq_zero_iff_dvd]
    have hpow : p ^ (n - 1) = p ^ (n - 2) * p := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
    have hiff : ∀ m : ℕ, p ^ (n - 1) ∣ p ^ (n - 2) * m ↔ p ^ (n - 2) * p ∣ p ^ (n - 2) * m :=
      fun m => by rw [hpow]
    rw [hiff g.a.val, Nat.mul_dvd_mul_iff_left (pow_pos hp_pos _)]
  rw [← hne_pm2]
  constructor
  · intro hord h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hd
    have hle := Nat.le_of_dvd (pow_pos hp_pos _) hd
    have hlt : p ^ (n - 2) < p ^ (n - 1) := Nat.pow_lt_pow_right hp.out.one_lt (by have := hn.out; omega)
    omega
  · intro hne
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd_pm1
    have hkeq : k = n - 1 := by
      by_cases h : k = n - 1
      · exact h
      · exfalso
        have hk_le2 : k ≤ n - 2 := by have := hn.out; omega
        apply hne
        have hd : orderOf g ∣ p ^ (n - 2) := hk ▸ pow_dvd_pow p hk_le2
        exact orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hk, hkeq]

/-- Exact automorphism group order: `|Aut(M_{p^n})| = p^n * (p - 1)`. -/
theorem natCard_mulAut_modularPGroup [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (hn2 : p = 2 → 4 ≤ n) :
    Nat.card (MulAut (ModularPGroup p n)) = p ^ n * (p - 1) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  let x : ModularPGroup p n := ⟨1, 0⟩
  let y : ModularPGroup p n := ⟨0, 1⟩
  have hx_pow : ∀ m : ℕ, x ^ m = ⟨(m : ZMod (p ^ (n - 1))), 0⟩ := fun m => by
    rw [pow_eq]; simp [x, modEmb_zero]
  have hy_pow : ∀ m : ℕ, y ^ m = ⟨0, (m : ZMod p)⟩ := fun m => by
    rw [pow_eq]; simp [y]
  have hg_decomp : ∀ g : ModularPGroup p n, g = x ^ g.a.val * y ^ g.b.val := fun g => by
    rw [hx_pow, hy_pow]
    ext <;> simp [modEmb_zero, ZMod.natCast_zmod_val]
  have hproj_dvd : p ∣ p ^ (n - 1) := dvd_pow_self p (by have := hn.out; omega)
  let proj : ZMod (p ^ (n - 1)) →+* ZMod p := ZMod.castHom hproj_dvd (ZMod p)
  have hproj_emb : ∀ b : ZMod p, proj (modEmb p n b) = 0 := fun b => by
    change ZMod.castHom hproj_dvd (ZMod p) ((p ^ (n - 2) * b.val : ℕ) : ZMod (p ^ (n - 1))) = 0
    rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by have := hn.out; omega : n - 2 ≠ 0), zero_mul]
  let T := (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p
  have hφ_prop : ∀ φ : MulAut (ModularPGroup p n),
      IsUnit (φ x).a ∧ (φ y).b = 1 ∧ ∃ u : ZMod p, modEmb p n u = (φ y).a := by
    intro φ
    have hx_ord : orderOf (φ x) = p ^ (n - 1) := by
      rw [φ.orderOf_eq, orderOf_eq_pm1_iff hn2]; exact isUnit_one
    have ha_unit : IsUnit (φ x).a := (orderOf_eq_pm1_iff hn2 _).mp hx_ord
    have hy_p : (φ y) ^ p = 1 := by
      rw [← map_pow, hy_pow]
      have : (⟨0, (p : ZMod p)⟩ : ModularPGroup p n) = 1 := by ext <;> simp
      rw [this, map_one]
    have hy_a_p : (p : ℕ) • (φ y).a = 0 := (pow_p_eq_one_iff hn2 _).mp hy_p
    obtain ⟨u, hu⟩ := modEmb_surj (φ y).a hy_a_p
    have hrel : y * x = x * x ^ (p ^ (n - 2)) * y := by
      rw [hx_pow]
      ext
      · simp only [mul_a, mul_b, x, y, modEmb, ZMod.val_one, ZMod.val_zero, mul_one, mul_zero,
          Nat.cast_zero, zero_mul, add_zero, zero_add]
      · simp [x, y]
    have hφrel := congrArg φ hrel
    rw [map_mul, map_mul, map_mul, map_pow, pow_pm2 hn2] at hφrel
    have hfa := congrArg ModularPGroup.a hφrel
    simp only [mul_a, mul_b, add_zero, ← hu] at hfa
    have hzero_mb : modEmb p n (φ x).b * modEmb p n u = 0 := modEmb_mul_modEmb _ _
    have h1emb : ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = modEmb p n 1 := by
      simp [modEmb, ZMod.val_one]
    have hzero_p : modEmb p n (φ x).b * (modEmb p n 1 * (φ x).a) = 0 := by
      rw [← mul_assoc, modEmb_mul_modEmb, zero_mul]
    have heq_emb : modEmb p n (φ y).b * (φ x).a = modEmb p n 1 * (φ x).a := by
      rw [h1emb] at hfa
      linear_combination hfa + hzero_mb + hzero_p
    have hcancel : modEmb p n (φ y).b = modEmb p n 1 := by
      have := congrArg (fun z => z * ((ha_unit.unit⁻¹ : (ZMod (p ^ (n - 1)))ˣ) : ZMod (p ^ (n - 1)))) heq_emb
      simpa [mul_assoc, ha_unit.unit_spec] using this
    exact ⟨ha_unit, modEmb_inj hcancel, u, hu⟩
  -- Construct automorphism from `(ua, b, u) : T` via `g ↦ x_img ^ g.a.val * y_img ^ g.b.val`
  let mkAut : T → MulAut (ModularPGroup p n) := fun ⟨ua, b, u⟩ =>
    let x_img : ModularPGroup p n := ⟨(ua : ZMod (p ^ (n - 1))), b⟩
    let y_img : ModularPGroup p n := ⟨modEmb p n u, 1⟩
    have hx_pow_pm1 : x_img ^ (p ^ (n - 1)) = 1 := pow_pm1_eq_one hn2 x_img
    have hy_pow_p : y_img ^ p = 1 := (pow_p_eq_one_iff hn2 y_img).mpr (by
      change (p : ℕ) • modEmb p n u = 0; rw [nsmul_eq_mul, modEmb_mul_p])
    have hx_pow_mod : ∀ m : ℕ, x_img ^ m = x_img ^ (m % p ^ (n - 1)) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (p ^ (n - 1))]
      rw [pow_add, pow_mul, hx_pow_pm1, one_pow, one_mul]
    have hy_pow_mod : ∀ m : ℕ, y_img ^ m = y_img ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p]
      rw [pow_add, pow_mul, hy_pow_p, one_pow, one_mul]
    have hcomm_z : ∀ g : ModularPGroup p n, x_img ^ (p ^ (n - 2)) * g = g * x_img ^ (p ^ (n - 2)) := fun g => by
      rw [pow_pm2 hn2]
      have h1emb : ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = modEmb p n 1 := by
        simp [modEmb, ZMod.val_one]
      ext
      · simp only [mul_a, modEmb_zero, zero_mul, add_zero]
        rw [h1emb, ← mul_assoc, modEmb_mul_modEmb, zero_mul, add_zero, add_comm]
      · simp [add_comm]
    have hrel_xy : y_img * x_img = x_img * x_img ^ (p ^ (n - 2)) * y_img := by
      rw [pow_pm2 hn2]
      have h1emb : ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = modEmb p n 1 := by
        simp [modEmb, ZMod.val_one]
      ext
      · simp only [mul_a, mul_b, add_zero, x_img, y_img, h1emb]
        have h01 : modEmb p n b * (modEmb p n 1 * (ua : ZMod (p ^ (n - 1)))) = 0 := by
          rw [← mul_assoc, modEmb_mul_modEmb, zero_mul]
        have h02 : modEmb p n b * modEmb p n u = 0 := modEmb_mul_modEmb _ _
        linear_combination -h01 - h02
      · simp [x_img, y_img, add_comm]
    have hrel_xm : ∀ m : ℕ, y_img * x_img ^ m = x_img ^ (m + m * p ^ (n - 2)) * y_img := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        calc y_img * x_img ^ (m + 1)
            = (y_img * x_img ^ m) * x_img := by rw [pow_succ, mul_assoc]
          _ = x_img ^ (m + m * p ^ (n - 2)) * (y_img * x_img) := by rw [ih, mul_assoc]
          _ = x_img ^ (m + m * p ^ (n - 2)) * (x_img * x_img ^ (p ^ (n - 2)) * y_img) := by rw [hrel_xy]
          _ = x_img ^ (m + 1 + (m + 1) * p ^ (n - 2)) * y_img := by
              have hexp : m + 1 + (m + 1) * p ^ (n - 2) = (m + m * p ^ (n - 2)) + 1 + p ^ (n - 2) := by ring
              conv_rhs => rw [hexp, pow_add, pow_add, pow_one]
              simp only [mul_assoc]
    have hrel_yk_xm : ∀ k m : ℕ,
        y_img ^ k * x_img ^ m = x_img ^ (m + k * m * p ^ (n - 2)) * y_img ^ k := fun k => by
      induction k with
      | zero => intro m; simp
      | succ k ih =>
        intro m
        calc y_img ^ (k + 1) * x_img ^ m
            = y_img ^ k * (y_img * x_img ^ m) := by rw [pow_succ, mul_assoc]
          _ = y_img ^ k * (x_img ^ (m + m * p ^ (n - 2)) * y_img) := by rw [hrel_xm]
          _ = (y_img ^ k * x_img ^ (m + m * p ^ (n - 2))) * y_img := by rw [mul_assoc]
          _ = x_img ^ ((m + m * p ^ (n - 2)) + k * (m + m * p ^ (n - 2)) * p ^ (n - 2)) *
                (y_img ^ k * y_img) := by rw [ih, mul_assoc]
          _ = x_img ^ (m + (k + 1) * m * p ^ (n - 2)) * y_img ^ (k + 1) := by
              rw [← pow_succ]; congr 1
              rw [hx_pow_mod, hx_pow_mod (m + (k + 1) * m * p ^ (n - 2))]
              congr 1
              change ((m + m * p ^ (n - 2)) + k * (m + m * p ^ (n - 2)) * p ^ (n - 2)) ≡
                (m + (k + 1) * m * p ^ (n - 2)) [MOD p ^ (n - 1)]
              rw [Nat.modEq_iff_dvd]
              have hdiff : ((m + (k + 1) * m * p ^ (n - 2) : ℕ) : ℤ) -
                  (((m + m * p ^ (n - 2)) + k * (m + m * p ^ (n - 2)) * p ^ (n - 2) : ℕ) : ℤ) =
                  -((k * m : ℤ) * ((p ^ (n - 2) * p ^ (n - 2) : ℕ) : ℤ)) := by push_cast; ring
              rw [hdiff, dvd_neg]
              have hdvd : p ^ (n - 1) ∣ p ^ (n - 2) * p ^ (n - 2) := by
                rw [← pow_add]; exact pow_dvd_pow p (by have := hn.out; omega)
              exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) _
    let ψ : ModularPGroup p n →* ModularPGroup p n :=
      { toFun := fun g => x_img ^ g.a.val * y_img ^ g.b.val
        map_one' := by simp
        map_mul' := fun g₁ g₂ => by
          rw [mul_assoc (x_img ^ g₁.a.val), ← mul_assoc (y_img ^ g₁.b.val), hrel_yk_xm,
            mul_assoc (x_img ^ _), ← mul_assoc (x_img ^ g₁.a.val), ← pow_add, ← pow_add]
          congr 1
          · rw [hx_pow_mod, hx_pow_mod (g₁.a.val + (g₂.a.val + g₁.b.val * g₂.a.val * p ^ (n - 2)))]
            congr 1
            have hcast : ((g₁ * g₂).a.val : ZMod (p ^ (n - 1))) =
                ((g₁.a.val + (g₂.a.val + g₁.b.val * g₂.a.val * p ^ (n - 2)) : ℕ) : ZMod (p ^ (n - 1))) := by
              rw [ZMod.natCast_zmod_val, mul_a]
              unfold modEmb
              simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
              ring
            rw [ZMod.natCast_eq_natCast_iff] at hcast
            exact hcast
          · rw [hy_pow_mod, hy_pow_mod (g₁.b.val + g₂.b.val)]
            congr 1
            have hcast : ((g₁ * g₂).b.val : ZMod p) = ((g₁.b.val + g₂.b.val : ℕ) : ZMod p) := by
              rw [ZMod.natCast_zmod_val, mul_b, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [ZMod.natCast_eq_natCast_iff] at hcast
            exact hcast }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro g hg
      have hpa : proj g.a = 0 := by
        have hfa := congrArg (fun z : ModularPGroup p n => proj z.a) hg
        change proj (x_img ^ g.a.val * y_img ^ g.b.val).a = proj 0 at hfa
        rw [pow_eq, pow_eq] at hfa
        simp only [mul_a, x_img, y_img, map_add, map_mul, map_zero, hproj_emb, zero_mul, mul_zero,
          add_zero] at hfa
        have hpa_u : proj (ua : ZMod (p ^ (n - 1))) ≠ 0 := by
          intro h0
          have hu_ndvd : ¬ p ∣ (ua : ZMod (p ^ (n - 1))).val := (isUnit_iff_not_dvd_p _).mp ua.isUnit
          apply hu_ndvd
          rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
          have : proj (ua : ZMod (p ^ (n - 1))) = ((ua : ZMod (p ^ (n - 1))).val : ZMod p) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (ua : ZMod (p ^ (n - 1)))]
            rw [map_natCast]
          rwa [← this]
        have hga : proj (g.a.val : ZMod (p ^ (n - 1))) = proj g.a := by rw [ZMod.natCast_zmod_val]
        rw [hga] at hfa
        exact (mul_eq_zero.mp hfa).resolve_right hpa_u
      have hdvd_a : p ∣ g.a.val := by
        rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
        have : proj g.a = (g.a.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val g.a]; rw [map_natCast]
        rwa [← this]
      have hgb : g.b = 0 := by
        have hfb := congrArg ModularPGroup.b hg
        change (x_img ^ g.a.val * y_img ^ g.b.val).b = 0 at hfb
        rw [mul_b, pow_eq, pow_eq] at hfb
        simp only [x_img, y_img, mul_one, ZMod.natCast_zmod_val] at hfb
        rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_a, zero_mul, zero_add] at hfb
        exact hfb
      have hga0 : g.a = 0 := by
        change x_img ^ g.a.val * y_img ^ g.b.val = 1 at hg
        rw [hgb, ZMod.val_zero, pow_zero, mul_one] at hg
        have hord_x : orderOf x_img = p ^ (n - 1) := (orderOf_eq_pm1_iff hn2 x_img).mpr ua.isUnit
        have hdvd := orderOf_dvd_of_pow_eq_one hg
        rw [hord_x] at hdvd
        have hv0 : g.a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd g.a.val_lt
        rw [← ZMod.natCast_zmod_val g.a, hv0, Nat.cast_zero]
      exact ModularPGroup.ext hga0 hgb
    MulEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  have hmk_x : ∀ t : T, mkAut t x = ⟨(t.1 : ZMod (p ^ (n - 1))), t.2.1⟩ := fun ⟨ua, b, u⟩ => by
    change (⟨(ua : ZMod (p ^ (n - 1))), b⟩ : ModularPGroup p n) ^ (1 : ZMod (p ^ (n - 1))).val *
      (⟨modEmb p n u, 1⟩ : ModularPGroup p n) ^ (0 : ZMod p).val = _
    have h1 : (1 : ZMod (p ^ (n - 1))).val = 1 :=
      ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by have := hn.out; omega)))
    simp [h1]
  have hmk_y : ∀ t : T, mkAut t y = ⟨modEmb p n t.2.2, 1⟩ := fun ⟨ua, b, u⟩ => by
    change (⟨(ua : ZMod (p ^ (n - 1))), b⟩ : ModularPGroup p n) ^ (0 : ZMod (p ^ (n - 1))).val *
      (⟨modEmb p n u, 1⟩ : ModularPGroup p n) ^ (1 : ZMod p).val = _
    simp [ZMod.val_one]
  let e : MulAut (ModularPGroup p n) ≃ T :=
    { toFun := fun φ =>
        ((hφ_prop φ).1.unit, (φ x).b, Classical.choose (hφ_prop φ).2.2)
      invFun := mkAut
      left_inv := fun φ => by
        have h1 := hmk_x ((hφ_prop φ).1.unit, (φ x).b, Classical.choose (hφ_prop φ).2.2)
        have h2 := hmk_y ((hφ_prop φ).1.unit, (φ x).b, Classical.choose (hφ_prop φ).2.2)
        have hmx : mkAut ((hφ_prop φ).1.unit, (φ x).b, Classical.choose (hφ_prop φ).2.2) x = φ x := by
          rw [h1]; exact ModularPGroup.ext ((hφ_prop φ).1.unit_spec) rfl
        have hmy : mkAut ((hφ_prop φ).1.unit, (φ x).b, Classical.choose (hφ_prop φ).2.2) y = φ y := by
          rw [h2]; exact ModularPGroup.ext (Classical.choose_spec (hφ_prop φ).2.2) (hφ_prop φ).2.1.symm
        exact MulEquiv.ext fun g => by
          conv_lhs => rw [hg_decomp g]
          conv_rhs => rw [hg_decomp g]
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hmx, hmy]
      right_inv := fun ⟨ua, b, u⟩ => by
        apply Prod.ext
        · apply Units.ext
          change (mkAut (ua, b, u) x).a = _
          rw [hmk_x (ua, b, u)]
        · apply Prod.ext
          · change (mkAut (ua, b, u) x).b = _
            rw [hmk_x (ua, b, u)]
          · apply modEmb_inj (p := p) (n := n)
            have hspec := Classical.choose_spec (hφ_prop (mkAut (ua, b, u))).2.2
            rw [hspec, hmk_y (ua, b, u)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  rw [Nat.totient_prime_pow hp.out (by have := hn.out; omega : 0 < n - 1)]
  have hpow : p ^ (n - 1 - 1) * (p * p) = p ^ n := by
    rw [← pow_two, ← pow_add, show n - 1 - 1 + 2 = n by have := hn.out; omega]
  calc p ^ (n - 1 - 1) * (p - 1) * (p * p)
      = (p ^ (n - 1 - 1) * (p * p)) * (p - 1) := by ring
    _ = p ^ n * (p - 1) := by rw [hpow]

/-- The abelian maximal subgroup `A = ⟨x^p, y⟩ ≅ ℤ/p^(n-2)ℤ × ℤ/pℤ` of `M_{p^n}`. -/
def abelianMaxSub (p n : ℕ) [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] :
    Subgroup (ModularPGroup p n) where
  carrier := {g | p ∣ g.a.val}
  one_mem' := by simp
  mul_mem' := fun {g₁ g₂} h1 h2 => by
    have hp_pos : 0 < p := hp.out.pos
    haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
    change p ∣ g₁.a.val at h1
    change p ∣ g₂.a.val at h2
    change p ∣ (g₁.a + g₂.a + modEmb p n g₁.b * g₂.a).val
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd] at h1 h2 ⊢
    have hproj_dvd : p ∣ p ^ (n - 1) := dvd_pow_self p (by have := hn.out; omega)
    let proj : ZMod (p ^ (n - 1)) →+* ZMod p := ZMod.castHom hproj_dvd (ZMod p)
    have hproj_val : ∀ z : ZMod (p ^ (n - 1)), proj z = (z.val : ZMod p) := fun z => by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
    have hproj_emb : proj (modEmb p n g₁.b) = 0 := by
      change ZMod.castHom hproj_dvd (ZMod p) ((p ^ (n - 2) * g₁.b.val : ℕ) : ZMod (p ^ (n - 1))) = 0
      rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
        zero_pow (by have := hn.out; omega : n - 2 ≠ 0), zero_mul]
    rw [← hproj_val, map_add, map_add, map_mul, hproj_val, hproj_val, h1, h2, hproj_emb,
      zero_mul, add_zero, add_zero]
  inv_mem' := fun {g} hg => by
    have hp_pos : 0 < p := hp.out.pos
    haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
    change p ∣ g.a.val at hg
    change p ∣ (-g.a + modEmb p n g.b * g.a).val
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd] at hg ⊢
    have hproj_dvd : p ∣ p ^ (n - 1) := dvd_pow_self p (by have := hn.out; omega)
    let proj : ZMod (p ^ (n - 1)) →+* ZMod p := ZMod.castHom hproj_dvd (ZMod p)
    have hproj_val : ∀ z : ZMod (p ^ (n - 1)), proj z = (z.val : ZMod p) := fun z => by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
    have hproj_emb : proj (modEmb p n g.b) = 0 := by
      change ZMod.castHom hproj_dvd (ZMod p) ((p ^ (n - 2) * g.b.val : ℕ) : ZMod (p ^ (n - 1))) = 0
      rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
        zero_pow (by have := hn.out; omega : n - 2 ≠ 0), zero_mul]
    rw [← hproj_val, map_add, map_neg, map_mul, hproj_val, hg, hproj_emb, zero_mul, neg_zero, add_zero]

/-- Explicit isomorphism `Multiplicative (ZMod (p^(n-2)) × ZMod p) ≃* abelianMaxSub p n`. -/
lemma abelianMaxSub_equiv [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] :
    Nonempty (Multiplicative (ZMod (p ^ (n - 2)) × ZMod p) ≃* abelianMaxSub p n) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  haveI : NeZero (p ^ (n - 2)) := ⟨(pow_pos hp_pos _).ne'⟩
  have hpow : p * p ^ (n - 2) = p ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, show n - 2 + 1 = n - 1 by have := hn.out; omega]
  let φ : Multiplicative (ZMod (p ^ (n - 2)) × ZMod p) →* abelianMaxSub p n :=
    { toFun := fun z =>
        ⟨⟨((p * (Multiplicative.toAdd z).1.val : ℕ) : ZMod (p ^ (n - 1))), (Multiplicative.toAdd z).2⟩, by
          have hlt : p * (Multiplicative.toAdd z).1.val < p ^ (n - 1) := by
            rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left (Multiplicative.toAdd z).1.val_lt hp_pos
          change p ∣ (((p * (Multiplicative.toAdd z).1.val : ℕ) : ZMod (p ^ (n - 1))).val)
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right p _⟩
      map_one' := by apply Subtype.ext; ext <;> simp
      map_mul' := fun z₁ z₂ => by
        set x₁ := (Multiplicative.toAdd z₁).1
        set y₁ := (Multiplicative.toAdd z₁).2
        set x₂ := (Multiplicative.toAdd z₂).1
        set y₂ := (Multiplicative.toAdd z₂).2
        apply Subtype.ext; ext
        · change ((p * (x₁ + x₂).val : ℕ) : ZMod (p ^ (n - 1))) =
            ((p * x₁.val : ℕ) : ZMod (p ^ (n - 1))) + ((p * x₂.val : ℕ) : ZMod (p ^ (n - 1))) +
            modEmb p n y₁ * ((p * x₂.val : ℕ) : ZMod (p ^ (n - 1)))
          have h0 : modEmb p n y₁ * ((p * x₂.val : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
            rw [Nat.cast_mul, ← mul_assoc, mul_comm (modEmb p n y₁), modEmb_mul_p, zero_mul]
          rw [h0, add_zero, ← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
          have hmod : (x₁ + x₂).val ≡ x₁.val + x₂.val [MOD p ^ (n - 2)] := by
            rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
          have hmul := nat_modEq_mul_left_mod (c := p) hmod
          rwa [hpow] at hmul
        · rfl }
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro z₁ z₂ h
    set x₁ := (Multiplicative.toAdd z₁).1
    set y₁ := (Multiplicative.toAdd z₁).2
    set x₂ := (Multiplicative.toAdd z₂).1
    set y₂ := (Multiplicative.toAdd z₂).2
    have ha : ((p * x₁.val : ℕ) : ZMod (p ^ (n - 1))) = ((p * x₂.val : ℕ) : ZMod (p ^ (n - 1))) :=
      congrArg (fun u : abelianMaxSub p n => u.1.a) h
    have hb : y₁ = y₂ := congrArg (fun u : abelianMaxSub p n => u.1.b) h
    rw [ZMod.natCast_eq_natCast_iff] at ha
    have ha' : p * x₁.val ≡ p * x₂.val [MOD p * p ^ (n - 2)] := hpow.symm ▸ ha
    have hmod := nat_modEq_cancel_left hp_pos ha'
    have hx : x₁ = x₂ := ZMod.val_injective (p ^ (n - 2)) (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt x₁.val_lt, Nat.mod_eq_of_lt x₂.val_lt] at hmod; exact hmod)
    exact Multiplicative.toAdd.injective (Prod.ext hx hb)
  · rintro ⟨⟨a, b⟩, ha⟩
    obtain ⟨q, hq⟩ := ha
    have hq_lt : q < p ^ (n - 2) := by
      have hal := a.val_lt
      rw [hq, ← hpow] at hal
      exact lt_of_mul_lt_mul_left hal (Nat.zero_le _)
    refine ⟨Multiplicative.ofAdd ((q : ZMod (p ^ (n - 2))), b), ?_⟩
    apply Subtype.ext; ext
    · change ((p * (q : ZMod (p ^ (n - 2))).val : ℕ) : ZMod (p ^ (n - 1))) = a
      rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
    · rfl

/-- Every proper noncyclic subgroup of `M_{p^n}` lies inside `abelianMaxSub p n`. -/
lemma noncyclic_proper_le_abelianMaxSub [hp : Fact p.Prime] [hn : Fact (3 ≤ n)]
    (hn2 : p = 2 → 4 ≤ n) (H : Subgroup (ModularPGroup p n))
    (hnc : ¬ IsCyclic H) (hne : H ≠ ⊤) : H ≤ abelianMaxSub p n := by
  have hp_pos : 0 < p := hp.out.pos
  intro g hg
  by_contra hnot
  have hunit : IsUnit g.a := (isUnit_iff_not_dvd_p g.a).mpr hnot
  have hord : orderOf g = p ^ (n - 1) := (orderOf_eq_pm1_iff hn2 g).mpr hunit
  have hcard_H_dvd : Nat.card H ∣ p ^ n := by
    have h := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := ModularPGroup p n), card] at h
  have hcard_zpow : p ^ (n - 1) ≤ Nat.card H := by
    have hle : Subgroup.zpowers (⟨g, hg⟩ : H) ≤ ⊤ := le_top
    have hd := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers (⟨g, hg⟩ : H))
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord] at hd
    exact Nat.le_of_dvd Nat.card_pos hd
  obtain ⟨m, hmn, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hcard_H_dvd
  have hm_ge : n - 1 ≤ m := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hm ▸ hcard_zpow)
  rcases (by omega : m = n - 1 ∨ m = n) with rfl | rfl
  · apply hnc
    have htop : Subgroup.zpowers (⟨g, hg⟩ : H) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord, hm])
    refine ⟨⟨g, hg⟩, fun x => ?_⟩
    have hx : x ∈ Subgroup.zpowers (⟨g, hg⟩ : H) := htop.symm ▸ trivial
    exact Subgroup.mem_zpowers_iff.mp hx
  · exact hne (Subgroup.eq_top_of_card_eq H (by rw [hm, Nat.card_eq_fintype_card, card]))

/-- `M_{p^n}` is noncyclic (in fact nonabelian). -/
lemma not_isCyclic_modularPGroup [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] :
    ¬ IsCyclic (ModularPGroup p n) := by
  intro ⟨g, hg⟩
  have hcomm : ∀ u v : ModularPGroup p n, u * v = v * u := by
    intro u v
    obtain ⟨m, rfl⟩ := hg u
    obtain ⟨k, rfl⟩ := hg v
    rw [← zpow_add, add_comm, zpow_add]
  have hxy := congrArg ModularPGroup.a (hcomm ⟨1, 0⟩ ⟨0, 1⟩)
  simp only [mul_a, modEmb_zero, zero_mul, add_zero, zero_add, mul_one] at hxy
  have h0 : modEmb p n 1 = 0 := by linear_combination -hxy
  have h10 : (1 : ZMod p) = 0 := modEmb_inj (h0.trans (modEmb_zero p n).symm)
  exact one_ne_zero h10

/-- **Theorem C (Exact formula for modular `p`-groups `M_{p^n}`):**
    For every prime `p` and `n ≥ 3` (with `n ≥ 4` when `p = 2`),
      `f(M_{p^n}) = (2p - 1) - (p - 1) / p^{n-1}`. -/
theorem f_modularPGroup (p n : ℕ) [hp : Fact p.Prime] [hn : Fact (3 ≤ n)] (hn2 : p = 2 → 4 ≤ n) :
    f (ModularPGroup p n) = ((2 * p - 1 : ℕ) : ℚ) - ((p - 1 : ℕ) : ℚ) / (p ^ (n - 1) : ℚ) := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero (p ^ (n - 2)) := ⟨(pow_pos hp_pos _).ne'⟩
  unfold f
  rw [S_eq_card_add_noncyclic, card]
  let A := abelianMaxSub p n
  have htop_nc : ¬ IsCyclic (⊤ : Subgroup (ModularPGroup p n)) := by
    intro hcyc
    apply not_isCyclic_modularPGroup (p := p) (n := n)
    obtain ⟨g, hg⟩ := hcyc
    refine ⟨g.1, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hg ⟨x, trivial⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  have htop_mem : (⊤ : Subgroup (ModularPGroup p n)) ∈
      Finset.univ.filter (fun H : Subgroup (ModularPGroup p n) => ¬ IsCyclic H) := by
    simp [htop_nc]
  rw [← Finset.add_sum_erase _ _ htop_mem]
  have htop_aut : Nat.card (MulAut (⊤ : Subgroup (ModularPGroup p n))) = p ^ n * (p - 1) := by
    rw [natCard_mulAut_congr Subgroup.topEquiv, natCard_mulAut_modularPGroup hn2]
  rw [htop_aut]
  -- Biject noncyclic proper subgroups of `M_{p^n}` with noncyclic subgroups of `A`
  let mapSub : Subgroup A → Subgroup (ModularPGroup p n) := fun K => K.map A.subtype
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have h1 : (⟨1, 0⟩ : ModularPGroup p n) ∈ A := htop.symm ▸ trivial
    change p ∣ (1 : ZMod (p ^ (n - 1))).val at h1
    have hval1 : (1 : ZMod (p ^ (n - 1))).val = 1 :=
      ZMod.val_one_eq_one_mod _ |>.trans
        (Nat.mod_eq_of_lt (one_lt_pow₀ hp.out.one_lt (by have := hn.out; omega)))
    rw [hval1] at h1
    exact hp.out.not_dvd_one h1
  have hsum_A :
      ∑ H ∈ (Finset.univ.filter (fun H : Subgroup (ModularPGroup p n) => ¬ IsCyclic H)).erase ⊤,
          Nat.card (MulAut H) =
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup A => ¬ IsCyclic K),
          Nat.card (MulAut K) := by
    symm
    refine Finset.sum_nbij mapSub ?_ ?_ ?_ ?_
    · intro K hK
      rw [Finset.mem_filter] at hK
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun hEq => hA_ne_top (top_le_iff.mp (hEq ▸ Subgroup.map_subtype_le K)),
        Finset.mem_univ _, fun hcyc => hK.2 ?_⟩
      have mkEquiv : ∀ L : Subgroup A, (L : Type _) ≃* (mapSub L : Type _) := fun L =>
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            have hy : ∃ a : A, a ∈ L ∧ A.subtype a = y.1 := y.2
            ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
          left_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext
            exact (Classical.choose_spec (show ∃ a : A, a ∈ L ∧ A.subtype a = x.1.1 from ⟨x.1, x.2, rfl⟩)).2
          right_inv := fun y => by
            apply Subtype.ext
            exact (Classical.choose_spec (show ∃ a : A, a ∈ L ∧ A.subtype a = y.1 from y.2)).2
          map_mul' := fun _ _ => rfl }
      have eK : (K : Type _) ≃* (mapSub K : Type _) := mkEquiv K
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨eK.symm g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (eK x)
      exact ⟨m, by have := congrArg eK.symm hm; simpa [map_zpow] using this⟩
    · intro K₁ _ K₂ _ hEq
      ext x
      have := congrArg (fun L : Subgroup (ModularPGroup p n) => (x : ModularPGroup p n) ∈ L) hEq
      simpa [mapSub] using this
    · intro H hH
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hH
      have hle : H ≤ A := noncyclic_proper_le_abelianMaxSub hn2 H hH.2.2 hH.1
      let K : Subgroup A := H.subgroupOf A
      have hmap : mapSub K = H := Subgroup.map_subgroupOf_eq_of_le hle
      refine ⟨K, ?_, hmap⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hcyc => hH.2.2 ?_⟩
      have eK : (K : Type _) ≃* (H : Type _) :=
        ({ toFun := fun x => ⟨x.1.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
           invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_mul' := fun _ _ => rfl } : (K : Type _) ≃* (H : Type _))
      obtain ⟨g, hg⟩ := hcyc
      refine ⟨eK g, fun x => ?_⟩
      obtain ⟨m, hm⟩ := hg (eK.symm x)
      exact ⟨m, by have := congrArg eK hm; simpa [map_zpow] using this⟩
    · intro K _
      have eK : (K : Type _) ≃* (mapSub K : Type _) :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            have hy : ∃ a : A, a ∈ K ∧ A.subtype a = y.1 := y.2
            ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
          left_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext
            exact (Classical.choose_spec (show ∃ a : A, a ∈ K ∧ A.subtype a = x.1.1 from ⟨x.1, x.2, rfl⟩)).2
          right_inv := fun y => by
            apply Subtype.ext
            exact (Classical.choose_spec (show ∃ a : A, a ∈ K ∧ A.subtype a = y.1 from y.2)).2
          map_mul' := fun _ _ => rfl }
      exact natCard_mulAut_congr eK
  rw [hsum_A]
  -- Evaluate `∑_{K ≤ A, noncyclic} |Aut(K)|` via `A ≃* Multiplicative (ZMod (p^(n-2)) × ZMod p)`
  obtain ⟨eA⟩ := abelianMaxSub_equiv (p := p) (n := n)
  let eSub : Subgroup A ≃ Subgroup (Multiplicative (ZMod (p ^ (n - 2)) × ZMod p)) :=
    { toFun := fun K => K.map eA.symm.toMonoidHom
      invFun := fun L => L.map eA.toMonoidHom
      left_inv := fun K => by
        ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ => by
          have : z = x := by
            rw [← hxy, ← hyz]
            change z = eA (eA.symm z)
            rw [eA.apply_symm_apply]
          exact this ▸ hz,
          fun hx => ⟨eA.symm x, ⟨x, hx, rfl⟩, eA.apply_symm_apply x⟩⟩
      right_inv := fun L => by
        ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨x, ⟨z, hz, hxz⟩, hyx⟩ => by
          have : z = y := by
            rw [← hyx, ← hxz]
            change z = eA.symm (eA z)
            rw [eA.symm_apply_apply]
          exact this ▸ hz,
          fun hy => ⟨eA y, ⟨y, hy, rfl⟩, eA.symm_apply_apply y⟩⟩ }
  have hSA_eq : S A = S (Multiplicative (ZMod (p ^ (n - 2)) × ZMod p)) := by
    unfold S
    refine Fintype.sum_equiv eSub _ _ (fun K => ?_)
    have eK : (K : Type _) ≃* ((eSub K) : Type _) :=
      MulEquiv.ofBijective (eA.symm.toMonoidHom.subgroupMap K)
        ⟨fun a b h => Subtype.ext (eA.symm.injective (congrArg Subtype.val h)),
         fun ⟨x, hx⟩ => by
           obtain ⟨y, hy, rfl⟩ := hx
           exact ⟨⟨y, hy⟩, rfl⟩⟩
    exact natCard_mulAut_congr eK
  have hcardA : Fintype.card A = p ^ (n - 1) := by
    rw [Fintype.card_congr eA.symm.toEquiv, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_prod, ZMod.card, ZMod.card, ← pow_succ,
      show n - 2 + 1 = n - 1 by have := hn.out; omega]
  have hSA_val : S A + p * (p - 1) = p ^ (n - 1) * (p ^ 2 - p + 1) := by
    rw [hSA_eq, S_multiplicative]
    have h1 := S_add_zmod_pow_prod_zmod p (n - 2) (by have := hn.out; omega)
    rwa [show n - 2 + 1 = n - 1 by have := hn.out; omega] at h1
  have hnoncyc_A :
      Fintype.card A + ∑ K ∈ Finset.univ.filter (fun K : Subgroup A => ¬ IsCyclic K),
          Nat.card (MulAut K) = S A := (S_eq_card_add_noncyclic A).symm
  have hnoncyc_val :
      ((∑ K ∈ Finset.univ.filter (fun K : Subgroup A => ¬ IsCyclic K), Nat.card (MulAut K) : ℕ) : ℚ) =
        (p : ℚ) ^ (n - 1) * ((p : ℚ) ^ 2 - (p : ℚ)) - (p : ℚ) * ((p : ℚ) - 1) := by
    have h1 : (Fintype.card A : ℚ) +
        ((∑ K ∈ Finset.univ.filter (fun K : Subgroup A => ¬ IsCyclic K), Nat.card (MulAut K) : ℕ) : ℚ) =
        (S A : ℚ) := by exact_mod_cast hnoncyc_A
    have h2 : (S A : ℚ) + (p : ℚ) * ((p : ℚ) - 1) =
        (p : ℚ) ^ (n - 1) * ((p : ℚ) ^ 2 - (p : ℚ) + 1) := by
      have hp2_ge : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
      have hc := congrArg (Nat.cast (R := ℚ)) hSA_val
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le,
        Nat.cast_sub hp2_ge, Nat.cast_one] at hc
      exact hc
    rw [hcardA, Nat.cast_pow] at h1
    linarith
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hpm1_ne : (p : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hp_ne
  have hpn_split : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
    rw [← pow_succ, show n - 1 + 1 = n by have := hn.out; omega]
  have h2p_ge : 1 ≤ 2 * p := by omega
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_sub h2p_ge, Nat.cast_one, Nat.cast_ofNat]
  rw [hnoncyc_val, hpn_split]
  field_simp [hp_ne, hpm1_ne]
  ring

/-- For every prime `p`, `2p - 1` is an accumulation point of `ImF` (witnessed by `M_{p^n}`). -/
theorem accPt_two_mul_prime_sub_one (p : ℕ) [hp : Fact p.Prime] :
    AccPt ((2 * p - 1 : ℕ) : ℝ) (Filter.principal ImF) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hpm1_pos) (inv_lt_one_of_one_lt₀ hp_gt1)
  let n := max (k + 1) 4
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have hn2 : p = 2 → 4 ≤ n := fun _ => le_max_right _ _
  let x : ℝ := (f (ModularPGroup p n) : ℝ)
  have hx_mem : x ∈ ImF := ⟨ModularPGroup p n, inferInstance, inferInstance, rfl⟩
  have hx_eq : x = ((2 * p - 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    simp only [x, f_modularPGroup p n hn2]
    push_cast
    rfl
  have hdiff_pos : 0 < ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) :=
    div_pos hpm1_pos (pow_pos (by exact_mod_cast hp_pos) _)
  have hx_ne : x ≠ ((2 * p - 1 : ℕ) : ℝ) := by rw [hx_eq]; linarith
  have hdist : dist x ((2 * p - 1 : ℕ) : ℝ) < ε := by
    rw [Real.dist_eq, hx_eq]
    have : ((2 * p - 1 : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) - ((2 * p - 1 : ℕ) : ℝ) =
        -(((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) := by ring
    rw [this, abs_neg, abs_of_pos hdiff_pos]
    have hpow_le : (p : ℝ) ^ k ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ hp_gt1.le (by omega)
    have hinv : ((p : ℝ) ^ (n - 1))⁻¹ ≤ ((p : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (pow_pos (by exact_mod_cast hp_pos) k) hpow_le
    rw [div_eq_mul_inv]
    calc ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1))⁻¹
        ≤ ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ k)⁻¹ := mul_le_mul_of_nonneg_left hinv hpm1_pos.le
      _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow]
      _ < ((p - 1 : ℕ) : ℝ) * (ε / ((p - 1 : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hk hpm1_pos
      _ = ε := mul_div_cancel₀ ε hpm1_pos.ne'
  exact ⟨x, hball hdist, hx_ne, hx_mem⟩

end ModularPGroup
end GaussGroupF
