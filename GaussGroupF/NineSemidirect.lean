import GaussGroupF.Core

/-!
# The groups `ℤ₉ ⋊ ℤ_{2^k}` and `ℤ₃ ⋊ ℤ_{2^k}` (inline erratum of arXiv:2611.34371)

For `m, k : ℕ` we realise the semidirect product
  `ℤ_m ⋊ ℤ_{2^k} = ⟨x, y | x^m = y^{2^k} = 1, y x y⁻¹ = x⁻¹⟩`
on normal forms `x^a y^b`, `(a, b) ∈ ZMod m × ZMod (2^k)`, with
  `(a₁, b₁) (a₂, b₂) = (a₁ + (-1)^{b₁} a₂, b₁ + b₂)`.
The sign `(-1)^{b}` is written as `1 - 2 ε(b)` where `ε(b) ∈ {0, 1}` is the parity of `b.val`
(well defined because `2 ∣ 2^k`, and trivially so for `k = 0`).

Main results (for every `k ≥ 1`):
* `natCard_mulAut_invSemidirect`: `|Aut(ℤ_m ⋊ ℤ_{2^k})| = φ(m) · m · 2^{k-1}` for odd `m ≥ 3`.
* `natCard_mulAut_nineSemidirect`: `|Aut(ℤ₉ ⋊ ℤ_{2^k})| = 27 · 2^k`
  (arXiv:2611.34371 states `9 · 2^k`).
* `natCard_mulAut_threeSemidirect`: `|Aut(ℤ₃ ⋊ ℤ_{2^k})| = 3 · 2^k`.
* `f_nineSemidirect`: `f(ℤ₉ ⋊ ℤ_{2^k}) = 5` (arXiv:2611.34371 states `3`).
* `f_threeSemidirect`: `f(ℤ₃ ⋊ ℤ_{2^k}) = 2`.
-/

open scoped BigOperators
open Classical

namespace GaussGroupF

local instance finiteSubgroupNS (G : Type*) [Group G] [Fintype G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable local instance fintypeSubgroupNS (G : Type*) [Group G] [Fintype G] :
    Fintype (Subgroup G) := Fintype.ofFinite _

/-- Elements `x^a y^b` of `ℤ_m ⋊ ℤ_{2^k}`, where `y` acts on `x` by inversion. -/
@[ext]
structure InvSemidirect (m k : ℕ) where
  a : ZMod m
  b : ZMod (2 ^ k)
  deriving DecidableEq

namespace InvSemidirect

variable {m k : ℕ}

/-! ### The parity indicator `ε` -/

/-- Parity indicator `ε(b) = (b.val mod 2) ∈ {0, 1} ⊆ ZMod m` of `b ∈ ZMod (2^k)`. -/
def par (m : ℕ) {k : ℕ} (b : ZMod (2 ^ k)) : ZMod m := ((b.val % 2 : ℕ) : ZMod m)

lemma val_add_mod_two (b₁ b₂ : ZMod (2 ^ k)) : (b₁ + b₂).val % 2 = (b₁.val + b₂.val) % 2 := by
  rw [ZMod.val_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := ZMod.val_lt b₁
    have h2 := ZMod.val_lt b₂
    simp only [pow_zero] at h1 h2
    omega
  · exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hk.ne')

lemma val_mul_mod_two (b₁ b₂ : ZMod (2 ^ k)) : (b₁ * b₂).val % 2 = (b₁.val * b₂.val) % 2 := by
  rw [ZMod.val_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := ZMod.val_lt b₁
    simp only [pow_zero] at h1
    have h0 : b₁.val = 0 := by omega
    simp [h0]
  · exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hk.ne')

lemma val_neg_mod_two (b : ZMod (2 ^ k)) : (-b).val % 2 = b.val % 2 := by
  have h := val_add_mod_two (-b) b
  rw [neg_add_cancel, ZMod.val_zero] at h
  omega

lemma val_one_of_one_le (hk : 1 ≤ k) : (1 : ZMod (2 ^ k)).val = 1 := by
  rw [ZMod.val_one_eq_one_mod]
  apply Nat.mod_eq_of_lt
  calc 1 < 2 := by norm_num
    _ = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

lemma par_eq_zero_or_one (m : ℕ) (b : ZMod (2 ^ k)) :
    (b.val % 2 = 0 ∧ par m b = 0) ∨ (b.val % 2 = 1 ∧ par m b = 1) := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp [h]

lemma par_mul_self (b : ZMod (2 ^ k)) : par m b * par m b = par m b := by
  rcases par_eq_zero_or_one m b with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> ring

lemma par_add (b₁ b₂ : ZMod (2 ^ k)) :
    par m (b₁ + b₂) = par m b₁ + par m b₂ - 2 * par m b₁ * par m b₂ := by
  unfold par
  rw [val_add_mod_two, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one b₁.val with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one b₂.val with h2 | h2 <;>
  · rw [h1, h2]; push_cast; ring_nf

lemma par_mul (b₁ b₂ : ZMod (2 ^ k)) : par m (b₁ * b₂) = par m b₁ * par m b₂ := by
  unfold par
  rw [val_mul_mod_two, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one b₁.val with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one b₂.val with h2 | h2 <;>
  · rw [h1, h2]; push_cast; ring_nf

lemma par_neg (b : ZMod (2 ^ k)) : par m (-b) = par m b := by
  unfold par; rw [val_neg_mod_two]

@[simp] lemma par_zero : par m (0 : ZMod (2 ^ k)) = 0 := by simp [par]

lemma par_one (hk : 1 ≤ k) : par m (1 : ZMod (2 ^ k)) = 1 := by
  simp [par, val_one_of_one_le hk]

lemma par_natCast (hk : 1 ≤ k) (n : ℕ) : par m (n : ZMod (2 ^ k)) = ((n % 2 : ℕ) : ZMod m) := by
  unfold par
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

lemma isUnit_of_val_mod_two {b : ZMod (2 ^ k)} (hb : b.val % 2 = 1) : IsUnit b := by
  rw [← ZMod.natCast_zmod_val b, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  exact (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hb)

lemma val_mod_two_of_isUnit (hk : 1 ≤ k) {b : ZMod (2 ^ k)} (hb : IsUnit b) : b.val % 2 = 1 := by
  obtain ⟨u, rfl⟩ := hb
  have h := val_mul_mod_two (u : ZMod (2 ^ k)) (↑u⁻¹ : ZMod (2 ^ k))
  rw [Units.mul_inv, val_one_of_one_le hk] at h
  rcases Nat.mod_two_eq_zero_or_one (u : ZMod (2 ^ k)).val with h1 | h1
  · rw [Nat.mul_mod, h1] at h; simp at h
  · exact h1

/-! ### The group structure -/

instance : Group (InvSemidirect m k) where
  mul g₁ g₂ := ⟨g₁.a + (1 - 2 * par m g₁.b) * g₂.a, g₁.b + g₂.b⟩
  one := ⟨0, 0⟩
  inv g := ⟨-((1 - 2 * par m g.b) * g.a), -g.b⟩
  mul_assoc g₁ g₂ g₃ := by
    ext
    · change (g₁.a + (1 - 2 * par m g₁.b) * g₂.a) + (1 - 2 * par m (g₁.b + g₂.b)) * g₃.a =
        g₁.a + (1 - 2 * par m g₁.b) * (g₂.a + (1 - 2 * par m g₂.b) * g₃.a)
      rw [par_add]; ring
    · change (g₁.b + g₂.b) + g₃.b = g₁.b + (g₂.b + g₃.b); ring
  one_mul g := by
    ext
    · change 0 + (1 - 2 * par m (0 : ZMod (2 ^ k))) * g.a = g.a; rw [par_zero]; ring
    · change 0 + g.b = g.b; ring
  mul_one g := by
    ext
    · change g.a + (1 - 2 * par m g.b) * 0 = g.a; ring
    · change g.b + 0 = g.b; ring
  inv_mul_cancel g := by
    ext
    · change -((1 - 2 * par m g.b) * g.a) + (1 - 2 * par m (-g.b)) * g.a = 0
      rw [par_neg]; ring
    · change -g.b + g.b = 0; ring

@[simp] lemma mul_a (g₁ g₂ : InvSemidirect m k) :
    (g₁ * g₂).a = g₁.a + (1 - 2 * par m g₁.b) * g₂.a := rfl

@[simp] lemma mul_b (g₁ g₂ : InvSemidirect m k) : (g₁ * g₂).b = g₁.b + g₂.b := rfl

@[simp] lemma one_a : (1 : InvSemidirect m k).a = 0 := rfl
@[simp] lemma one_b : (1 : InvSemidirect m k).b = 0 := rfl

@[simp] lemma inv_a (g : InvSemidirect m k) : g⁻¹.a = -((1 - 2 * par m g.b) * g.a) := rfl
@[simp] lemma inv_b (g : InvSemidirect m k) : g⁻¹.b = -g.b := rfl

/-- Underlying set equivalence with `ZMod m × ZMod (2^k)`. -/
def equivProd (m k : ℕ) : InvSemidirect m k ≃ ZMod m × ZMod (2 ^ k) where
  toFun g := (g.a, g.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero m] : Fintype (InvSemidirect m k) := Fintype.ofEquiv _ (equivProd m k).symm

lemma card [NeZero m] : Fintype.card (InvSemidirect m k) = m * 2 ^ k := by
  rw [Fintype.card_congr (equivProd m k), Fintype.card_prod, ZMod.card, ZMod.card]

/-! ### Powers -/

lemma pow_b (g : InvSemidirect m k) (n : ℕ) : (g ^ n).b = n * g.b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_b, ih]; push_cast; ring

lemma pow_of_par_zero (g : InvSemidirect m k) (hg : par m g.b = 0) (n : ℕ) :
    g ^ n = ⟨n * g.a, n * g.b⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp only [mul_a, par_mul, hg, mul_zero, sub_zero, one_mul]; push_cast; ring
    · simp only [mul_b]; push_cast; ring

lemma pow_of_par_one (hk : 1 ≤ k) (g : InvSemidirect m k) (hg : par m g.b = 1) (n : ℕ) :
    g ^ n = ⟨((n % 2 : ℕ) : ZMod m) * g.a, n * g.b⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp only [mul_a, par_mul, hg, mul_one, par_natCast hk]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n + 1) % 2 = 1 := by omega
        rw [h, h']; push_cast; ring
      · have h' : (n + 1) % 2 = 0 := by omega
        rw [h, h']; push_cast; ring
    · simp only [mul_b]; push_cast; ring

lemma mk_zero_pow (t : ZMod m) (n : ℕ) :
    (⟨t, 0⟩ : InvSemidirect m k) ^ n = ⟨n * t, 0⟩ := by
  rw [pow_of_par_zero _ par_zero]; simp

/-- Normal form `g = x^{g.a - a ε(g.b)} · (x^a y)^{g.b}` relative to an element `x^a y`. -/
lemma decomp (hk : 1 ≤ k) (a : ZMod m) (g : InvSemidirect m k) :
    g = (⟨g.a - a * par m g.b, 0⟩ : InvSemidirect m k) * (⟨a, 1⟩ : InvSemidirect m k) ^ g.b.val := by
  rw [pow_of_par_one hk _ (par_one hk)]
  ext
  · simp only [mul_a, par_zero, mul_zero, sub_zero, one_mul]
    change g.a = g.a - a * par m g.b + par m g.b * a
    ring
  · simp [ZMod.natCast_zmod_val]


/-! ### Generic subgroup lemmas -/

/-- If `H` contains some `x^a y^b` with `b` odd, then `H` contains `x^a y`. -/
lemma mk_one_mem (hk : 1 ≤ k) (H : Subgroup (InvSemidirect m k)) {g : InvSemidirect m k}
    (hg : g ∈ H) (hodd : g.b.val % 2 = 1) : (⟨g.a, 1⟩ : InvSemidirect m k) ∈ H := by
  have hu : IsUnit g.b := isUnit_of_val_mod_two hodd
  have hpar : par m g.b = 1 := by simp [par, hodd]
  have hn : (↑hu.unit⁻¹ : ZMod (2 ^ k)).val % 2 = 1 := val_mod_two_of_isUnit hk (Units.isUnit _)
  have hpow := pow_of_par_one hk g hpar (↑hu.unit⁻¹ : ZMod (2 ^ k)).val
  rw [hn, ZMod.natCast_zmod_val] at hpow
  have h1 : (↑hu.unit⁻¹ : ZMod (2 ^ k)) * g.b = 1 := hu.val_inv_mul
  rw [h1, Nat.cast_one, one_mul] at hpow
  rw [← hpow]
  exact H.pow_mem hg _

/-- Membership criterion relative to an element `x^a y ∈ H`. -/
lemma mem_iff_of_mk_one_mem (hk : 1 ≤ k) (H : Subgroup (InvSemidirect m k)) {a : ZMod m}
    (ha : (⟨a, 1⟩ : InvSemidirect m k) ∈ H) (g : InvSemidirect m k) :
    g ∈ H ↔ (⟨g.a - a * par m g.b, 0⟩ : InvSemidirect m k) ∈ H := by
  conv_lhs => rw [decomp hk a g]
  exact H.mul_mem_cancel_right (H.pow_mem ha _)

lemma eq_top_of_mem [NeZero m] (hk : 1 ≤ k) (H : Subgroup (InvSemidirect m k)) {a : ZMod m}
    (ha : (⟨a, 1⟩ : InvSemidirect m k) ∈ H) (hx : (⟨1, 0⟩ : InvSemidirect m k) ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_iff_of_mk_one_mem hk H ha]
  have := H.pow_mem hx (g.a - a * par m g.b).val
  rwa [mk_zero_pow, mul_one, ZMod.natCast_zmod_val] at this

lemma isCyclic_of_mk_one_mem (hk : 1 ≤ k) (H : Subgroup (InvSemidirect m k)) {a : ZMod m}
    (ha : (⟨a, 1⟩ : InvSemidirect m k) ∈ H)
    (htriv : ∀ t : ZMod m, (⟨t, 0⟩ : InvSemidirect m k) ∈ H → t = 0) : IsCyclic H := by
  have hle : H ≤ Subgroup.zpowers (⟨a, 1⟩ : InvSemidirect m k) := by
    intro g hg
    have h0 := htriv _ ((mem_iff_of_mk_one_mem hk H ha g).mp hg)
    rw [decomp hk a g, h0]
    have h1 : (⟨0, 0⟩ : InvSemidirect m k) = 1 := rfl
    rw [h1, one_mul]
    exact Subgroup.npow_mem_zpowers _ _
  haveI : IsCyclic (Subgroup.zpowers (⟨a, 1⟩ : InvSemidirect m k)) :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨_, rfl⟩
  exact Subgroup.isCyclic_of_le hle

/-- Subgroups all of whose elements have even `y`-exponent lie in the cyclic subgroup
    `⟨x y²⟩ ≅ ℤ_m × ℤ_{2^{k-1}}` (for odd `m`), hence are cyclic. -/
lemma isCyclic_of_forall_even [NeZero m] (hm : Nat.Coprime m 2) (hk : 1 ≤ k)
    (H : Subgroup (InvSemidirect m k)) (hH : ∀ g ∈ H, g.b.val % 2 = 0) : IsCyclic H := by
  have hco : Nat.Coprime m (2 ^ k) := Nat.Coprime.pow_right k hm
  have h2 : par m (2 : ZMod (2 ^ k)) = 0 := by
    have := par_natCast (m := m) hk 2
    simpa using this
  have hle : H ≤ Subgroup.zpowers (⟨1, 2⟩ : InvSemidirect m k) := by
    intro g hg
    have hev := hH g hg
    obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder hco g.a.val (g.b.val / 2)
    have hpow := pow_of_par_zero (⟨1, 2⟩ : InvSemidirect m k) h2 n
    have hga : (n : ZMod m) = g.a := by
      rw [← ZMod.natCast_zmod_val g.a]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn1
    have hgb : (n : ZMod (2 ^ k)) * 2 = g.b := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hn2]
      have : g.b.val / 2 * 2 = g.b.val := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hev)
      conv_rhs => rw [← ZMod.natCast_zmod_val g.b, ← this]
      push_cast; ring
    have hg_eq : g = (⟨1, 2⟩ : InvSemidirect m k) ^ n := by
      rw [hpow]; ext
      · simp [hga]
      · exact hgb.symm
    rw [hg_eq]; exact Subgroup.npow_mem_zpowers _ _
  haveI : IsCyclic (Subgroup.zpowers (⟨1, 2⟩ : InvSemidirect m k)) :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨_, rfl⟩
  exact Subgroup.isCyclic_of_le hle

lemma not_isCyclic_of_mem_not_comm {G : Type*} [Group G] (H : Subgroup G) {g₁ g₂ : G}
    (h₁ : g₁ ∈ H) (h₂ : g₂ ∈ H) (hne : g₁ * g₂ ≠ g₂ * g₁) : ¬ IsCyclic H := by
  intro ⟨g, hg⟩
  obtain ⟨i, hi⟩ := hg ⟨g₁, h₁⟩
  obtain ⟨j, hj⟩ := hg ⟨g₂, h₂⟩
  apply hne
  have : (⟨g₁, h₁⟩ : H) * ⟨g₂, h₂⟩ = ⟨g₂, h₂⟩ * ⟨g₁, h₁⟩ := by
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  exact congrArg Subtype.val this

lemma top_not_isCyclic (hk : 1 ≤ k) (h2 : (1 : ZMod m) + 1 ≠ 0) :
    ¬ IsCyclic (⊤ : Subgroup (InvSemidirect m k)) := by
  apply not_isCyclic_of_mem_not_comm ⊤ (Subgroup.mem_top (⟨1, 0⟩ : InvSemidirect m k))
    (Subgroup.mem_top (⟨0, 1⟩ : InvSemidirect m k))
  intro h
  have h' := congrArg InvSemidirect.a h
  simp only [mul_a, par_zero, par_one hk] at h'
  exact h2 (by linear_combination h')

/-! ### Automorphisms -/

/-- The endomorphism `x ↦ x^u`, `y ↦ x^v y^w` (`u`, `w` units), in normal form. -/
def autHom (hk : 1 ≤ k) (u : (ZMod m)ˣ) (v : ZMod m) (w : (ZMod (2 ^ k))ˣ) :
    InvSemidirect m k →* InvSemidirect m k where
  toFun g := ⟨(u : ZMod m) * g.a + v * par m g.b, (w : ZMod (2 ^ k)) * g.b⟩
  map_one' := by ext <;> simp
  map_mul' g₁ g₂ := by
    have hw : par m (w : ZMod (2 ^ k)) = 1 := by
      simp [par, val_mod_two_of_isUnit hk w.isUnit]
    ext
    · simp only [mul_a, mul_b, par_mul, hw, one_mul, par_add]
      ring
    · simp only [mul_b]; ring

lemma autHom_apply (hk : 1 ≤ k) (u : (ZMod m)ˣ) (v : ZMod m) (w : (ZMod (2 ^ k))ˣ)
    (g : InvSemidirect m k) :
    autHom hk u v w g = ⟨(u : ZMod m) * g.a + v * par m g.b, (w : ZMod (2 ^ k)) * g.b⟩ := rfl

lemma autHom_injective (hk : 1 ≤ k) (u : (ZMod m)ˣ) (v : ZMod m) (w : (ZMod (2 ^ k))ˣ) :
    Function.Injective (autHom hk u v w) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rw [autHom_apply] at hg
  have hb := congrArg InvSemidirect.b hg
  have ha := congrArg InvSemidirect.a hg
  simp only [one_a, one_b] at ha hb
  have hb0 : g.b = 0 := (Units.mul_right_eq_zero w).mp hb
  rw [hb0, par_zero, mul_zero, add_zero] at ha
  have ha0 : g.a = 0 := (Units.mul_right_eq_zero u).mp ha
  ext
  · exact ha0
  · exact hb0

/-- The automorphism `x ↦ x^u`, `y ↦ x^v y^w`. -/
noncomputable def autOf [NeZero m] (hk : 1 ≤ k) (u : (ZMod m)ˣ) (v : ZMod m)
    (w : (ZMod (2 ^ k))ˣ) : MulAut (InvSemidirect m k) :=
  MulEquiv.ofBijective (autHom hk u v w)
    (Finite.injective_iff_bijective.mp (autHom_injective hk u v w))

lemma autOf_apply [NeZero m] (hk : 1 ≤ k) (u : (ZMod m)ˣ) (v : ZMod m) (w : (ZMod (2 ^ k))ˣ)
    (g : InvSemidirect m k) :
    autOf hk u v w g = ⟨(u : ZMod m) * g.a + v * par m g.b, (w : ZMod (2 ^ k)) * g.b⟩ := rfl

/-- **Automorphism count.** For odd `m ≥ 3` and `k ≥ 1`,
    `|Aut(ℤ_m ⋊ ℤ_{2^k})| = φ(m) · m · 2^{k-1}`. -/
theorem natCard_mulAut_invSemidirect [NeZero m] (hm : Odd m) (hm3 : 3 ≤ m) (hk : 1 ≤ k) :
    Nat.card (MulAut (InvSemidirect m k)) = Nat.totient m * m * 2 ^ (k - 1) := by
  haveI : Fact (1 < m) := ⟨by omega⟩
  let x : InvSemidirect m k := ⟨1, 0⟩
  let y : InvSemidirect m k := ⟨0, 1⟩
  have hx_pow : ∀ n : ℕ, x ^ n = ⟨(n : ZMod m), 0⟩ := fun n => by
    simp only [x]; rw [mk_zero_pow, mul_one]
  have hy_pow : ∀ n : ℕ, y ^ n = ⟨0, (n : ZMod (2 ^ k))⟩ := fun n => by
    simp only [y]; rw [pow_of_par_one hk _ (par_one hk)]; ext <;> simp
  have hdecomp : ∀ g : InvSemidirect m k, g = x ^ g.a.val * y ^ g.b.val := fun g => by
    rw [hx_pow, hy_pow]; ext <;> simp [ZMod.natCast_zmod_val]
  have h2unit : IsUnit (2 : ZMod m) := by
    have := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
    simpa using this
  have hmunit : IsUnit (m : ZMod (2 ^ k)) :=
    (ZMod.isUnit_iff_coprime m (2 ^ k)).mpr (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hm))
  have hφx_b : ∀ φ : MulAut (InvSemidirect m k), (φ x).b = 0 := by
    intro φ
    have h1 : (φ x) ^ m = 1 := by
      rw [← map_pow, hx_pow, ZMod.natCast_self]; exact map_one φ
    have h2 := congrArg InvSemidirect.b h1
    rw [pow_b, one_b] at h2
    exact hmunit.mul_right_eq_zero.mp h2
  have hφx_unit : ∀ φ : MulAut (InvSemidirect m k), IsUnit (φ x).a := by
    intro φ
    have hinj : ∀ z : ZMod m, z * (φ x).a = 0 → z = 0 := by
      intro z hz
      have h1 : φ (x ^ z.val) = 1 := by
        rw [map_pow, pow_of_par_zero _ (by rw [hφx_b φ]; exact par_zero)]
        ext
        · simp [ZMod.natCast_zmod_val, hz]
        · simp [hφx_b φ]
      rw [MulEquiv.map_eq_one_iff, hx_pow] at h1
      have := congrArg InvSemidirect.a h1
      simpa [ZMod.natCast_zmod_val] using this
    have hsurj : Function.Surjective (fun z : ZMod m => z * (φ x).a) := by
      apply Finite.injective_iff_surjective.mp
      intro z₁ z₂ h
      have h' : (z₁ - z₂) * (φ x).a = 0 := by
        simp only at h; rw [sub_mul, h, sub_self]
      exact sub_eq_zero.mp (hinj _ h')
    obtain ⟨z, hz⟩ := hsurj 1
    exact isUnit_of_mul_eq_one _ z (by rw [mul_comm]; exact hz)
  have hrel : y * x = x⁻¹ * y := by
    ext
    · simp only [x, y, mul_a, inv_a, inv_b, par_one hk, par_zero, neg_zero]; ring
    · simp only [x, y, mul_b, inv_b]; ring
  have hφy : ∀ φ : MulAut (InvSemidirect m k), (φ y).b.val % 2 = 1 := by
    intro φ
    have h := congrArg InvSemidirect.a (congrArg φ hrel)
    rw [map_mul, map_mul, map_inv] at h
    simp only [mul_a, inv_a, inv_b, hφx_b φ, neg_zero, par_zero, mul_zero, sub_zero,
      one_mul] at h
    have h' : (2 * (1 - par m (φ y).b)) * (φ x).a = 0 := by linear_combination h
    have h'' : 2 * (1 - par m (φ y).b) = 0 := (hφx_unit φ).mul_left_eq_zero.mp h'
    have h3 : 1 - par m (φ y).b = 0 := h2unit.mul_right_eq_zero.mp h''
    rcases par_eq_zero_or_one m (φ y).b with ⟨_, hp⟩ | ⟨hv, _⟩
    · rw [hp, sub_zero] at h3; exact absurd h3 one_ne_zero
    · exact hv
  have hφy_unit : ∀ φ : MulAut (InvSemidirect m k), IsUnit (φ y).b :=
    fun φ => isUnit_of_val_mod_two (hφy φ)
  have hmk_x : ∀ (u : (ZMod m)ˣ) (v : ZMod m) (w : (ZMod (2 ^ k))ˣ),
      autOf hk u v w x = ⟨(u : ZMod m), 0⟩ := by
    intro u v w; rw [autOf_apply]; ext <;> simp [x]
  have hmk_y : ∀ (u : (ZMod m)ˣ) (v : ZMod m) (w : (ZMod (2 ^ k))ˣ),
      autOf hk u v w y = ⟨v, (w : ZMod (2 ^ k))⟩ := by
    intro u v w; rw [autOf_apply]; ext <;> simp [y, par_one hk]
  let T := (ZMod m)ˣ × ZMod m × (ZMod (2 ^ k))ˣ
  let e : MulAut (InvSemidirect m k) ≃ T :=
    { toFun := fun φ => ((hφx_unit φ).unit, (φ y).a, (hφy_unit φ).unit)
      invFun := fun t => autOf hk t.1 t.2.1 t.2.2
      left_inv := fun φ => by
        have hmx : autOf hk (hφx_unit φ).unit (φ y).a (hφy_unit φ).unit x = φ x := by
          rw [hmk_x]; ext
          · exact (hφx_unit φ).unit_spec
          · exact (hφx_b φ).symm
        have hmy : autOf hk (hφx_unit φ).unit (φ y).a (hφy_unit φ).unit y = φ y := by
          rw [hmk_y]; ext
          · rfl
          · exact (hφy_unit φ).unit_spec
        apply MulEquiv.ext
        intro g
        change autOf hk (hφx_unit φ).unit (φ y).a (hφy_unit φ).unit g = φ g
        conv_lhs => rw [hdecomp g]
        conv_rhs => rw [hdecomp g]
        rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hmx, hmy]
      right_inv := fun t => by
        obtain ⟨u, v, w⟩ := t
        have hx' := hmk_x u v w
        have hy' := hmk_y u v w
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply Units.ext
          change ((hφx_unit (autOf hk u v w)).unit : ZMod m) = u
          rw [(hφx_unit _).unit_spec, hx']
        · change (autOf hk u v w y).a = v
          rw [hy']
        · apply Units.ext
          change ((hφy_unit (autOf hk u v w)).unit : ZMod (2 ^ k)) = w
          rw [(hφy_unit _).unit_spec, hy'] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
  ring


/-! ### The subgroups `K_i ≅ ℤ₃ ⋊ ℤ_{2^k}` of `ℤ₉ ⋊ ℤ_{2^k}` -/

/-- `K_i = ⟨x³, x^i y⟩ = {x^a y^b : a ≡ i ε(b) (mod 3)}`, a subgroup of `ℤ₉ ⋊ ℤ_{2^k}`. -/
def K (k : ℕ) (i : ZMod 9) : Subgroup (InvSemidirect 9 k) where
  carrier := {g | 3 * (g.a - i * par 9 g.b) = 0}
  one_mem' := by simp
  mul_mem' := fun {g₁ g₂} h₁ h₂ => by
    simp only [Set.mem_setOf_eq] at h₁ h₂ ⊢
    rw [mul_a, mul_b, par_add]
    linear_combination h₁ + (1 - 2 * par 9 g₁.b) * h₂
  inv_mem' := fun {g} h => by
    simp only [Set.mem_setOf_eq] at h ⊢
    rw [inv_a, inv_b, par_neg]
    linear_combination (-(1 - 2 * par 9 g.b)) * h + (6 * i) * par_mul_self (m := 9) g.b

lemma mem_K {i : ZMod 9} {g : InvSemidirect 9 k} :
    g ∈ K k i ↔ 3 * (g.a - i * par 9 g.b) = 0 := Iff.rfl

lemma K_eq {i j : ZMod 9} (h : 3 * (i - j) = 0) : K k i = K k j := by
  ext g
  rw [mem_K, mem_K]
  constructor
  · intro h1; linear_combination h1 + par 9 g.b * h
  · intro h1; linear_combination h1 - par 9 g.b * h

lemma mk_one_mem_K (hk : 1 ≤ k) (i : ZMod 9) : (⟨i, 1⟩ : InvSemidirect 9 k) ∈ K k i := by
  rw [mem_K]; simp only [par_one hk]; ring

lemma K_ne (hk : 1 ≤ k) {i j : ZMod 9} (h : 3 * (i - j) ≠ 0) : K k i ≠ K k j := by
  intro heq
  have hmem := mk_one_mem_K hk i
  rw [heq, mem_K] at hmem
  simp only [par_one hk, mul_one] at hmem
  exact h hmem

lemma top_ne_K (i : ZMod 9) : (⊤ : Subgroup (InvSemidirect 9 k)) ≠ K k i := by
  intro heq
  have hmem : (⟨1, 0⟩ : InvSemidirect 9 k) ∈ K k i := heq ▸ Subgroup.mem_top _
  rw [mem_K] at hmem
  simp only [par_zero, mul_zero, sub_zero] at hmem
  exact absurd hmem (by decide)

lemma K_not_isCyclic (hk : 1 ≤ k) (i : ZMod 9) : ¬ IsCyclic (K k i) := by
  have h3 : (⟨3, 0⟩ : InvSemidirect 9 k) ∈ K k i := by
    rw [mem_K]; simp only [par_zero, mul_zero, sub_zero]; decide
  apply not_isCyclic_of_mem_not_comm (K k i) h3 (mk_one_mem_K hk i)
  intro h
  have h' := congrArg InvSemidirect.a h
  simp only [mul_a, par_zero, par_one hk] at h'
  have h6 : (6 : ZMod 9) = 0 := by linear_combination h'
  exact absurd h6 (by decide)

/-- **Subgroup classification for `ℤ₉ ⋊ ℤ_{2^k}`:** every subgroup is cyclic, the whole
    group, or one of `K₀, K₁, K₂`. -/
lemma classify_nine (hk : 1 ≤ k) (H : Subgroup (InvSemidirect 9 k)) :
    IsCyclic H ∨ H = ⊤ ∨ H = K k 0 ∨ H = K k 1 ∨ H = K k 2 := by
  have D1 : ∀ t : ZMod 9, 3 * t ≠ 0 → ∃ n : ZMod 9, n * t = 1 := by decide
  have D2 : ∀ t : ZMod 9, t ≠ 0 → ∃ n : ZMod 9, n * t = 3 := by decide
  have D3 : ∀ i : ZMod 9, 3 * (i - 0) = 0 ∨ 3 * (i - 1) = 0 ∨ 3 * (i - 2) = 0 := by decide
  have D4 : ∀ t : ZMod 9, 3 * t = 0 → ∃ n : ZMod 9, n * 3 = t := by decide
  by_cases hodd : ∃ g ∈ H, g.b.val % 2 = 1
  · obtain ⟨g, hg, hgo⟩ := hodd
    have ha := mk_one_mem hk H hg hgo
    by_cases hx : (⟨1, 0⟩ : InvSemidirect 9 k) ∈ H
    · exact Or.inr (Or.inl (eq_top_of_mem hk H ha hx))
    by_cases hx3 : (⟨3, 0⟩ : InvSemidirect 9 k) ∈ H
    · have hT : ∀ t : ZMod 9, (⟨t, 0⟩ : InvSemidirect 9 k) ∈ H ↔ 3 * t = 0 := by
        intro t
        constructor
        · intro ht
          by_contra h3
          obtain ⟨n, hn⟩ := D1 t h3
          apply hx
          have := H.pow_mem ht n.val
          rwa [mk_zero_pow, ZMod.natCast_zmod_val, hn] at this
        · intro h3
          obtain ⟨n, hn⟩ := D4 t h3
          have := H.pow_mem hx3 n.val
          rwa [mk_zero_pow, ZMod.natCast_zmod_val, hn] at this
      have hHK : H = K k g.a := by
        ext c
        rw [mem_iff_of_mk_one_mem hk H ha c, hT, mem_K]
      rcases D3 g.a with h | h | h
      · exact Or.inr (Or.inr (Or.inl (hHK.trans (K_eq h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hHK.trans (K_eq h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hHK.trans (K_eq h)))))
    · left
      apply isCyclic_of_mk_one_mem hk H ha
      intro t ht
      by_contra h0
      obtain ⟨n, hn⟩ := D2 t h0
      apply hx3
      have := H.pow_mem ht n.val
      rwa [mk_zero_pow, ZMod.natCast_zmod_val, hn] at this
  · left
    push_neg at hodd
    exact isCyclic_of_forall_even (by norm_num) hk H (fun g hg => by have := hodd g hg; omega)

/-- **Subgroup classification for `ℤ₃ ⋊ ℤ_{2^k}`:** every proper subgroup is cyclic. -/
lemma classify_three (hk : 1 ≤ k) (H : Subgroup (InvSemidirect 3 k)) : IsCyclic H ∨ H = ⊤ := by
  have E1 : ∀ t : ZMod 3, t ≠ 0 → t * t = 1 := by decide
  by_cases hodd : ∃ g ∈ H, g.b.val % 2 = 1
  · obtain ⟨g, hg, hgo⟩ := hodd
    have ha := mk_one_mem hk H hg hgo
    by_cases hx : (⟨1, 0⟩ : InvSemidirect 3 k) ∈ H
    · exact Or.inr (eq_top_of_mem hk H ha hx)
    · left
      apply isCyclic_of_mk_one_mem hk H ha
      intro t ht
      by_contra h0
      apply hx
      have := H.pow_mem ht t.val
      rwa [mk_zero_pow, ZMod.natCast_zmod_val, E1 t h0] at this
  · left
    push_neg at hodd
    exact isCyclic_of_forall_even (by norm_num) hk H (fun g hg => by have := hodd g hg; omega)

/-! ### The isomorphism `ℤ₃ ⋊ ℤ_{2^k} ≃* K_i` -/

/-- The embedding `ℤ₃ ↪ ℤ₉`, `t ↦ 3t`. -/
def emb3 (t : ZMod 3) : ZMod 9 := 3 * (t.val : ZMod 9)

lemma emb3_add : ∀ t₁ t₂ : ZMod 3, emb3 (t₁ + t₂) = emb3 t₁ + emb3 t₂ := by decide
lemma emb3_sub : ∀ t₁ t₂ : ZMod 3, emb3 (t₁ - t₂) = emb3 t₁ - emb3 t₂ := by decide
lemma emb3_eq_zero : ∀ t : ZMod 3, emb3 t = 0 → t = 0 := by decide
lemma emb3_surj : ∀ r : ZMod 9, 3 * r = 0 → ∃ t : ZMod 3, emb3 t = r := by decide
lemma three_mul_emb3 : ∀ t : ZMod 3, 3 * emb3 t = 0 := by decide
lemma emb3_zero : emb3 0 = 0 := by decide

lemma emb3_twist (b : ZMod (2 ^ k)) (t₁ t₂ : ZMod 3) :
    emb3 (t₁ + (1 - 2 * par 3 b) * t₂) = emb3 t₁ + (1 - 2 * par 9 b) * emb3 t₂ := by
  rcases Nat.mod_two_eq_zero_or_one b.val with h | h
  · have h3 : par 3 b = 0 := by simp [par, h]
    have h9 : par 9 b = 0 := by simp [par, h]
    simp only [h3, h9, mul_zero, sub_zero, one_mul]
    exact emb3_add _ _
  · have h3 : par 3 b = 1 := by simp [par, h]
    have h9 : par 9 b = 1 := by simp [par, h]
    rw [h3, h9, show (1 - 2 * 1 : ZMod 3) = -1 by decide, show (1 - 2 * 1 : ZMod 9) = -1 by decide]
    simp only [neg_one_mul, ← sub_eq_add_neg]
    exact emb3_sub _ _

/-- The homomorphism `ℤ₃ ⋊ ℤ_{2^k} → K_i`, `(t, b) ↦ (3t + i ε(b), b)`. -/
def kHom (i : ZMod 9) : InvSemidirect 3 k →* K k i where
  toFun g := ⟨⟨emb3 g.a + i * par 9 g.b, g.b⟩, by
    rw [mem_K]; simp only [add_sub_cancel_right]; exact three_mul_emb3 _⟩
  map_one' := by
    apply Subtype.ext; ext
    · change emb3 0 + i * par 9 (0 : ZMod (2 ^ k)) = 0
      rw [emb3_zero, par_zero, mul_zero, add_zero]
    · rfl
  map_mul' g₁ g₂ := by
    apply Subtype.ext; ext
    · change emb3 (g₁.a + (1 - 2 * par 3 g₁.b) * g₂.a) + i * par 9 (g₁.b + g₂.b) =
        (emb3 g₁.a + i * par 9 g₁.b) + (1 - 2 * par 9 g₁.b) * (emb3 g₂.a + i * par 9 g₂.b)
      rw [emb3_twist, par_add]; ring
    · rfl

lemma kHom_bijective (i : ZMod 9) : Function.Bijective (kHom (k := k) i) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    have ha := congrArg (fun z : K k i => z.1.a) hg
    have hb := congrArg (fun z : K k i => z.1.b) hg
    change emb3 g.a + i * par 9 g.b = 0 at ha
    change g.b = 0 at hb
    rw [hb, par_zero, mul_zero, add_zero] at ha
    ext
    · exact emb3_eq_zero _ ha
    · exact hb
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := emb3_surj _ (mem_K.mp hc)
    refine ⟨⟨t, c.b⟩, ?_⟩
    apply Subtype.ext; ext
    · change emb3 t + i * par 9 c.b = c.a
      rw [ht]; ring
    · rfl

/-- `K_i ≅ ℤ₃ ⋊ ℤ_{2^k}`. -/
noncomputable def kEquiv (i : ZMod 9) : InvSemidirect 3 k ≃* K k i :=
  MulEquiv.ofBijective (kHom i) (kHom_bijective i)

end InvSemidirect

/-- The group `ℤ₉ ⋊ ℤ_{2^k} = ⟨a, b | a⁹ = b^{2^k} = 1, b⁻¹ a b = a⁻¹⟩`. -/
abbrev NineSemidirect (k : ℕ) := InvSemidirect 9 k

/-- The group `ℤ₃ ⋊ ℤ_{2^k} = ⟨a, b | a³ = b^{2^k} = 1, b⁻¹ a b = a⁻¹⟩`. -/
abbrev ThreeSemidirect (k : ℕ) := InvSemidirect 3 k

open InvSemidirect

/-- `|Aut(ℤ₃ ⋊ ℤ_{2^k})| = 3 · 2^k` for every `k ≥ 1`. -/
theorem natCard_mulAut_threeSemidirect (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (MulAut (ThreeSemidirect k)) = 3 * 2 ^ k := by
  show Nat.card (MulAut (InvSemidirect 3 k)) = _
  rw [natCard_mulAut_invSemidirect ⟨1, by norm_num⟩ le_rfl hk,
    Nat.totient_prime Nat.prime_three]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- **Erratum to arXiv:2611.34371:** `|Aut(ℤ₉ ⋊ ℤ_{2^k})| = 27 · 2^k` for every `k ≥ 1`
    (the paper states `9 · 2^k`). -/
theorem natCard_mulAut_nineSemidirect (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (MulAut (NineSemidirect k)) = 27 * 2 ^ k := by
  have htot : Nat.totient 9 = 6 := by
    have h := Nat.totient_prime_pow Nat.prime_three (by norm_num : 0 < 2)
    norm_num at h
    exact h
  show Nat.card (MulAut (InvSemidirect 9 k)) = _
  rw [natCard_mulAut_invSemidirect ⟨4, by norm_num⟩ (by norm_num) hk, htot]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- `|Aut(K_i)| = 3 · 2^k`. -/
lemma natCard_mulAut_K (k : ℕ) (hk : 1 ≤ k) (i : ZMod 9) :
    Nat.card (MulAut (K k i)) = 3 * 2 ^ k := by
  rw [← natCard_mulAut_congr (kEquiv (k := k) i)]
  exact natCard_mulAut_threeSemidirect k hk

/-- **Erratum to arXiv:2611.34371:** `f(ℤ₉ ⋊ ℤ_{2^k}) = 5` for every `k ≥ 1`
    (the paper states `3`). Its noncyclic subgroups are the whole group and
    `K₀, K₁, K₂ ≅ ℤ₃ ⋊ ℤ_{2^k}`, so `S = 9·2^k + 27·2^k + 3·(3·2^k) = 45·2^k`. -/
theorem f_nineSemidirect (k : ℕ) (hk : 1 ≤ k) : f (NineSemidirect k) = 5 := by
  unfold f
  rw [S_eq_card_add_noncyclic, InvSemidirect.card]
  have hset : Finset.univ.filter (fun H : Subgroup (NineSemidirect k) => ¬ IsCyclic H) =
      {⊤, K k 0, K k 1, K k 2} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hnc
      rcases classify_nine hk H with h | h | h | h | h
      · exact absurd h hnc
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (rfl | rfl | rfl | rfl)
      · exact top_not_isCyclic hk (by decide)
      · exact K_not_isCyclic hk 0
      · exact K_not_isCyclic hk 1
      · exact K_not_isCyclic hk 2
  have h1 : (⊤ : Subgroup (NineSemidirect k)) ∉ ({K k 0, K k 1, K k 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨top_ne_K 0, top_ne_K 1, top_ne_K 2⟩
  have h2 : K k 0 ∉ ({K k 1, K k 2} : Finset (Subgroup (NineSemidirect k))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨K_ne hk (by decide), K_ne hk (by decide)⟩
  have h3 : K k 1 ∉ ({K k 2} : Finset (Subgroup (NineSemidirect k))) := by
    simp only [Finset.mem_singleton]
    exact K_ne hk (by decide)
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, natCard_mulAut_congr Subgroup.topEquiv,
    natCard_mulAut_nineSemidirect k hk, natCard_mulAut_K k hk, natCard_mulAut_K k hk,
    natCard_mulAut_K k hk]
  have hpos : (0 : ℚ) < 2 ^ k := by positivity
  rw [div_eq_iff (by positivity)]
  push_cast
  ring

/-- `f(ℤ₃ ⋊ ℤ_{2^k}) = 2` for every `k ≥ 1` (Tărnăuceanu's `f = 2` family):
    the only noncyclic subgroup is the whole group. -/
theorem f_threeSemidirect (k : ℕ) (hk : 1 ≤ k) : f (ThreeSemidirect k) = 2 := by
  unfold f
  rw [S_eq_card_add_noncyclic, InvSemidirect.card]
  have hset : Finset.univ.filter (fun H : Subgroup (ThreeSemidirect k) => ¬ IsCyclic H) =
      {⊤} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hnc
      rcases classify_three hk H with h | h
      · exact absurd h hnc
      · exact h
    · rintro rfl
      exact top_not_isCyclic hk (by decide)
  rw [hset, Finset.sum_singleton, natCard_mulAut_congr Subgroup.topEquiv,
    natCard_mulAut_threeSemidirect k hk]
  rw [div_eq_iff (by positivity)]
  push_cast
  ring

end GaussGroupF
