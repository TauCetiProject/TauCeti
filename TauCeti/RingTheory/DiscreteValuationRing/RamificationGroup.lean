/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.UnitFiltration
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.RingTheory.LocalRing.Inertia
import TauCeti.RingTheory.LocalRing.RamificationGroup.UnitFiltration

/-!
# Graded embeddings of the ramification filtration of a discrete valuation ring

Let a group `G` act by ring automorphisms on a discrete valuation ring `B` with maximal ideal `𝔪`
and residue field `k`. This file develops the tame character, positive-depth residue coordinates,
conjugation equivariance, and unit-filtration embeddings for
`G_i = TauCeti.IsLocalRing.ramificationGroup G B i`.

Fixing a uniformizer `ϖ` of `B`, every automorphism `σ` carries `ϖ` to another uniformizer
`σ • ϖ`, so there is a unique unit `u_σ : Bˣ` with `ϖ * u_σ = σ • ϖ`. When `σ` lies in `G_i`,
`u_σ` lies in the `i`-th step `U_i = TauCeti.IsLocalRing.unitFiltration B i` of the unit
filtration, and its class modulo `U_{i+1}` is independent of `ϖ`, multiplicative in `σ`, and
trivial on `G_{i+1}`. It therefore descends to a canonical homomorphism

`θ_i : G_i / G_{i+1} →* U_i / U_{i+1}`.

At depth zero, composing with `U_0 / U_1 ≃* kˣ` recovers `TauCeti.IsLocalRing.tameCharacter` and
`TauCeti.IsLocalRing.tameCharacterGraded`. At positive depth `i = n + 1`, composing with the
uniformizer coordinate `Additive (U_{n+1} / U_{n+2}) ≃+ k` recovers
`TauCeti.IsLocalRing.ramificationGroupGradedToResidueField`.

When `B` is a local algebra over a local ring `A` fixed by `G` with separable residue extension
`ResidueField B / ResidueField A`,
`TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem` implies that the kernel of
`G_i →* U_i / U_{i+1}` is `G_{i+1}` and every `θ_i` is injective; in particular, `G_0 / G_1` is
cyclic of order prime to `p` and dividing `#k - 1` when finite, and `G_0` acts trivially on
`G_0 / G_1` by conjugation.

## Main definitions

* `TauCeti.IsLocalRing.tameCharacter` and `TauCeti.IsLocalRing.tameCharacterGraded`: the tame
  character `G_0 →* kˣ` and its descent to `G_0 / G_1`.
* `TauCeti.IsLocalRing.ramificationGroupToResidueField` and
  `TauCeti.IsLocalRing.ramificationGroupGradedToResidueField`: the positive-depth residue
  coordinates on `G_{n+1}` and `G_{n+1} / G_{n+2}`.
* `TauCeti.IsDiscreteValuationRing.uniformizerRatio`: the unit `u_σ ∈ U_i` with
  `ϖ * u_σ = σ • ϖ`, for `σ ∈ G_i`.
* `TauCeti.IsDiscreteValuationRing.ramificationGroupToUnitFiltrationGraded` and
  `TauCeti.IsDiscreteValuationRing.ramificationGroupGradedToUnitFiltrationGraded`: the quotient
  homomorphisms `G_i →* U_i / U_{i+1}` and `θ_i : G_i / G_{i+1} →* U_i / U_{i+1}`.

## Main results

* `TauCeti.IsLocalRing.lowerIndex_eq_addVal_smul_sub`: for a separable residue extension,
  `i_G(σ) = v (σ π - π)` at any uniformizer `π`.
* `TauCeti.IsLocalRing.coe_tameCharacter_of_smul_eq_mul`,
  `TauCeti.IsLocalRing.ker_tameCharacter`, and `TauCeti.IsLocalRing.tameCharacterGraded_injective`:
  evaluation and exactness of the tame character.
* `TauCeti.IsLocalRing.toAdd_ramificationGroupToResidueField_of_mul_eq`,
  `TauCeti.IsLocalRing.ker_ramificationGroupToResidueField`, and
  `TauCeti.IsLocalRing.ramificationGroupGradedToResidueField_injective`: change of uniformizer
  and exactness of the positive-depth residue coordinates.
* `TauCeti.IsLocalRing.isCyclic_ramificationGroupGraded_zero`,
  `TauCeti.IsLocalRing.card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one`, and
  `TauCeti.IsLocalRing.not_dvd_index_ramificationGroup_one`: structure of a finite `G_0 / G_1`
  under separable residue extension.
* `TauCeti.IsLocalRing.mem_ramificationGroup_one_of_charZero`,
  `TauCeti.IsLocalRing.ker_tameCharacter_of_charZero`, and
  `TauCeti.IsLocalRing.isCyclic_ramificationGroup_zero_of_charZero`: residue characteristic zero
  injectivity and cyclicity of finite inertia `G_0`.
* `ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero_of_finite_residueField`
  (in `TauCeti.IsLocalRing`): tame vanishing criterion under `[Finite (ResidueField S)]`.
* `TauCeti.IsLocalRing.tameCharacter_conj`,
  `TauCeti.IsLocalRing.tameCharacterGraded_ramificationGroupGradedConj`, and
  `TauCeti.IsLocalRing.ramificationGroupGradedToResidueField_conj`: conjugation-equivariance
  formulas on depth `0` and positive-depth graded pieces.
* `TauCeti.IsDiscreteValuationRing.ramificationGroupToUnitFiltrationGraded_eq_of_irreducible` and
  `TauCeti.IsDiscreteValuationRing.ramificationGroupGradedToUnitFiltrationGraded_eq_of_irreducible`:
  independence of the choice of uniformizer.
* `unitFiltrationGradedZeroEquivResidueFieldUnits_ramificationGroupToUnitFiltrationGraded`,
  `unitFiltrationGradedZeroEquivResidueFieldUnits_ramificationGroupGradedToUnitFiltrationGraded`,
  and
unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ramificationGroupGradedToUnitFiltrationGraded
  (in `TauCeti.IsDiscreteValuationRing`): compatibility of `θ_i` with
  `TauCeti.IsLocalRing.tameCharacter`, `TauCeti.IsLocalRing.tameCharacterGraded`, and
  `TauCeti.IsLocalRing.ramificationGroupGradedToResidueField`.
* `TauCeti.IsDiscreteValuationRing.ker_ramificationGroupToUnitFiltrationGraded`,
  `TauCeti.IsDiscreteValuationRing.ramificationGroupGradedToUnitFiltrationGraded_injective`,
  `TauCeti.IsDiscreteValuationRing.isMulCommutative_ramificationGroupGraded_zero`, and
  `TauCeti.IsDiscreteValuationRing.ramificationGroupGradedConj_zero`:
  exactness of the kernels, injectivity of `θ_i`, commutativity of `G_0 / G_1`, and triviality of
  inertia conjugation on `G_0 / G_1` under separable residue extension.
* `TauCeti.IsDiscreteValuationRing.mem_ramificationGroup_one_of_pow_sub_one_mem_maximalIdeal`: in
  prime residue characteristic `p`, an element of `G_0` lies in `G_1` once a `p`-power of its
  uniformizer ratio is congruent to `1` modulo `𝔪`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2, Propositions 5–7, 9, and Corollaries.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France **89** (1961), 105–154, n° 3.1, Proposition 1 and Corollaries 1–2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.8.5.
-/

public section

open IsLocalRing TauCeti.IsLocalRing

namespace TauCeti.IsLocalRing

section DiscreteValuationRing

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [MulSemiringAction G S]

/-! ### The lower index at a uniformizer -/

/-- For a separable residue extension, the lower index of an element of `G_0` acting on a discrete
valuation ring is read at a uniformizer: `i_G(σ) = v (σ π - π)`. -/
theorem lowerIndex_eq_addVal_smul_sub (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S} (hπ : Irreducible π) {σ : G}
    (hσ : σ ∈ ramificationGroup G S 0) :
    lowerIndex S σ = IsDiscreteValuationRing.addVal S (σ • π - π) := by
  refine (lowerIndex_le_addVal σ π).antisymm (ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_)
  rw [natCast_le_lowerIndex_iff_mem_ramificationGroup]
  cases m with
  | zero => simp [ramificationGroup_eq_top_of_le_neg_one]
  | succ m =>
    rw [(by push_cast; ring : ((m + 1 : ℕ) : ℤ) - 1 = m),
      mem_ramificationGroup_natCast_iff_smul_sub_mem R hπ.maximalIdeal_eq hσ,
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]
    exact hm

/-! ### The tame character -/

/-- Every element of `G` carries a uniformizer to a multiple of it. -/
private theorem dvd_smul_of_irreducible {π : S} (hπ : Irreducible π) (σ : G) : π ∣ σ • π := by
  rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← pow_one (maximalIdeal S),
    smul_mem_maximalIdeal_pow_iff, pow_one, hπ.maximalIdeal_eq]
  exact Ideal.mem_span_singleton_self π

/-- If `σ π = π c` for a uniformizer `π`, then `c` is a unit. -/
private theorem residue_ne_zero_of_smul_eq_mul {π c : S} (hπ : Irreducible π) {σ : G}
    (hc : σ • π = π * c) : residue S c ≠ 0 := by
  rw [residue_ne_zero_iff_isUnit]
  by_contra h
  -- Otherwise `σ π ∈ 𝔪 ^ 2`, hence `π ∈ 𝔪 ^ 2`, against `v π = 1`.
  have hπ2 : σ • π ∈ maximalIdeal S ^ 2 := by
    rw [hc, pow_two]
    exact Ideal.mul_mem_mul ((mem_maximalIdeal π).mpr hπ.not_isUnit) ((mem_maximalIdeal c).mpr h)
  rw [smul_mem_maximalIdeal_pow_iff,
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
    IsDiscreteValuationRing.addVal_uniformizer hπ] at hπ2
  norm_num at hπ2

/-- For `σ ∈ G_0`, the residue of the factor `c` with `σ π = π c` does not depend on the
uniformizer `π`. -/
private theorem residue_eq_of_smul_eq_mul {σ : G} (hσ : σ ∈ ramificationGroup G S 0)
    {π π' c c' : S} (hπ : Irreducible π) (hπ' : Irreducible π') (hc : σ • π = π * c)
    (hc' : σ • π' = π' * c') : residue S c = residue S c' := by
  obtain ⟨v, rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible S hπ hπ'
  have h : π * (c * σ • (v : S)) = π * ((v : S) * c') := by
    calc π * (c * σ • (v : S)) = σ • π * σ • (v : S) := by rw [hc]; ring
      _ = π * v * c' := by rw [← smul_mul', hc']
      _ = π * ((v : S) * c') := by ring
  have h' := congrArg (residue S) (mul_left_cancel₀ hπ.ne_zero h)
  rw [map_mul, map_mul, residue_smul_eq_of_mem_ramificationGroup_zero G S hσ,
    mul_comm (residue S (v : S))] at h'
  exact mul_right_cancel₀ ((residue_ne_zero_iff_isUnit _).mpr v.isUnit) h'

/-- The unit `c` with `σ π = π c`, for a fixed uniformizer `π` of `S`. -/
private noncomputable def smulDivUniformizer (σ : G) : S :=
  (dvd_smul_of_irreducible (IsDiscreteValuationRing.exists_irreducible S).choose_spec σ).choose

private theorem smul_eq_mul_smulDivUniformizer (σ : G) :
    σ • (IsDiscreteValuationRing.exists_irreducible S).choose =
      (IsDiscreteValuationRing.exists_irreducible S).choose * smulDivUniformizer σ :=
  (dvd_smul_of_irreducible (IsDiscreteValuationRing.exists_irreducible S).choose_spec σ).choose_spec

variable (G S) in
/-- The **tame character** `G_0 →* kˣ` of a group acting on a discrete valuation ring: it sends
`σ` to the residue of the unit `c` with `σ π = π c`, for any uniformizer `π`
(`TauCeti.IsLocalRing.coe_tameCharacter_of_smul_eq_mul`). Its kernel contains `G_1`, with
equality for a separable residue extension (`TauCeti.IsLocalRing.ker_tameCharacter`). -/
noncomputable def tameCharacter : ramificationGroup G S 0 →* (ResidueField S)ˣ :=
  MonoidHom.mk'
    (fun σ ↦ Units.mk0 (residue S (smulDivUniformizer (σ : G)))
      (residue_ne_zero_of_smul_eq_mul (IsDiscreteValuationRing.exists_irreducible S).choose_spec
        (smul_eq_mul_smulDivUniformizer _)))
    (fun σ τ ↦ by
      have hπ := (IsDiscreteValuationRing.exists_irreducible S).choose_spec
      set π := (IsDiscreteValuationRing.exists_irreducible S).choose
      -- `σ τ π = σ (π c_τ) = π c_σ σ c_τ`, and `σ c_τ ≡ c_τ` modulo `𝔪`.
      have h : ((σ * τ : ramificationGroup G S 0) : G) • π =
          π * (smulDivUniformizer (σ : G) * (σ : G) • smulDivUniformizer (τ : G)) := by
        rw [Subgroup.coe_mul, mul_smul, smul_eq_mul_smulDivUniformizer (τ : G), smul_mul',
          smul_eq_mul_smulDivUniformizer (σ : G), mul_assoc]
      ext
      simp only [Units.val_mk0, Units.val_mul]
      rw [residue_eq_of_smul_eq_mul (σ * τ).property hπ hπ (smul_eq_mul_smulDivUniformizer _) h,
        map_mul, residue_smul_eq_of_mem_ramificationGroup_zero G S σ.property])

/-- **The tame character at a uniformizer**: if `σ π = π c` for a uniformizer `π`, then the tame
character of `σ` is the residue of `c`. In particular it does not depend on the uniformizer. -/
theorem coe_tameCharacter_of_smul_eq_mul {π c : S} (hπ : Irreducible π)
    {σ : ramificationGroup G S 0} (hc : (σ : G) • π = π * c) :
    (tameCharacter G S σ : ResidueField S) = residue S c :=
  residue_eq_of_smul_eq_mul σ.property (IsDiscreteValuationRing.exists_irreducible S).choose_spec hπ
    (smul_eq_mul_smulDivUniformizer _) hc

/-- The tame character of `σ` is trivial exactly when `σ π ≡ π` modulo `𝔪 ^ 2`, for any
uniformizer `π`. -/
theorem tameCharacter_eq_one_iff_smul_sub_mem {π : S} (hπ : Irreducible π)
    {σ : ramificationGroup G S 0} :
    tameCharacter G S σ = 1 ↔ (σ : G) • π - π ∈ maximalIdeal S ^ 2 := by
  obtain ⟨c, hc⟩ := dvd_smul_of_irreducible hπ (σ : G)
  rw [Units.ext_iff, coe_tameCharacter_of_smul_eq_mul hπ hc, Units.val_one, ← sub_eq_zero,
    ← map_one (residue S), ← map_sub, residue_eq_zero_iff, hc,
    (by ring : π * c - π = (c - 1) * π ^ 1)]
  refine ⟨fun h ↦ ?_, fun h ↦
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ hπ h⟩
  rw [pow_two, pow_one]
  exact Ideal.mul_mem_mul h ((mem_maximalIdeal π).mpr hπ.not_isUnit)

/-- The tame character is trivial on the first ramification group. -/
theorem ramificationGroup_one_subgroupOf_le_ker_tameCharacter :
    (ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0) ≤ (tameCharacter G S).ker := by
  intro σ hσ
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  rw [MonoidHom.mem_ker, tameCharacter_eq_one_iff_smul_sub_mem hπ]
  exact (mem_ramificationGroup_natCast_iff (n := 1)).mp hσ π

/-- **The kernel of the tame character is `G_1`**, viewed inside `G_0`, when the residue extension
over a local ring `R` fixed by `G` is separable. -/
theorem ker_tameCharacter (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    (tameCharacter G S).ker = (ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0) := by
  refine le_antisymm (fun σ hσ ↦ ?_) ramificationGroup_one_subgroupOf_le_ker_tameCharacter
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  rw [MonoidHom.mem_ker, tameCharacter_eq_one_iff_smul_sub_mem hπ] at hσ
  exact (mem_ramificationGroup_natCast_iff_smul_sub_mem R hπ.maximalIdeal_eq σ.property
    (n := 1)).mpr hσ

variable (G S) in
/-- The tame character on the tame quotient `G_0 / G_1`. -/
noncomputable def tameCharacterGraded : RamificationGroupGraded G S 0 →* (ResidueField S)ˣ :=
  QuotientGroup.lift _ (tameCharacter G S) (by
    rw [zero_add]
    exact ramificationGroup_one_subgroupOf_le_ker_tameCharacter)

@[simp]
theorem tameCharacterGraded_mk (σ : ramificationGroup G S 0) :
    tameCharacterGraded G S (σ : RamificationGroupGraded G S 0) = tameCharacter G S σ :=
  (rfl)

/-- For a separable residue extension, the tame character embeds `G_0 / G_1` into `kˣ`. -/
theorem tameCharacterGraded_injective (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    Function.Injective (tameCharacterGraded G S) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  induction g using QuotientGroup.induction_on with
  | H σ =>
    rw [tameCharacterGraded_mk, ← MonoidHom.mem_ker, ker_tameCharacter R] at hg
    rwa [QuotientGroup.eq_one_iff, zero_add]

/-- **The tame quotient is cyclic**: a finite `G_0 / G_1` embeds into the multiplicative group of
the residue field, when the residue extension is separable. -/
theorem isCyclic_ramificationGroupGraded_zero (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    [Finite (RamificationGroupGraded G S 0)] :
    IsCyclic (RamificationGroupGraded G S 0) :=
  isCyclic_of_injective_ringHom ((Units.coeHom _).comp (tameCharacterGraded G S))
    (Units.val_injective.comp (tameCharacterGraded_injective R))

/-- **The order of the tame quotient is prime to the residue characteristic**: the index of
`G_1` in `G_0` is not divisible by `p` when `G_0 / G_1` is finite and the residue extension is
separable. The quotient embeds into `kˣ`, which has no element of order `p` when `k` has
characteristic `p`, and for `p = 0` the statement is the nonvanishing of the index. -/
theorem not_dvd_index_ramificationGroup_one (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    [Finite (RamificationGroupGraded G S 0)] (p : ℕ) [CharP (ResidueField S) p] :
    ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index := by
  rw [Subgroup.index, ← zero_add (1 : ℤ)]
  rcases CharP.char_is_prime_or_zero (ResidueField S) p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := RamificationGroupGraded G S 0) p hdvd
    -- The image of `x` would be a primitive `p`-th root of unity in characteristic `p`.
    have hord : orderOf ((tameCharacterGraded G S x : (ResidueField S)ˣ) : ResidueField S) = p := by
      rw [orderOf_units, orderOf_injective _ (tameCharacterGraded_injective R) x, hx]
    have : NeZero p := ⟨hp.ne_zero⟩
    exact (hord ▸ IsPrimitiveRoot.orderOf _).neZero'.out (CharP.cast_eq_zero _ p)
  · rw [zero_dvd_iff]
    exact Nat.card_pos.ne'

/-! ### Residue characteristic zero -/

/-- In residue characteristic zero, a finite-order inertia element `σ ∈ G_0` that moves a
uniformizer `ϖ` by an element of `𝔪 ^ 2` lies in wild inertia `G_1`, with no base ring or
separability assumption. -/
theorem mem_ramificationGroup_one_of_charZero [CharZero (ResidueField S)]
    {ϖ : S} (hϖ : Irreducible ϖ) {σ : G} (hσ : σ ∈ ramificationGroup G S 0)
    (hfin : IsOfFinOrder σ) (hϖ2 : σ • ϖ - ϖ ∈ maximalIdeal S ^ 2) :
    σ ∈ ramificationGroup G S 1 := by
  have h1 : σ ∈ (maximalIdeal S ^ 2).inertia G :=
    mem_inertia_of_forall_mem_of_pow_mem
      (Ideal.mem_inertia.mpr (mem_ramificationGroup_zero_iff.mp hσ))
      (fun w hw ↦ smul_sub_mem_maximalIdeal_pow_succ_of_uniformizer hϖ.maximalIdeal_eq hϖ2
        (fun y ↦ by simpa only [pow_one] using mem_ramificationGroup_zero_iff.mp hσ y) hw)
      (Nat.cast_ne_zero.mpr hfin.orderOf_pos.ne')
      (by rw [pow_orderOf_eq_one]; exact one_mem _)
  simpa [ramificationGroup_def] using h1

variable (G S) in
/-- **In residue characteristic zero, the tame character is injective** whenever `G` acts faithfully
on `S` and `G_0` is finite, with no base ring or separability assumption. -/
theorem ker_tameCharacter_of_charZero [CharZero (ResidueField S)] [FaithfulSMul G S]
    [Finite (ramificationGroup G S 0)] :
    (tameCharacter G S).ker = ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  rw [eq_bot_iff]
  intro σ hσ
  rw [MonoidHom.mem_ker, tameCharacter_eq_one_iff_smul_sub_mem hϖ] at hσ
  have h1 : (σ : G) ∈ ramificationGroup G S 1 :=
    mem_ramificationGroup_one_of_charZero hϖ σ.property
      ((ramificationGroup G S 0).subtype.isOfFinOrder (isOfFinOrder_of_finite σ)) hσ
  have : Finite (ramificationGroup G S 1) :=
    finite_ramificationGroup_of_le (by omega : (0 : ℤ) ≤ 1)
  rw [ramificationGroup_eq_bot_of_charZero one_pos (iInf_ramificationGroup_eq_bot G S)] at h1
  exact Subtype.ext h1

/-- **Inertia `G_0` is cyclic in residue characteristic zero**, whenever `G` acts faithfully on `S`
and `G_0` is finite, with no base ring or separability assumption. -/
theorem isCyclic_ramificationGroup_zero_of_charZero [CharZero (ResidueField S)] [FaithfulSMul G S]
    [Finite (ramificationGroup G S 0)] :
    IsCyclic (ramificationGroup G S 0) :=
  isCyclic_of_injective_ringHom
    ((Units.coeHom (ResidueField S)).comp (tameCharacter G S))
    (Units.val_injective.comp
      ((MonoidHom.ker_eq_bot_iff _).mp (ker_tameCharacter_of_charZero G S)))

/-! ### The positive-depth graded embeddings -/

/-- An element of `G_{n+1}` moves a uniformizer `π` by a multiple of `π ^ (n + 2)`. -/
private theorem pow_dvd_smul_sub {π : S} (hπ : Irreducible π) {n : ℕ}
    (σ : ramificationGroup G S ((n : ℤ) + 1)) : π ^ (n + 2) ∣ (σ : G) • π - π := by
  have h := mem_ramificationGroup_iff.mp σ.property π
  rwa [(by omega : ((n : ℤ) + 1 + 1).toNat = n + 2), hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h

omit [IsDiscreteValuationRing S] in
/-- The factor `c` with `σ π - π = π ^ (n + 2) c` is unique. -/
private theorem eq_of_smul_sub_eq_pow_mul {π : S} (hπ : Irreducible π) {n : ℕ} {σ : G} {c c' : S}
    (hc : σ • π - π = π ^ (n + 2) * c) (hc' : σ • π - π = π ^ (n + 2) * c') : c = c' :=
  mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) (hc.symm.trans hc')

/-- The homomorphism `G_{n+1} →* Multiplicative k` in the coordinate of the uniformizer `π`: it
sends `σ` to the residue of the `c` with `σ π - π = π ^ (n + 2) c`
(`TauCeti.IsLocalRing.ramificationGroupToResidueField_apply_of_smul_sub_eq`). Its kernel contains
`G_{n+2}`, with equality for a separable residue extension
(`TauCeti.IsLocalRing.ker_ramificationGroupToResidueField`). -/
noncomputable def ramificationGroupToResidueField {π : S} (hπ : Irreducible π) (n : ℕ) :
    ramificationGroup G S ((n : ℤ) + 1) →* Multiplicative (ResidueField S) :=
  MonoidHom.mk' (fun σ ↦ Multiplicative.ofAdd (residue S (pow_dvd_smul_sub hπ σ).choose))
    (fun σ τ ↦ by
      -- `σ τ π - π = σ (π ^ (n + 2) c_τ) + π ^ (n + 2) c_σ`, and `σ - 1` moves
      -- `π ^ (n + 2) c_τ` into `𝔪 ^ (n + 3)`.
      have hcσ := (pow_dvd_smul_sub hπ σ).choose_spec
      have hcτ := (pow_dvd_smul_sub hπ τ).choose_spec
      have hcστ := (pow_dvd_smul_sub hπ (σ * τ)).choose_spec
      set cσ := (pow_dvd_smul_sub hπ σ).choose
      set cτ := (pow_dvd_smul_sub hπ τ).choose
      have hσ : (σ : G) ∈ ramificationGroup G S (n + 1 : ℕ) := by exact_mod_cast σ.property
      have hy : π ^ (n + 2) * cτ ∈ maximalIdeal S ^ (n + 1 + 1) := by
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      obtain ⟨e, he⟩ : π ^ (n + 3) ∣ (σ : G) • (π ^ (n + 2) * cτ) - π ^ (n + 2) * cτ := by
        rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
        exact Ideal.pow_le_pow_right (by omega)
          (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup hσ hy)
      have h : ((σ * τ : ramificationGroup G S ((n : ℤ) + 1)) : G) • π - π =
          π ^ (n + 2) * (cσ + cτ + π * e) := by
        rw [Subgroup.coe_mul, mul_smul, ← sub_add_cancel ((τ : G) • π) π, hcτ, smul_add,
          ← sub_add_cancel ((σ : G) • (π ^ (n + 2) * cτ)) (π ^ (n + 2) * cτ), he,
          ← sub_add_cancel ((σ : G) • π) π, hcσ]
        ring
      have hπ0 : residue S π = 0 :=
        (residue_eq_zero_iff π).mpr ((mem_maximalIdeal π).mpr hπ.not_isUnit)
      rw [eq_of_smul_sub_eq_pow_mul hπ hcστ h, (residue S).map_add, (residue S).map_add,
        (residue S).map_mul, hπ0, zero_mul, add_zero, ofAdd_add])

/-- The positive-depth homomorphism at an element `σ` with `σ π - π = π ^ (n + 2) c` is the residue
of `c`. -/
theorem ramificationGroupToResidueField_apply_of_smul_sub_eq {π : S} (hπ : Irreducible π) {n : ℕ}
    {σ : ramificationGroup G S ((n : ℤ) + 1)} {c : S} (hc : (σ : G) • π - π = π ^ (n + 2) * c) :
    ramificationGroupToResidueField hπ n σ = Multiplicative.ofAdd (residue S c) := by
  rw [ramificationGroupToResidueField, MonoidHom.mk'_apply,
    eq_of_smul_sub_eq_pow_mul hπ (pow_dvd_smul_sub hπ σ).choose_spec hc]

/-- The positive-depth homomorphism at `σ` is trivial exactly when `σ π ≡ π` modulo
`𝔪 ^ (n + 3)`. -/
theorem ramificationGroupToResidueField_eq_one_iff {π : S} (hπ : Irreducible π) {n : ℕ}
    {σ : ramificationGroup G S ((n : ℤ) + 1)} :
    ramificationGroupToResidueField hπ n σ = 1 ↔ (σ : G) • π - π ∈ maximalIdeal S ^ (n + 3) := by
  obtain ⟨c, hc⟩ := pow_dvd_smul_sub hπ σ
  rw [ramificationGroupToResidueField_apply_of_smul_sub_eq hπ hc, ← ofAdd_zero,
    Multiplicative.ofAdd.apply_eq_iff_eq, residue_eq_zero_iff, hc, mul_comm]
  refine ⟨fun h ↦ ?_, fun h ↦
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ hπ h⟩
  rw [pow_succ']
  exact Ideal.mul_mem_mul h (Ideal.pow_mem_pow ((mem_maximalIdeal π).mpr hπ.not_isUnit) _)

/-- **Changing the uniformizer** in the positive-depth homomorphism: if `π' = π a`, then the
coordinate of `σ` at `π` is `a ^ (n + 1)` times its coordinate at `π'`, modulo `𝔪`. -/
theorem toAdd_ramificationGroupToResidueField_of_mul_eq {π π' a : S} (hπ : Irreducible π)
    (hπ' : Irreducible π') (ha : π * a = π') {n : ℕ} (σ : ramificationGroup G S ((n : ℤ) + 1)) :
    (ramificationGroupToResidueField hπ n σ).toAdd =
      residue S a ^ (n + 1) * (ramificationGroupToResidueField hπ' n σ).toAdd := by
  obtain ⟨c, hc⟩ := pow_dvd_smul_sub hπ σ
  obtain ⟨a', ha'⟩ := ((hπ'.isUnit_or_isUnit ha.symm).resolve_left hπ.not_isUnit).exists_right_inv
  obtain ⟨b, hb⟩ : π ^ (n + 2) ∣ (σ : G) • a - a := by
    have h := mem_ramificationGroup_iff.mp σ.property a
    rwa [(by omega : ((n : ℤ) + 1 + 1).toNat = n + 2), hπ.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  -- `σ π' - π' = π' ^ (n + 2) a' ^ (n + 2) (π b + c a + c π ^ (n + 2) b)`, with `a a' = 1`.
  have hpow : (a * a') ^ (n + 2) = 1 := by rw [ha', one_pow]
  have hc' : (σ : G) • π' - π' =
      π' ^ (n + 2) * (a' ^ (n + 2) * (π * b + c * a + c * π ^ (n + 2) * b)) := by
    rw [← ha, smul_mul']
    linear_combination (σ : G) • a * hc + (π + π ^ (n + 2) * c) * hb -
      π ^ (n + 2) * (π * b + c * a + c * π ^ (n + 2) * b) * hpow
  have hπ0 : residue S π = 0 :=
    (residue_eq_zero_iff π).mpr ((mem_maximalIdeal π).mpr hπ.not_isUnit)
  have hres : (residue S a * residue S a') ^ (n + 2) = 1 := by
    rw [← map_mul, ha', map_one, one_pow]
  rw [ramificationGroupToResidueField_apply_of_smul_sub_eq hπ hc,
    ramificationGroupToResidueField_apply_of_smul_sub_eq hπ' hc', toAdd_ofAdd, toAdd_ofAdd]
  simp only [map_mul, map_add, map_pow, hπ0, zero_mul, zero_add, ne_eq, add_eq_zero,
    OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero, add_zero]
  linear_combination (-residue S c) * hres

/-- The positive-depth homomorphism is trivial on `G_{n+2}`. -/
theorem ramificationGroup_add_one_subgroupOf_le_ker_ramificationGroupToResidueField {π : S}
    (hπ : Irreducible π) (n : ℕ) :
    (ramificationGroup G S ((n : ℤ) + 1 + 1)).subgroupOf (ramificationGroup G S ((n : ℤ) + 1)) ≤
      (ramificationGroupToResidueField hπ n).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker, ramificationGroupToResidueField_eq_one_iff hπ]
  have h := mem_ramificationGroup_iff.mp hσ π
  rwa [(by omega : ((n : ℤ) + 1 + 1 + 1).toNat = n + 3)] at h

/-- **The kernel of the positive-depth homomorphism is `G_{n+2}`**, viewed inside `G_{n+1}`, when
the residue extension over a local ring `R` fixed by `G` is separable. -/
theorem ker_ramificationGroupToResidueField (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S} (hπ : Irreducible π)
    (n : ℕ) :
    (ramificationGroupToResidueField hπ n).ker =
      (ramificationGroup G S ((n : ℤ) + 1 + 1)).subgroupOf
        (ramificationGroup G S ((n : ℤ) + 1)) := by
  refine le_antisymm (fun σ hσ ↦ ?_)
    (ramificationGroup_add_one_subgroupOf_le_ker_ramificationGroupToResidueField hπ n)
  rw [MonoidHom.mem_ker, ramificationGroupToResidueField_eq_one_iff hπ] at hσ
  rw [Subgroup.mem_subgroupOf, (by push_cast; ring : (n : ℤ) + 1 + 1 = (n + 2 : ℕ)),
    mem_ramificationGroup_natCast_iff_smul_sub_mem R hπ.maximalIdeal_eq
      (ramificationGroup_antitone G S (by omega) σ.property)]
  exact hσ

/-- The positive-depth homomorphism on the graded piece `G_{n+1} / G_{n+2}`. -/
noncomputable def ramificationGroupGradedToResidueField {π : S} (hπ : Irreducible π) (n : ℕ) :
    RamificationGroupGraded G S ((n : ℤ) + 1) →* Multiplicative (ResidueField S) :=
  QuotientGroup.lift _ (ramificationGroupToResidueField hπ n)
    (ramificationGroup_add_one_subgroupOf_le_ker_ramificationGroupToResidueField hπ n)

@[simp]
theorem ramificationGroupGradedToResidueField_mk {π : S} (hπ : Irreducible π) (n : ℕ)
    (σ : ramificationGroup G S ((n : ℤ) + 1)) :
    ramificationGroupGradedToResidueField hπ n (σ : RamificationGroupGraded G S ((n : ℤ) + 1)) =
      ramificationGroupToResidueField hπ n σ :=
  (rfl)

/-- For a separable residue extension, the positive-depth graded piece `G_{n+1} / G_{n+2}` embeds
into the additive group of the residue field. -/
theorem ramificationGroupGradedToResidueField_injective (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass G R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S} (hπ : Irreducible π)
    (n : ℕ) : Function.Injective (ramificationGroupGradedToResidueField (G := G) hπ n) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  induction g using QuotientGroup.induction_on with
  | H σ =>
    rw [ramificationGroupGradedToResidueField_mk, ← MonoidHom.mem_ker,
      ker_ramificationGroupToResidueField R hπ n] at hg
    rwa [QuotientGroup.eq_one_iff]

section

variable (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S] [IsLocalHom (algebraMap R S)]
  [SMulCommClass G R S] [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
variable (G S)
include R

/-- When the residue extension is separable, the order of the tame quotient `G_0 / G_1` divides
`#(ResidueField S) - 1`. -/
theorem card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one :
    Nat.card (RamificationGroupGraded G S 0) ∣ Nat.card (ResidueField S) - 1 := by
  rw [← Nat.card_units]
  exact Subgroup.card_dvd_of_injective _ (tameCharacterGraded_injective R)

/-- **Wild inertia is trivial if and only if `p` does not divide `#G_0`** when `ResidueField S` is
finite (the tamely ramified case), without assuming `G_0` is finite. -/
theorem ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero_of_finite_residueField
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p] [Finite (ResidueField S)]
    [FaithfulSMul G S] :
    ramificationGroup G S 1 = ⊥ ↔ ¬ p ∣ Nat.card (ramificationGroup G S 0) := by
  by_cases hfin : Finite (ramificationGroup G S 0)
  · exact ramificationGroup_one_eq_bot_iff_not_dvd_natCard p
      (not_dvd_index_ramificationGroup_one R p)
  · have hinf := not_finite_iff_infinite.mp hfin
    rw [Nat.card_eq_zero_of_infinite]
    simp only [dvd_zero, not_true_eq_false, iff_false]
    intro h
    have hker := ker_tameCharacter R (G := G) (S := S)
    rw [h, Subgroup.bot_subgroupOf, MonoidHom.ker_eq_bot_iff] at hker
    exact hfin (Finite.of_injective _ hker)

end

/-! ### Conjugation equivariance -/

/-- **Conjugation equivariance of the tame character** (Serre, *Local Fields*, IV §2,
Proposition 9): conjugating `σ ∈ G_0` by `g ∈ G` acts on `tameCharacter G S σ` via the induced
action of `g` on `ResidueField S`. -/
@[simp]
theorem tameCharacter_conj (g : G) (σ : ramificationGroup G S (0 : ℤ)) :
    (tameCharacter G S (MulAut.conjNormal g σ) : ResidueField S) =
      g • (tameCharacter G S σ : ResidueField S) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hσϖ : Irreducible ((σ : G) • ϖ) := hϖ.smul (σ : G)
  have hgϖ : Irreducible (g • ϖ) := hϖ.smul g
  -- Write `σ ϖ = ϖ u` with `u` a unit of `S`; then `(g σ g⁻¹) (g ϖ) = (g ϖ) (g u)`.
  set u : S := (uniformizerChangeUnit ϖ ((σ : G) • ϖ) hϖ hσϖ : S)
  have hu : ϖ * u = (σ : G) • ϖ := mul_uniformizerChangeUnit ϖ _ hϖ hσϖ
  have hgu : (MulAut.conjNormal g σ : G) • (g • ϖ) = g • ϖ * g • u := by
    rw [MulAut.conjNormal_apply, mul_smul, mul_smul, inv_smul_smul, ← hu, smul_mul']
  rw [coe_tameCharacter_of_smul_eq_mul hgϖ hgu, coe_tameCharacter_of_smul_eq_mul hϖ hu.symm,
    ResidueField.residue_smul]

/-- Conjugation by `g ∈ G` on `G_0 / G_1` corresponds under `tameCharacterGraded` to the induced
action of `g` on `ResidueField S`. -/
@[simp]
theorem tameCharacterGraded_ramificationGroupGradedConj (g : G)
    (x : RamificationGroupGraded G S (0 : ℤ)) :
    (tameCharacterGraded G S (ramificationGroupGradedConj G S g 0 x) : ResidueField S) =
      g • (tameCharacterGraded G S x : ResidueField S) := by
  induction x using QuotientGroup.induction_on with
  | _ σ =>
    rw [ramificationGroupGradedConj_mk, tameCharacterGraded_mk, tameCharacterGraded_mk,
      tameCharacter_conj]

/-- The change unit from `ϖ` to `σ⁻¹ • ϖ` has residue equal to the inverse tame character of
`σ`. -/
private theorem residue_uniformizerChangeUnit_inv_smul {ϖ : S} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G S 0) (hσϖ : Irreducible ((σ : G)⁻¹ • ϖ) := hϖ.smul _) :
    residue S (uniformizerChangeUnit ϖ ((σ : G)⁻¹ • ϖ) hϖ hσϖ : S) =
      (tameCharacter G S σ : ResidueField S)⁻¹ := by
  have h1 : (tameCharacter G S σ⁻¹ : ResidueField S) =
      residue S (uniformizerChangeUnit ϖ ((σ : G)⁻¹ • ϖ) hϖ hσϖ : S) :=
    coe_tameCharacter_of_smul_eq_mul hϖ (by simp)
  rw [← h1, map_inv, Units.val_inv_eq_inv_val]

/-- **Conjugation action formula on positive ramification quotients** (Serre, *Local Fields*,
IV §2, Proposition 9): in the residue coordinate determined by `ϖ`, conjugation by `σ ∈ G_0` acts
on `G_{n+1} / G_{n+2}` as multiplication by `(tameCharacter G S σ) ^ (n + 1)`. -/
@[simp]
theorem ramificationGroupGradedToResidueField_conj (n : ℕ) {ϖ : S} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G S 0) (τ : RamificationGroupGraded G S ((n : ℤ) + 1)) :
    (ramificationGroupGradedToResidueField hϖ n
        (ramificationGroupGradedConj G S (σ : G) ((n : ℤ) + 1) τ)).toAdd =
      (tameCharacter G S σ : ResidueField S) ^ (n + 1) *
        (ramificationGroupGradedToResidueField hϖ n τ).toAdd := by
  induction τ using QuotientGroup.induction_on with
  | _ τ =>
    let g : G := σ
    let ϖ' : S := g⁻¹ • ϖ
    have hϖ' : Irreducible ϖ' := hϖ.smul g⁻¹
    have hmove : (τ : G) • ϖ' - ϖ' ∈ maximalIdeal S ^ (n + 2) :=
      mem_ramificationGroup_add_one_iff.mp τ.property ϖ'
    rw [hϖ'.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmove
    obtain ⟨y, hy⟩ := hmove
    -- The coordinate of `τ` at the moved uniformizer `ϖ' = g⁻¹ • ϖ` is the residue of `y`, and
    -- `g τ g⁻¹` moves `ϖ` by `(g • y) * ϖ ^ (n + 2)`, with the same residue.
    have hτcoord :
        (ramificationGroupToResidueField hϖ' n τ).toAdd = residue S y := by
      rw [ramificationGroupToResidueField_apply_of_smul_sub_eq hϖ' (by rw [← hy, mul_comm]),
        toAdd_ofAdd]
    have hconjMove :
        ((MulAut.conjNormal g τ : ramificationGroup G S ((n : ℤ) + 1)) : G) • ϖ - ϖ =
          ϖ ^ (n + 2) * (g • y) := by
      calc
        _ = g • ((τ : G) • ϖ' - ϖ') := by
          simp [ϖ', MulAut.conjNormal_apply, mul_smul, smul_sub]
        _ = g • (y * ϖ' ^ (n + 2)) := by rw [hy]
        _ = ϖ ^ (n + 2) * (g • y) := by simp [ϖ', smul_mul', smul_pow', mul_comm]
    have hconjCoord :
        (ramificationGroupToResidueField hϖ n (MulAut.conjNormal g τ)).toAdd =
          residue S (g • y) := by
      rw [ramificationGroupToResidueField_apply_of_smul_sub_eq hϖ hconjMove, toAdd_ofAdd]
    have hresidue : residue S (g • y) = residue S y :=
      residue_smul_eq_of_mem_ramificationGroup_zero G S σ.property y
    -- Changing back from `ϖ'` to `ϖ` adds the inverse tame-character factor.
    have hchange := toAdd_ramificationGroupToResidueField_of_mul_eq hϖ hϖ'
      (mul_uniformizerChangeUnit ϖ ϖ' hϖ hϖ') τ
    have hτ' : (ramificationGroupToResidueField hϖ n τ).toAdd =
        ((tameCharacter G S σ : ResidueField S) ^ (n + 1))⁻¹ *
          (ramificationGroupToResidueField hϖ' n τ).toAdd := by
      simpa [g, ϖ', residue_uniformizerChangeUnit_inv_smul hϖ σ hϖ'] using hchange
    -- Combine: the conjugate coordinate at `ϖ` equals the coordinate of `τ` at `ϖ'`, which by
    -- `hτ'` cancels the inverse tame-character factor to give `(tameCharacter G S σ) ^ (n + 1)`.
    calc
      (ramificationGroupGradedToResidueField hϖ n
          (ramificationGroupGradedConj G S (σ : G) ((n : ℤ) + 1)
            (QuotientGroup.mk τ))).toAdd
        = (ramificationGroupToResidueField hϖ n (MulAut.conjNormal g τ)).toAdd := by
            simp [g]
      _ = (ramificationGroupToResidueField hϖ' n τ).toAdd := by
            rw [hconjCoord, hresidue, hτcoord]
      _ = (tameCharacter G S σ : ResidueField S) ^ (n + 1) *
            (ramificationGroupGradedToResidueField hϖ n (QuotientGroup.mk τ)).toAdd := by
            rw [ramificationGroupGradedToResidueField_mk, hτ']
            have hne : (tameCharacter G S σ : ResidueField S) ≠ 0 := Units.ne_zero _
            field_simp

end DiscreteValuationRing

end TauCeti.IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

/-! ### Uniformizer ratios and graded homomorphisms -/

section Homomorphisms

variable {G : Type*} [Group G] {B : Type*} [CommRing B] [IsDomain B]
  [_root_.IsDiscreteValuationRing B] [MulSemiringAction G B]

private theorem uniformizerChangeUnit_smul_mem_unitFiltration {ϖ : B} (hϖ : Irreducible ϖ)
    {i : ℕ} {σ : G} (hσϖ : Irreducible (σ • ϖ))
    (hσ : σ ∈ ramificationGroup G B (i : ℤ)) :
    uniformizerChangeUnit ϖ (σ • ϖ) hϖ hσϖ ∈ unitFiltration B i := by
  rw [mem_unitFiltration_iff_mul_irreducible_mem hϖ, sub_mul, one_mul, mul_comm,
    mul_uniformizerChangeUnit]
  exact mem_ramificationGroup_natCast_iff.mp hσ ϖ

/-- The unit `u_σ ∈ U_i` carrying a uniformizer `ϖ` to `(σ : G) • ϖ`, for `σ` in the `i`-th
ramification group `G_i`. -/
noncomputable def uniformizerRatio (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G B (i : ℤ)) : unitFiltration B i :=
  have hσϖ : Irreducible ((σ : G) • ϖ) := hϖ.smul (σ : G)
  ⟨uniformizerChangeUnit ϖ ((σ : G) • ϖ) hϖ hσϖ,
    uniformizerChangeUnit_smul_mem_unitFiltration hϖ hσϖ σ.property⟩

/-- Multiplying `ϖ` on the right by `uniformizerRatio i hϖ σ` gives `(σ : G) • ϖ`. -/
@[simp]
theorem mul_coe_uniformizerRatio (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G B (i : ℤ)) :
    ϖ * ((uniformizerRatio i hϖ σ : Bˣ) : B) = (σ : G) • ϖ :=
  mul_uniformizerChangeUnit ϖ ((σ : G) • ϖ) hϖ _

private theorem coe_uniformizerRatio (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G B (i : ℤ))
    (hσϖ : Irreducible ((σ : G) • ϖ) := hϖ.smul (σ : G)) :
    (uniformizerRatio i hϖ σ : Bˣ) = uniformizerChangeUnit ϖ ((σ : G) • ϖ) hϖ hσϖ :=
  rfl

/-- The uniformizer ratio of the identity element is `1`. -/
@[simp]
theorem uniformizerRatio_one (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ) :
    uniformizerRatio (G := G) i hϖ 1 = 1 := by
  exact Subtype.ext (Units.ext (mul_left_cancel₀ hϖ.ne_zero (by simp)))

/-- The 1-cocycle identity `u_{στ} = u_σ * σ(u_τ)` in `Bˣ` for the uniformizer ratio. -/
theorem coe_uniformizerRatio_mul (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ)
    (σ τ : ramificationGroup G B (i : ℤ)) :
    (uniformizerRatio i hϖ (σ * τ) : Bˣ) =
      (uniformizerRatio i hϖ σ : Bˣ) *
        Units.map (MulSemiringAction.toRingHom G B (σ : G)).toMonoidHom
          (uniformizerRatio i hϖ τ : Bˣ) := by
  rw [coe_uniformizerRatio i hϖ (σ * τ), coe_uniformizerRatio i hϖ σ,
    coe_uniformizerRatio i hϖ τ,
    (MulSemiringAction.toRingHom G B (σ : G)).unitsMap_uniformizerChangeUnit ϖ ((τ : G) • ϖ)
      hϖ (hϖ.smul (τ : G)) (hϖ.smul (σ : G)) ((hϖ.smul (τ : G)).smul (σ : G))]
  have hmul : ((σ * τ : ramificationGroup G B (i : ℤ)) : G) • ϖ = (σ : G) • (τ : G) • ϖ := by
    rw [Subgroup.coe_mul, mul_smul]
  simp_rw [MulSemiringAction.toRingHom_apply, hmul]
  exact (uniformizerChangeUnit_mul ϖ ((σ : G) • ϖ) ((σ : G) • (τ : G) • ϖ) hϖ
    (hϖ.smul (σ : G)) _).symm

/-- The **quotient homomorphism** `G_i →* U_i / U_{i+1}` sending `σ` to the class of its
uniformizer ratio `u_σ`. It does not depend on `ϖ`
(`ramificationGroupToUnitFiltrationGraded_eq_of_irreducible`) and kills `G_{i+1}`. -/
noncomputable def ramificationGroupToUnitFiltrationGraded (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ) :
    ramificationGroup G B (i : ℤ) →* UnitFiltrationGraded B i :=
  MonoidHom.mk' (fun σ ↦ QuotientGroup.mk (uniformizerRatio i hϖ σ)) <| by
    intro σ τ
    rw [← QuotientGroup.mk_mul]
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf, ← Subgroup.inv_mem_iff]
    have hcocycle :
        ((↑((uniformizerRatio i hϖ (σ * τ))⁻¹ *
            (uniformizerRatio i hϖ σ * uniformizerRatio i hϖ τ)))⁻¹ : Bˣ) =
          Units.map (MulSemiringAction.toRingHom G B (σ : G)).toMonoidHom
            (uniformizerRatio i hϖ τ : Bˣ) / (uniformizerRatio i hϖ τ : Bˣ) := by
      push_cast
      rw [coe_uniformizerRatio_mul]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    rw [hcocycle]
    exact unitsMap_div_mem_unitFiltration_succ σ.property _

/-- Evaluates `ramificationGroupToUnitFiltrationGraded i hϖ` at `σ` as the quotient class of
`uniformizerRatio i hϖ σ`. -/
@[simp]
theorem ramificationGroupToUnitFiltrationGraded_apply (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G B (i : ℤ)) :
    ramificationGroupToUnitFiltrationGraded i hϖ σ =
      QuotientGroup.mk (uniformizerRatio i hϖ σ) :=
  (rfl)

/-- **Change-of-uniformizer coboundary law** for the uniformizer ratio: if `ϖ' = ϖ * a`, then
`a * u_σ(ϖ') = u_σ(ϖ) * σ(a)` in `Bˣ`. -/
theorem coe_uniformizerRatio_change (i : ℕ) {ϖ ϖ' : B} (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') (σ : ramificationGroup G B (i : ℤ)) :
    uniformizerChangeUnit ϖ ϖ' hϖ hϖ' * (uniformizerRatio i hϖ' σ : Bˣ) =
      (uniformizerRatio i hϖ σ : Bˣ) *
        Units.map (MulSemiringAction.toRingHom G B (σ : G)).toMonoidHom
          (uniformizerChangeUnit ϖ ϖ' hϖ hϖ') := by
  rw [coe_uniformizerRatio i hϖ' σ, coe_uniformizerRatio i hϖ σ,
    (MulSemiringAction.toRingHom G B (σ : G)).unitsMap_uniformizerChangeUnit ϖ ϖ'
      hϖ hϖ' (hϖ.smul (σ : G)) (hϖ'.smul (σ : G)),
    uniformizerChangeUnit_mul]
  simp_rw [MulSemiringAction.toRingHom_apply]
  exact (uniformizerChangeUnit_mul ϖ ((σ : G) • ϖ) ((σ : G) • ϖ') hϖ (hϖ.smul (σ : G))
    (hϖ'.smul (σ : G))).symm

/-- The quotient homomorphism `G_i →* U_i / U_{i+1}` does not depend on the choice of
uniformizer. -/
theorem ramificationGroupToUnitFiltrationGraded_eq_of_irreducible (i : ℕ) {ϖ ϖ' : B}
    (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    ramificationGroupToUnitFiltrationGraded (G := G) i hϖ =
      ramificationGroupToUnitFiltrationGraded (G := G) i hϖ' := by
  refine MonoidHom.ext fun σ ↦ ?_
  rw [ramificationGroupToUnitFiltrationGraded_apply, ramificationGroupToUnitFiltrationGraded_apply]
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf]
  set a := uniformizerChangeUnit ϖ ϖ' hϖ hϖ'
  have hrel :
      ((uniformizerRatio i hϖ σ)⁻¹ * uniformizerRatio i hϖ' σ : unitFiltration B i).val =
        Units.map (MulSemiringAction.toRingHom G B (σ : G)).toMonoidHom a / a := by
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, inv_mul_eq_div, div_eq_div_iff_mul_eq_mul]
    simpa [mul_comm] using coe_uniformizerRatio_change i hϖ hϖ' σ
  rw [hrel]
  exact unitsMap_div_mem_unitFiltration_succ σ.property a

/-- An element `σ ∈ G_i` lies in the kernel of `ramificationGroupToUnitFiltrationGraded i hϖ`
if and only if `(σ : G) • ϖ - ϖ ∈ 𝔪 ^ (i + 2)`. -/
theorem mem_ker_ramificationGroupToUnitFiltrationGraded_iff {i : ℕ} {ϖ : B} (hϖ : Irreducible ϖ)
    {σ : ramificationGroup G B (i : ℤ)} :
    σ ∈ (ramificationGroupToUnitFiltrationGraded i hϖ).ker ↔
      (σ : G) • ϖ - ϖ ∈ maximalIdeal B ^ (i + 2) := by
  rw [MonoidHom.mem_ker, ramificationGroupToUnitFiltrationGraded_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, mem_unitFiltration_iff_mul_irreducible_mem hϖ, sub_mul, one_mul,
    mul_comm, mul_coe_uniformizerRatio]

/-- The next ramification group `G_{i+1}` lies in the kernel of the `i`-th quotient
homomorphism. -/
theorem ramificationGroup_succ_subgroupOf_le_ker (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ) :
    (ramificationGroup G B ((i : ℤ) + 1)).subgroupOf (ramificationGroup G B (i : ℤ)) ≤
      (ramificationGroupToUnitFiltrationGraded i hϖ).ker := by
  intro σ hσ
  have hσ' : (σ : G) ∈ ramificationGroup G B ((i + 1 : ℕ) : ℤ) := by
    exact_mod_cast Subgroup.mem_subgroupOf.mp hσ
  rw [mem_ker_ramificationGroupToUnitFiltrationGraded_iff hϖ]
  exact mem_ramificationGroup_natCast_iff.mp hσ' ϖ

/-- The **graded ramification homomorphism** `θ_i : G_i / G_{i+1} →* U_i / U_{i+1}`, induced by
sending `σ ∈ G_i` to the class of its uniformizer ratio `u_σ`. -/
noncomputable def ramificationGroupGradedToUnitFiltrationGraded (i : ℕ) {ϖ : B}
    (hϖ : Irreducible ϖ) :
    RamificationGroupGraded G B (i : ℤ) →* UnitFiltrationGraded B i :=
  QuotientGroup.lift _ (ramificationGroupToUnitFiltrationGraded i hϖ)
    (ramificationGroup_succ_subgroupOf_le_ker i hϖ)

/-- Evaluates `ramificationGroupGradedToUnitFiltrationGraded` on the class of `σ`. -/
@[simp]
theorem ramificationGroupGradedToUnitFiltrationGraded_mk (i : ℕ) {ϖ : B} (hϖ : Irreducible ϖ)
    (σ : ramificationGroup G B (i : ℤ)) :
    ramificationGroupGradedToUnitFiltrationGraded i hϖ (QuotientGroup.mk σ) =
      QuotientGroup.mk (uniformizerRatio i hϖ σ) :=
  (rfl)

/-- The graded ramification homomorphism `θ_i` does not depend on the choice of uniformizer. -/
theorem ramificationGroupGradedToUnitFiltrationGraded_eq_of_irreducible (i : ℕ) {ϖ ϖ' : B}
    (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    ramificationGroupGradedToUnitFiltrationGraded (G := G) i hϖ =
      ramificationGroupGradedToUnitFiltrationGraded (G := G) i hϖ' := by
  apply QuotientGroup.monoidHom_ext
  simp only [ramificationGroupGradedToUnitFiltrationGraded, QuotientGroup.lift_comp_mk']
  exact ramificationGroupToUnitFiltrationGraded_eq_of_irreducible i hϖ hϖ'

/-! ### Compatibility with the local-ring tame character and residue coordinates -/

/-- Composing `ramificationGroupToUnitFiltrationGraded 0 hϖ` with
`unitFiltrationGradedZeroEquivResidueFieldUnits` recovers `TauCeti.IsLocalRing.tameCharacter`. -/
theorem unitFiltrationGradedZeroEquivResidueFieldUnits_ramificationGroupToUnitFiltrationGraded
    {ϖ : B} (hϖ : Irreducible ϖ) (σ : ramificationGroup G B 0) :
    unitFiltrationGradedZeroEquivResidueFieldUnits B
        (ramificationGroupToUnitFiltrationGraded 0 hϖ σ) =
      TauCeti.IsLocalRing.tameCharacter G B σ := by
  ext
  rw [ramificationGroupToUnitFiltrationGraded_apply (i := 0),
    coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk]
  exact (coe_tameCharacter_of_smul_eq_mul hϖ
    (mul_coe_uniformizerRatio 0 hϖ σ).symm).symm

/-- Composing `ramificationGroupGradedToUnitFiltrationGraded 0 hϖ` with
`unitFiltrationGradedZeroEquivResidueFieldUnits` recovers
`TauCeti.IsLocalRing.tameCharacterGraded`. -/
theorem
    unitFiltrationGradedZeroEquivResidueFieldUnits_ramificationGroupGradedToUnitFiltrationGraded
    {ϖ : B} (hϖ : Irreducible ϖ) (τ : RamificationGroupGraded G B 0) :
    unitFiltrationGradedZeroEquivResidueFieldUnits B
        (ramificationGroupGradedToUnitFiltrationGraded 0 hϖ τ) =
      TauCeti.IsLocalRing.tameCharacterGraded G B τ := by
  induction τ using QuotientGroup.induction_on with
  | _ σ =>
    rw [ramificationGroupGradedToUnitFiltrationGraded_mk,
      ← ramificationGroupToUnitFiltrationGraded_apply,
      unitFiltrationGradedZeroEquivResidueFieldUnits_ramificationGroupToUnitFiltrationGraded,
      TauCeti.IsLocalRing.tameCharacterGraded_mk]

/-- Composing `ramificationGroupGradedToUnitFiltrationGraded (n + 1) hπ` with the uniformizer
coordinate `unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ` recovers
`TauCeti.IsLocalRing.ramificationGroupGradedToResidueField hπ n`. -/
theorem
unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ramificationGroupGradedToUnitFiltrationGraded
    (n : ℕ) {π : B} (hπ : Irreducible π)
    (τ : RamificationGroupGraded G B ((n : ℤ) + 1)) :
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ
        (Additive.ofMul (ramificationGroupGradedToUnitFiltrationGraded (n + 1) hπ τ)) =
      (TauCeti.IsLocalRing.ramificationGroupGradedToResidueField hπ n τ).toAdd := by
  induction τ using QuotientGroup.induction_on with
  | _ σ =>
    have hdiv : π ^ (n + 2) ∣ (σ : G) • π - π := by
      have h := mem_ramificationGroup_iff.mp σ.property π
      rwa [(by omega : ((n : ℤ) + 1 + 1).toNat = n + 2), hπ.maximalIdeal_eq,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨y, hy⟩ := hdiv
    have h1 : ((uniformizerRatio (n + 1) hπ σ : Bˣ) : B) - 1 = y * π ^ (n + 1) := by
      apply mul_right_cancel₀ hπ.ne_zero
      rw [sub_mul, one_mul, mul_comm _ π, mul_coe_uniformizerRatio, hy]
      ring
    rw [ramificationGroupGradedToUnitFiltrationGraded_mk,
      unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_eq_residue n π hπ _ y h1,
      TauCeti.IsLocalRing.ramificationGroupGradedToResidueField_mk,
      TauCeti.IsLocalRing.ramificationGroupToResidueField_apply_of_smul_sub_eq hπ hy,
      toAdd_ofAdd]

end Homomorphisms

/-! ### Separable residue extensions: kernel exactness and injectivity -/

section Separable

variable {G : Type*} [Group G] (A : Type*) [CommRing A] [IsLocalRing A]
variable {B : Type*} [CommRing B] [IsDomain B] [_root_.IsDiscreteValuationRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)]
variable [MulSemiringAction G B] [SMulCommClass G A B]

include A in
/-- For a separable residue extension, **the kernel of the `i`-th quotient homomorphism is
`G_{i+1}`**. -/
theorem ker_ramificationGroupToUnitFiltrationGraded
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)] (i : ℕ) {ϖ : B}
    (hϖ : Irreducible ϖ) :
    (ramificationGroupToUnitFiltrationGraded (G := G) i hϖ).ker =
      (ramificationGroup G B ((i : ℤ) + 1)).subgroupOf (ramificationGroup G B (i : ℤ)) := by
  refine le_antisymm (fun σ hσ ↦ ?_) (ramificationGroup_succ_subgroupOf_le_ker i hϖ)
  rw [mem_ker_ramificationGroupToUnitFiltrationGraded_iff hϖ] at hσ
  have hσ₀ : (σ : G) ∈ ramificationGroup G B 0 :=
    ramificationGroup_antitone G B (Int.natCast_nonneg i) σ.property
  rw [Subgroup.mem_subgroupOf, ← Nat.cast_succ,
    TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem A hϖ.maximalIdeal_eq hσ₀]
  exact hσ

include A in
/-- **The graded ramification homomorphisms `θ_i : G_i / G_{i+1} →* U_i / U_{i+1}` are injective**
when the residue extension is separable. -/
theorem ramificationGroupGradedToUnitFiltrationGraded_injective
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)] (i : ℕ) {ϖ : B}
    (hϖ : Irreducible ϖ) :
    Function.Injective (ramificationGroupGradedToUnitFiltrationGraded (G := G) i hϖ) :=
  (QuotientGroup.injective_lift_iff _ _ _).2
    (ker_ramificationGroupToUnitFiltrationGraded A i hϖ).symm

include A in
/-- In prime residue characteristic `p`, an element `σ ∈ G_0` lies in `G_1` as soon as a `p`-power
of its uniformizer ratio is congruent to `1` modulo `𝔪`. -/
theorem mem_ramificationGroup_one_of_pow_sub_one_mem_maximalIdeal
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)] {ϖ : B} (hϖ : Irreducible ϖ)
    {σ : G} (hσ : σ ∈ ramificationGroup G B 0) (p k : ℕ) [Fact p.Prime]
    [CharP (ResidueField B) p]
    (h : ((uniformizerRatio 0 hϖ ⟨σ, hσ⟩ : Bˣ) : B) ^ p ^ k - 1 ∈ maximalIdeal B) :
    σ ∈ ramificationGroup G B 1 := by
  set u : Bˣ := (uniformizerRatio 0 hϖ ⟨σ, hσ⟩ : Bˣ)
  have hu1 : u ∈ unitFiltration B 1 := by
    rw [← residue_eq_zero_iff, map_sub, map_pow, map_one, sub_eq_zero,
      ← mul_one (p ^ k), ExpChar.pow_prime_pow_mul_eq_one_iff p k 1, pow_one] at h
    exact mem_unitFiltration_one_iff_residue_eq_one.mpr h
  have h2 : σ • ϖ - ϖ ∈ maximalIdeal B ^ 2 := by
    rw [mem_unitFiltration_iff_mul_irreducible_mem hϖ, sub_mul, one_mul,
      mul_comm _ ϖ, mul_coe_uniformizerRatio 0 hϖ ⟨σ, hσ⟩] at hu1
    exact hu1
  exact (TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem A
    hϖ.maximalIdeal_eq hσ (n := 1)).mpr h2

section
variable (G B)
include A

/-- The tame quotient `G_0 / G_1` is commutative when the residue extension over `A` is
separable: it embeds into `UnitFiltrationGraded B 0`, a quotient of `Bˣ`. (At positive depth
`i = n + 1`, commutativity holds without `A` or DVR hypotheses via
`TauCeti.IsLocalRing.instIsMulCommutativeRamificationGroupGradedNatCastSucc`.) -/
theorem isMulCommutative_ramificationGroupGraded_zero
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)] :
    IsMulCommutative (RamificationGroupGraded G B (0 : ℤ)) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible B
  have hinj := ramificationGroupGradedToUnitFiltrationGraded_injective (G := G) A 0 hϖ
  exact IsMulCommutative.of_comm fun _ _ ↦
    hinj (by rw [map_mul, map_mul]; exact mul_comm (G := UnitFiltrationGraded B 0) _ _)

end

include A in
/-- Conjugation by an inertia element `σ ∈ G_0` acts trivially on the tame quotient `G_0 / G_1`,
when the residue extension over `A` is separable. (Not marked `@[simp]` because `A` does not
appear in the left-hand side; once `isMulCommutative_ramificationGroupGraded_zero G A B` is in
scope, `TauCeti.IsLocalRing.ramificationGroupGradedConj_self` simplifies this automatically.) -/
theorem ramificationGroupGradedConj_zero
    [Algebra.IsSeparable (ResidueField A) (ResidueField B)] (σ : ramificationGroup G B 0)
    (τ : RamificationGroupGraded G B (0 : ℤ)) :
    ramificationGroupGradedConj G B (σ : G) 0 τ = τ := by
  have := isMulCommutative_ramificationGroupGraded_zero G A B
  exact ramificationGroupGradedConj_self G B 0 σ τ

end Separable

end TauCeti.IsDiscreteValuationRing
