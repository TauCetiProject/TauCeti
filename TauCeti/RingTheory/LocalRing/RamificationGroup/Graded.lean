/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import TauCeti.RingTheory.LocalRing.Inertia

/-!
# The successive quotients of the ramification filtration of a local ring

Let a group `G` act by ring automorphisms on a local ring `S` with residue field `k`, and write
`G_i = TauCeti.IsLocalRing.ramificationGroup G S i`. This file describes the successive quotients
`G_i / G_{i+1}`, with no discrete valuation ring hypothesis, no completeness of `S`, and no
finiteness of `k`.

**Positive depth, on any local ring.** For `i ≥ 1`, an element `σ ∈ G_i` satisfies
`σ ^ m x - x ≡ m (σ x - x)` modulo `𝔪 ^ (i + 2)`, because `σ - 1` raises the `𝔪`-adic order of
`𝔪 ^ (i + 1)` by `i + 1 ≥ 2`. Hence `σ ^ p ∈ G_{i+1}` when `k` has characteristic `p`, and
`σ ∈ G_{i+1}` as soon as some power `σ ^ m` with `m` invertible in `k` is. So every `G_i / G_{i+1}`
with `i ≥ 1` is a `p`-group; every `G_i` with `i ≥ 1` is a `p`-group once the filtration vanishes
at some index, as it does when the action is faithful, `S` is Noetherian and `G_0` is finite; and
in residue characteristic zero a finite `G_i` with `i ≥ 1` is trivial once the filtration meets
in the trivial group.

**A uniformizer decides the filtration.** Suppose that `G` fixes a local subring `R`, through an
algebra `R → S` with local structure map, and that the residue extension of `S` over `R` is
separable; the invariant subalgebra of `S` is such a local subring
(`TauCeti.FixedPoints.isLocalRing_subalgebra`). If `π` generates the maximal ideal of `S`, then an
element `σ ∈ G_0` lies in `G_n` exactly when `σ π ≡ π` modulo `𝔪 ^ (n + 1)`. Every residue class
is a simple root of a polynomial over `R`, and a Taylor expansion of that polynomial transfers the
congruence from `π` to the class. Without separability this fails: an element of `G_0` can fix `π`
and still act nontrivially on `S ⧸ 𝔪 ^ 2`.

The positive-depth homomorphism `ramificationGroupToMaximalIdealGraded` and its kernel/injectivity
generalize the uniformizer-dependent residue map of
`TauCeti/FieldTheory/FunctionField/Place/Extension/RamificationGroup.lean`; maximal-ideal
propagation uses `TauCeti.IsLocalRing.mem_inertia_of_forall_mem_maximalIdeal` and
`TauCeti.IsLocalRing.smul_sub_mem_maximalIdeal_pow_succ_of_uniformizer` from
`TauCeti/RingTheory/LocalRing/Inertia.lean`; and the Sylow API (`ramificationGroupOneSylow`,
`natCard_ramificationGroup_one`,
`ramificationGroup_one_eq_bot_iff_not_dvd_natCard_ramificationGroup_zero`) generalizes
`TauCeti/NumberTheory/LocalField/UnitFiltration/RamificationGroup.lean`. The discrete valuation
ring theory (the tame character, positive-depth residue coordinates, and conjugation equivariance)
lives in `TauCeti/RingTheory/DiscreteValuationRing/RamificationGroup.lean`.

## Main definitions

* `TauCeti.IsLocalRing.ramificationGroupToMaximalIdealGraded G S n` and
  `TauCeti.IsLocalRing.ramificationGroupGradedToMaximalIdealGraded G S n`: at positive depth
  `n + 1`, the canonical homomorphisms
  `G_{n+1} →* Multiplicative (S → 𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤)` and
  `G_{n+1} / G_{n+2} →* Multiplicative (S → 𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤)`.
* `TauCeti.IsLocalRing.ramificationGroupOneSylow G S p hp`: `G_1` as a Sylow `p`-subgroup of
  `G_0`, over any Noetherian local ring with faithful action and finite `G_0` when `[G_0 : G_1]` is
  prime to `p`.

## Main results

* `TauCeti.IsLocalRing.ker_ramificationGroupToMaximalIdealGraded`,
  `TauCeti.IsLocalRing.ramificationGroupGradedToMaximalIdealGraded_injective`,
  `TauCeti.IsLocalRing.isMulCommutative_ramificationGroupGraded_of_pos`, and
  `TauCeti.IsLocalRing.instIsMulCommutativeRamificationGroupGradedNatCastAddOne`: over any
  commutative local ring, the positive-depth graded piece `G_{n+1} / G_{n+2}` embeds into
  `S → 𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤` and `G_i / G_{i+1}` is commutative for `i > 0`.
* `TauCeti.IsLocalRing.pow_mem_ramificationGroup_of_charP` and
  `TauCeti.IsLocalRing.isPGroup_ramificationGroupGraded`: in residue characteristic `p`, the
  `p`-th power of an element of `G_i` lies in `G_{i+1}` for `i ≥ 1`, so `G_i / G_{i+1}` is a
  `p`-group.
* `TauCeti.IsLocalRing.isPGroup_ramificationGroup_of_eq_bot` and
  `TauCeti.IsLocalRing.isPGroup_ramificationGroup`: the groups `G_i` with `i ≥ 1` are `p`-groups
  once the filtration vanishes at some index, in particular for a faithful action on a Noetherian
  local ring with finite `G_i`.
* `TauCeti.IsLocalRing.ramificationGroup_eq_bot_of_charZero` and
  `TauCeti.IsLocalRing.ramificationGroup_eq_bot_of_not_dvd_card_ramificationGroup_zero`:
  positive-depth vanishing over a local ring, in residue characteristic zero and when the residue
  characteristic does not divide `#G_0`.
* `TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem`: for a separable residue
  extension, membership of `σ ∈ G_0` in `G_n` is decided at a generator of the maximal ideal.
* `TauCeti.IsLocalRing.eq_ramificationGroupOneSylow`,
  `TauCeti.IsLocalRing.natCard_ramificationGroup_one`, and
  `TauCeti.IsLocalRing.ramificationGroup_one_eq_bot_iff_not_dvd_natCard_ramificationGroup_zero`:
  `G_1` is the unique Sylow `p`-subgroup of `G_0`, has order equal to the `p`-part of `#G_0`, and
  vanishes iff `p ∤ #G_0`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2, Propositions 5–7 and Corollaries.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.8.5, for the Taylor-expansion form of the uniformizer criterion.
-/

public section

open IsLocalRing

namespace TauCeti

namespace IsLocalRing

/-! ### Positive depth over a local ring -/

section Positive

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- An element of `G_n` moves every element of `𝔪 ^ (k + 1)` by an element of
`𝔪 ^ (n + k + 1)`: the operator `σ - 1` raises the `𝔪`-adic order by `n`, and by `n + 1` on `S`
itself. -/
theorem smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup {n k : ℕ} {σ : G}
    (hσ : σ ∈ ramificationGroup G S n) {y : S} (hy : y ∈ maximalIdeal S ^ (k + 1)) :
    σ • y - y ∈ maximalIdeal S ^ (n + k + 1) := by
  rw [mem_ramificationGroup_natCast_iff] at hσ
  induction k generalizing y with
  | zero => simpa using hσ y
  | succ k ih =>
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · -- `σ (a b) - a b = (σ a - a) σ b + a (σ b - b)`, with each term of order `n + k + 2`.
      have hb' : σ • b ∈ maximalIdeal S ^ 1 := by
        rw [smul_mem_maximalIdeal_pow_iff, pow_one]; exact hb
      rw [smul_mul_sub_mul]
      refine add_mem ?_ ?_
      · rw [(by omega : n + (k + 1) + 1 = (n + k + 1) + 1), pow_add]
        exact Ideal.mul_mem_mul (ih ha) hb'
      · rw [(by omega : n + (k + 1) + 1 = (k + 1) + (n + 1)), pow_add]
        exact Ideal.mul_mem_mul ha (hσ b)
    · rw [smul_add, (by ring : σ • a + σ • b - (a + b) = (σ • a - a) + (σ • b - b))]
      exact add_mem ha hb

/-- A positive integer index is a successor of a natural number. -/
private theorem exists_natCast_add_one_eq {i : ℤ} (hi : 0 < i) : ∃ n : ℕ, i = (n + 1 : ℕ) :=
  ⟨(i - 1).toNat, by omega⟩

/-- **In residue characteristic `p` the `p`-th power of an element of `G_i`, `i ≥ 1`, lies in
`G_{i+1}`.** -/
theorem pow_mem_ramificationGroup_of_charP (p : ℕ) [CharP (ResidueField S) p] {i : ℤ}
    (hi : 0 < i) {σ : G} (hσ : σ ∈ ramificationGroup G S i) :
    σ ^ p ∈ ramificationGroup G S (i + 1) := by
  obtain ⟨n, rfl⟩ := exists_natCast_add_one_eq hi
  rw [(by push_cast; ring : ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ)),
    mem_ramificationGroup_natCast_iff]
  intro x
  have hp : (p : S) ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hpd : p • (σ • x - x) ∈ maximalIdeal S ^ (n + 3) := by
    rw [nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul hp (mem_ramificationGroup_natCast_iff.mp hσ x)
  have hrem : σ ^ p • x - x - p • (σ • x - x) ∈ maximalIdeal S ^ (n + 3) :=
    TauCeti.Ideal.pow_smul_sub_sub_nsmul_mem_of_inertia
      (Ideal.mem_inertia.mpr (mem_ramificationGroup_natCast_iff.mp hσ))
      (fun _ hy ↦ Ideal.pow_le_pow_right (by omega)
        (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup hσ hy))
      p x
  simpa using add_mem hrem hpd

/-- At positive depth, `σ ∈ G_i` lies in `G_{i+1}` as soon as some power `σ ^ m` does, for an
exponent `m` that is nonzero in the residue field. -/
theorem mem_ramificationGroup_add_one_of_pow_mem {i : ℤ} (hi : 0 < i) {σ : G}
    (hσ : σ ∈ ramificationGroup G S i) {m : ℕ} (hm : (m : ResidueField S) ≠ 0)
    (hpow : σ ^ m ∈ ramificationGroup G S (i + 1)) : σ ∈ ramificationGroup G S (i + 1) := by
  obtain ⟨n, rfl⟩ := exists_natCast_add_one_eq hi
  rw [(by push_cast; ring : ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ)),
    ramificationGroup_natCast, Ideal.ramificationGroup_def] at hpow ⊢
  exact mem_inertia_of_forall_mem_of_pow_mem
    (Ideal.mem_inertia.mpr (mem_ramificationGroup_natCast_iff.mp hσ))
    (fun _ hw ↦ Ideal.pow_le_pow_right (by omega)
      (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup hσ hw))
    hm hpow

variable (G S) in
/-- At positive depth `n + 1`, sending `σ ∈ G_{n+1}` to the function
`x ↦ [σ • x - x] ∈ 𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤` is a group homomorphism into the multiplicative form of an
additive `ResidueField S`-vector space, with kernel `G_{n+2}`
(`ker_ramificationGroupToMaximalIdealGraded`). This generalizes the uniformizer-dependent residue
map of `TauCeti/FieldTheory/FunctionField/Place/Extension/RamificationGroup.lean` to an arbitrary
commutative local ring. -/
def ramificationGroupToMaximalIdealGraded (n : ℕ) :
    ramificationGroup G S ((n : ℤ) + 1) →*
      Multiplicative
        (S → ↥(maximalIdeal S ^ (n + 2)) ⧸
          (maximalIdeal S • ⊤ : Submodule S ↥(maximalIdeal S ^ (n + 2)))) :=
  MonoidHom.mk'
    (fun σ ↦ .ofAdd fun x ↦ Submodule.Quotient.mk ⟨(σ : G) • x - x,
      mem_ramificationGroup_add_one_iff.mp σ.property x⟩)
    fun σ τ ↦ by
      rw [← ofAdd_add]
      refine congrArg Multiplicative.ofAdd (funext fun x ↦ ?_)
      rw [Pi.add_apply, ← Submodule.Quotient.mk_add, Ideal.quotientSMulTop_mk_eq_mk_iff,
        ← pow_succ, Submodule.coe_add]
      have hdiff : ((σ * τ : ramificationGroup G S ((n : ℤ) + 1)) : G) • x - x -
          (((σ : G) • x - x) + ((τ : G) • x - x)) =
          (σ : G) • ((τ : G) • x - x) - ((τ : G) • x - x) := by
        rw [Subgroup.coe_mul, mul_smul, smul_sub]
        ring
      have hσ' : (σ : G) ∈ ramificationGroup G S (n + 1 : ℕ) := by exact_mod_cast σ.property
      have hτ' : (τ : G) • x - x ∈ maximalIdeal S ^ (n + 1 + 1) :=
        mem_ramificationGroup_add_one_iff.mp τ.property x
      rw [hdiff]
      exact Ideal.pow_le_pow_right (by omega)
        (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup (k := n + 1) hσ' hτ')

variable (G S) in
/-- Evaluating `ramificationGroupToMaximalIdealGraded` at `σ` and `x` yields the class of
`σ • x - x` in `𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤`. -/
@[simp]
theorem toAdd_ramificationGroupToMaximalIdealGraded_apply (n : ℕ)
    (σ : ramificationGroup G S ((n : ℤ) + 1)) (x : S) :
    Multiplicative.toAdd (ramificationGroupToMaximalIdealGraded G S n σ) x =
      Submodule.Quotient.mk ⟨(σ : G) • x - x,
        mem_ramificationGroup_add_one_iff.mp σ.property x⟩ :=
  (rfl)

variable (G S) in
/-- **The kernel of `ramificationGroupToMaximalIdealGraded` is `G_{n+2}`.** -/
theorem ker_ramificationGroupToMaximalIdealGraded (n : ℕ) :
    (ramificationGroupToMaximalIdealGraded G S n).ker =
      (ramificationGroup G S (((n : ℤ) + 1) + 1)).subgroupOf
        (ramificationGroup G S ((n : ℤ) + 1)) := by
  have hidx : ((n : ℤ) + 1) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← toAdd_eq_zero, funext_iff,
    hidx, mem_ramificationGroup_natCast_iff]
  simp only [toAdd_ramificationGroupToMaximalIdealGraded_apply, Pi.zero_apply,
    ← Submodule.Quotient.mk_zero
      (p := (maximalIdeal S • ⊤ : Submodule S ↥(maximalIdeal S ^ (n + 2)))),
    Ideal.quotientSMulTop_mk_eq_mk_iff, ← pow_succ, Submodule.coe_zero, sub_zero]

variable (G S) in
/-- The canonical positive-depth embedding
`G_{n+1} / G_{n+2} →* Multiplicative (S → 𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤)`. -/
def ramificationGroupGradedToMaximalIdealGraded (n : ℕ) :
    RamificationGroupGraded G S ((n : ℤ) + 1) →*
      Multiplicative
        (S → ↥(maximalIdeal S ^ (n + 2)) ⧸
          (maximalIdeal S • ⊤ : Submodule S ↥(maximalIdeal S ^ (n + 2)))) :=
  QuotientGroup.lift _ (ramificationGroupToMaximalIdealGraded G S n)
    (ker_ramificationGroupToMaximalIdealGraded G S n).ge

variable (G S) in
/-- Evaluating `ramificationGroupGradedToMaximalIdealGraded` on the class of `σ` agrees with
`ramificationGroupToMaximalIdealGraded`. -/
@[simp]
theorem ramificationGroupGradedToMaximalIdealGraded_mk (n : ℕ)
    (σ : ramificationGroup G S ((n : ℤ) + 1)) :
    ramificationGroupGradedToMaximalIdealGraded G S n (QuotientGroup.mk σ) =
      ramificationGroupToMaximalIdealGraded G S n σ :=
  (rfl)

variable (G S) in
/-- **The positive-depth graded homomorphism into `S → 𝔪 ^ (n + 2) ⧸ 𝔪 • ⊤` is injective**, for
every group action on a commutative local ring. -/
theorem ramificationGroupGradedToMaximalIdealGraded_injective (n : ℕ) :
    Function.Injective (ramificationGroupGradedToMaximalIdealGraded G S n) :=
  (QuotientGroup.injective_lift_iff _ _ _).2
    (ker_ramificationGroupToMaximalIdealGraded G S n).symm

/-- Every positive-depth ramification quotient `G_i / G_{i+1}` (`i > 0`) of a commutative local
ring is commutative. -/
theorem isMulCommutative_ramificationGroupGraded_of_pos {i : ℤ} (hi : 0 < i) :
    IsMulCommutative (RamificationGroupGraded G S i) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
  exact IsMulCommutative.of_comm fun a b ↦
    ramificationGroupGradedToMaximalIdealGraded_injective G S n (by rw [map_mul, map_mul, mul_comm])

/-- Every positive-depth ramification quotient `G_i / G_{i+1}` (`Fact (0 < i)`) of a commutative
local ring is commutative. -/
instance instIsMulCommutativeRamificationGroupGradedOfFactPos {G : Type*} [Group G]
    {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S] {i : ℤ} [Fact (0 < i)] :
    IsMulCommutative (RamificationGroupGraded G S i) :=
  isMulCommutative_ramificationGroupGraded_of_pos Fact.out

/-- Every positive-depth ramification quotient `G_{n+1} / G_{n+2}` of a commutative local ring is
commutative. -/
instance instIsMulCommutativeRamificationGroupGradedNatCastAddOne {G : Type*} [Group G]
    {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S] (n : ℕ) :
    IsMulCommutative (RamificationGroupGraded G S ((n : ℤ) + 1)) :=
  isMulCommutative_ramificationGroupGraded_of_pos (by omega)

/-- **In residue characteristic `p` the positive-depth graded pieces `G_i / G_{i+1}` are
`p`-groups**: every element has order dividing `p`, by
`TauCeti.IsLocalRing.pow_mem_ramificationGroup_of_charP`. -/
theorem isPGroup_ramificationGroupGraded (p : ℕ) [CharP (ResidueField S) p] {i : ℤ}
    (hi : 0 < i) : IsPGroup p (RamificationGroupGraded G S i) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H σ =>
    refine ⟨1, ?_⟩
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact pow_mem_ramificationGroup_of_charP p hi σ.property

/-- **The positive-depth ramification groups are `p`-groups** once the filtration vanishes at some
index `N`, for `p` the residue characteristic: the `p ^ k`-th power of an element of `G_i` lies in
`G_{i+k}`. -/
theorem isPGroup_ramificationGroup_of_eq_bot (p : ℕ) [CharP (ResidueField S) p] {i N : ℤ}
    (hi : 0 < i) (hN : ramificationGroup G S N = ⊥) : IsPGroup p (ramificationGroup G S i) := by
  intro σ
  have hpow : ∀ k : ℕ, (σ : G) ^ p ^ k ∈ ramificationGroup G S (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, Nat.cast_succ, ← add_assoc]
      exact pow_mem_ramificationGroup_of_charP p (by omega) ih
  refine ⟨(N - i).toNat, Subtype.ext ?_⟩
  have h := ramificationGroup_antitone G S (by omega : N ≤ i + (N - i).toNat) (hpow (N - i).toNat)
  rw [hN, Subgroup.mem_bot] at h
  simpa using h

/-- **In residue characteristic zero the positive-depth ramification groups are trivial** when
they are finite and the filtration meets in the trivial group: each positive-depth step
`G_j / G_{j+1}` is a finite group without torsion, so `G_i` lies in every `G_j`. -/
theorem ramificationGroup_eq_bot_of_charZero [CharZero (ResidueField S)] {i : ℤ} (hi : 0 < i)
    [Finite (ramificationGroup G S i)] (hbot : ⨅ j, ramificationGroup G S j = ⊥) :
    ramificationGroup G S i = ⊥ := by
  have hstep : ∀ j : ℤ, i ≤ j → ramificationGroup G S j ≤ ramificationGroup G S (j + 1) := by
    intro j hij σ hσ
    -- `σ` has finite order, since it lies in the finite group `G_i`.
    have hm : 0 < orderOf σ := by
      rw [← Subgroup.orderOf_mk σ (ramificationGroup_antitone G S hij hσ)]
      exact orderOf_pos _
    refine mem_ramificationGroup_add_one_of_pow_mem (by omega) hσ (Nat.cast_ne_zero.mpr hm.ne') ?_
    rw [pow_orderOf_eq_one]
    exact one_mem _
  have hle : ∀ k : ℕ, ramificationGroup G S i ≤ ramificationGroup G S (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hstep _ (by omega))
  refine eq_bot_iff.mpr (hbot ▸ le_iInf fun j ↦ ?_)
  exact (hle (j - i).toNat).trans (ramificationGroup_antitone G S (by omega))

section

variable (G S) [IsNoetherianRing S] [FaithfulSMul G S]

/-- **The positive-depth ramification groups are `p`-groups**, for `p` the residue characteristic,
when the action on the Noetherian local ring `S` is faithful and `G_i` is finite. In particular the
first ramification group `G_1` is a `p`-group when `G_1` is finite. -/
theorem isPGroup_ramificationGroup (p : ℕ) [CharP (ResidueField S) p] {i : ℤ} (hi : 0 < i)
    [Finite (ramificationGroup G S i)] :
    IsPGroup p (ramificationGroup G S i) := by
  obtain ⟨N, hN⟩ := exists_forall_ramificationGroup_eq_bot_of_finite G S i
  exact isPGroup_ramificationGroup_of_eq_bot p hi (hN N le_rfl)

/-- **Positive-depth vanishing in the tame case**: when `G` acts faithfully on a Noetherian local
ring `S` and the residue characteristic `p` does not divide `#G_0` (which forces `G_0` to be
finite), every positive-depth ramification group `G_i` (`i > 0`) is trivial. -/
theorem ramificationGroup_eq_bot_of_not_dvd_card_ramificationGroup_zero (p : ℕ)
    [CharP (ResidueField S) p] {i : ℤ} (hi : 0 < i)
    (hp : ¬ p ∣ Nat.card (ramificationGroup G S 0)) :
    ramificationGroup G S i = ⊥ := by
  have : Finite (ramificationGroup G S 0) := by
    by_contra hinf
    have := not_finite_iff_infinite.mp hinf
    rw [Nat.card_eq_zero_of_infinite] at hp
    exact hp (dvd_zero p)
  have hle : ramificationGroup G S i ≤ ramificationGroup G S 0 :=
    ramificationGroup_antitone G S hi.le
  have : Finite (ramificationGroup G S i) :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  rcases CharP.char_is_prime_or_zero (ResidueField S) p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    rcases (isPGroup_ramificationGroup G S p hi).card_eq_or_dvd with hcard | hpdvd
    · exact Subgroup.card_eq_one.mp hcard
    · exact (hp (hpdvd.trans (Subgroup.card_dvd_of_le hle))).elim
  · have : CharZero (ResidueField S) := CharP.charP_to_charZero (ResidueField S)
    exact ramificationGroup_eq_bot_of_charZero hi (iInf_ramificationGroup_eq_bot G S)

end

end Positive

/-! ### The uniformizer criterion for a separable residue extension -/

section Separable

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

variable (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S] [IsLocalHom (algebraMap R S)]
  [SMulCommClass G R S] [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
include R

/-- The inductive step of the uniformizer criterion: an element of `G_n` that moves a generator of
the maximal ideal by an element of `𝔪 ^ (n + 2)` lies in `G_{n+1}`. -/
private theorem mem_ramificationGroup_succ_of_smul_sub_mem {π : S}
    (hπ : maximalIdeal S = Ideal.span {π}) {n : ℕ} {σ : G} (hσ : σ ∈ ramificationGroup G S n)
    (hσπ : σ • π - π ∈ maximalIdeal S ^ (n + 2)) : σ ∈ ramificationGroup G S (n + 1 : ℕ) := by
  rw [ramificationGroup_natCast, Ideal.ramificationGroup_def]
  refine mem_inertia_of_forall_mem_maximalIdeal R ?_ fun _ hw ↦
    smul_sub_mem_maximalIdeal_pow_succ_of_uniformizer hπ hσπ
      (mem_ramificationGroup_natCast_iff.mp hσ) hw
  rw [← ramificationGroup_zero_eq_inertia]
  exact ramificationGroup_antitone G S (Int.natCast_nonneg n) hσ

/-- **The uniformizer criterion.** If the residue extension of `S` over a local ring `R` fixed by
`G` is separable and `π` generates the maximal ideal of `S`, then an element `σ` of `G_0` lies in
`G_n` exactly when `σ π ≡ π` modulo `𝔪 ^ (n + 1)`. -/
theorem mem_ramificationGroup_natCast_iff_smul_sub_mem {π : S}
    (hπ : maximalIdeal S = Ideal.span {π}) {σ : G} (hσ : σ ∈ ramificationGroup G S 0) {n : ℕ} :
    σ ∈ ramificationGroup G S n ↔ σ • π - π ∈ maximalIdeal S ^ (n + 1) := by
  refine ⟨fun h ↦ mem_ramificationGroup_natCast_iff.mp h π, fun h ↦ ?_⟩
  induction n with
  | zero => simpa using hσ
  | succ n ih =>
    exact mem_ramificationGroup_succ_of_smul_sub_mem R hπ
      (ih (Ideal.pow_le_pow_right (by omega) h)) h

end Separable

/-! ### Wild inertia as the Sylow subgroup of inertia -/

section Sylow

variable (G : Type*) [Group G] (S : Type*) [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [MulSemiringAction G S] [FaithfulSMul G S] [Finite (ramificationGroup G S 0)]

/-- **Wild inertia `G_1` as a Sylow `p`-subgroup of inertia `G_0`**, for a faithful action on a
Noetherian local ring `S` with finite `G_0` in prime residue characteristic `p` whenever the index
`[G_0 : G_1]` is prime to `p`. -/
noncomputable def ramificationGroupOneSylow (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p]
    (hp : ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index) :
    Sylow p (ramificationGroup G S 0) :=
  have : Finite (ramificationGroup G S 1) :=
    finite_ramificationGroup_of_le (by omega : (0 : ℤ) ≤ 1)
  ((isPGroup_ramificationGroup G S p (i := 1) one_pos).comap_subtype).toSylow hp

variable {G S}

/-- The subgroup underlying `ramificationGroupOneSylow` is `G_1` viewed inside `G_0`. -/
@[simp]
theorem ramificationGroupOneSylow_coe (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p]
    (hp : ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index) :
    (ramificationGroupOneSylow G S p hp : Subgroup (ramificationGroup G S 0)) =
      (ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0) :=
  (rfl)

/-- The wild inertia Sylow subgroup is normal in `G_0`. -/
theorem normal_ramificationGroupOneSylow (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p]
    (hp : ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index) :
    (ramificationGroupOneSylow G S p hp : Subgroup (ramificationGroup G S 0)).Normal := by
  rw [ramificationGroupOneSylow_coe]
  infer_instance

/-- **`G_1` is the only Sylow `p`-subgroup of `G_0`**: the Sylow subgroup
`TauCeti.IsLocalRing.ramificationGroupOneSylow` is normal. -/
theorem eq_ramificationGroupOneSylow (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p]
    (hp : ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index)
    (Q : Sylow p (ramificationGroup G S 0)) : Q = ramificationGroupOneSylow G S p hp := by
  let _ : Unique (Sylow p (ramificationGroup G S 0)) :=
    Sylow.unique_of_normal _ (normal_ramificationGroupOneSylow p hp)
  exact Subsingleton.elim _ _

/-- The order of wild inertia `G_1` is the `p`-part of the order of inertia `G_0`, for a faithful
action on a Noetherian local ring `S` with finite `G_0` in prime residue characteristic `p` when
`[G_0 : G_1]` is prime to `p`. -/
theorem natCard_ramificationGroup_one (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p]
    (hp : ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index) :
    Nat.card (ramificationGroup G S 1) =
      p ^ (Nat.card (ramificationGroup G S 0)).factorization p := by
  rw [← Sylow.card_eq_multiplicity (ramificationGroupOneSylow G S p hp)]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (ramificationGroup_antitone G S (by omega : (0 : ℤ) ≤ 1))).toEquiv.symm

/-- **Wild inertia is trivial if and only if `p` does not divide `#G_0`**, for a faithful action
on a Noetherian local ring `S` with finite `G_0` in prime residue characteristic `p` when
`[G_0 : G_1]` is prime to `p`. -/
theorem ramificationGroup_one_eq_bot_iff_not_dvd_natCard_ramificationGroup_zero (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField S) p]
    (hp : ¬ p ∣ ((ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0)).index) :
    ramificationGroup G S 1 = ⊥ ↔ ¬ p ∣ Nat.card (ramificationGroup G S 0) := by
  have hp' : p.Prime := Fact.out
  rw [← Subgroup.card_eq_one, natCard_ramificationGroup_one p hp,
    pow_eq_one_iff_right hp'.ne_one, Nat.factorization_eq_zero_iff]
  simp only [hp', not_true_eq_false, false_or, Nat.card_pos.ne', or_false]

end Sylow

end IsLocalRing

end TauCeti
