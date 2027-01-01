/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.LocalRing.FixedPoints.ResidueField
import TauCeti.RingTheory.LocalRing.Monogenic

/-!
# The successive quotients of the ramification filtration of a local ring

Let a group `G` act by ring automorphisms on a local ring `S` with residue field `k`, and write
`G_i = TauCeti.IsLocalRing.ramificationGroup G S i`. This file describes the successive quotients
`G_i / G_{i+1}`, with no completeness of `S` and no finiteness of `k`.

**Positive depth, on any local ring.** For `i ≥ 1`, an element `σ ∈ G_i` satisfies
`σ ^ m x - x ≡ m (σ x - x)` modulo `𝔪 ^ (i + 2)`, because `σ - 1` raises the `𝔪`-adic order on
`𝔪 ^ (i + 1)` by at least `i` (hence into `𝔪 ^ (i + 2)` since `i ≥ 1`). Moreover
`[G_i, G_i] ≤ G_{i+1}`, so `G_i / G_{i+1}` is abelian;
`σ ^ p ∈ G_{i+1}` when `k` has characteristic `p`, so `G_i / G_{i+1}` has exponent dividing `p`
and is a `p`-group; and `σ ∈ G_{i+1}` as soon as some power `σ ^ m` with `m` invertible in `k`
is, so in residue characteristic zero `G_i / G_{i+1}` is torsion-free. Hence every `G_i` with
`i ≥ 1` is a `p`-group once the filtration vanishes at some index, as it does when the action is
faithful, `S` is Noetherian and `G_0` is finite; and in residue characteristic zero a finite `G_i`
with `i ≥ 1` is trivial once the filtration meets in the trivial group.

**A uniformizer decides the filtration.** Suppose that `G_0` fixes a local subring `R`, through an
algebra `R → S` with local structure map, and that the residue extension of `S` over `R` is
separable; the invariant subalgebra of `S` is such a local subring
(`TauCeti.FixedPoints.isLocalRing_subalgebra`). If `π` generates the
maximal ideal of `S`, then an element `σ ∈ G_0` lies in `G_n` exactly when `σ π ≡ π` modulo
`𝔪 ^ (n + 1)`, and over a discrete valuation ring its lower index is `v (σ π - π)`. Every residue
class is a simple root of a polynomial over `R`, and a Taylor expansion of that polynomial
transfers the congruence from `π` to the class. Without separability this fails: an element of
`G_0` can fix `π` and still act nontrivially on `S ⧸ 𝔪 ^ 2`.

**The graded embeddings over a discrete valuation ring.** Writing `σ π = π c_σ`, the residue of
`c_σ` is the **tame character** `G_0 →* kˣ`, which does not depend on the uniformizer. Writing
`σ π - π = π ^ (n + 2) c_σ` for `σ ∈ G_{n+1}`, the residue of `c_σ` gives a homomorphism
`G_{n+1} →* Multiplicative k`, which depends on `π`. Their kernels contain `G_1` and `G_{n+2}`,
with equality for a separable residue extension, so they induce embeddings `G_0 / G_1 → kˣ` and
`G_{n+1} / G_{n+2} → k`. Consequently a finite `G_0 / G_1` is cyclic (and of order prime to `p`
when the residue characteristic `p` is positive; in general `p ∤ [G_0 : G_1]`), `G_0` is cyclic
when `G_0` is finite, the residue extension over a local base fixed by `G_0` is separable, and
`G_1 = ⊥`, and for a faithful action with finite `G_0`, a separable residue extension over the
fixed local base, and residue characteristic `p`, the group `G_1` is the unique Sylow `p`-subgroup
of `G_0`. In residue characteristic zero, if `G_0` is finite, the kernel of the tame character is
already `G_1` without separability, so `G_0 / G_1` embeds into `kˣ`, and if the action is also
faithful then `G_0` is cyclic.

## Main definitions

* `TauCeti.IsLocalRing.tameCharacter G S`: the tame character `G_0 →* kˣ`, and
  `TauCeti.IsLocalRing.tameCharacterGraded G S`: its factorization through `G_0 / G_1`.
* `TauCeti.IsLocalRing.ramificationGroupToResidueField hπ n`: the homomorphism
  `G_{n+1} →* Multiplicative k` in the coordinate of the uniformizer `π`, and
  `TauCeti.IsLocalRing.ramificationGroupGradedToResidueField hπ n`: its factorization through
  `G_{n+1} / G_{n+2}`.
* `TauCeti.IsLocalRing.ramificationGroupOneSylow G S R p`: `G_1` as a Sylow `p`-subgroup of `G_0`.

## Main results

* `TauCeti.smul_pow_sub_sub_nsmul_mem`: for a monoid acting on a ring, if `σ - 1` maps the ring
  into an ideal `I` and `I` into an ideal `J`, then `σ ^ m x - x ≡ m (σ x - x)` modulo `J`.
* `TauCeti.IsLocalRing.commutator_ramificationGroup_le` and
  `TauCeti.IsLocalRing.isMulCommutative_ramificationGroupGraded`: for `i ≥ 1`,
  `[G_i, G_i] ≤ G_{i+1}`, so the graded piece `G_i / G_{i+1}` is commutative.
* `TauCeti.IsLocalRing.pow_mem_ramificationGroup_of_charP`,
  `TauCeti.IsLocalRing.ramificationGroupGraded_pow_eq_one_of_charP`, and
  `TauCeti.IsLocalRing.isPGroup_ramificationGroupGraded`: in residue characteristic `p`, the
  `p`-th power of an element of `G_i` lies in `G_{i+1}` for `i ≥ 1`, so `G_i / G_{i+1}` has
  exponent dividing `p` and is a `p`-group.
* `TauCeti.IsLocalRing.isMulTorsionFree_ramificationGroupGraded`: in residue characteristic zero,
  each positive-depth graded piece `G_i / G_{i+1}` (`i ≥ 1`) is torsion-free.
* `TauCeti.IsLocalRing.isPGroup_ramificationGroup_of_eq_bot` and
  `TauCeti.IsLocalRing.isPGroup_ramificationGroup`: the groups `G_i` with `i ≥ 1` are `p`-groups
  once the filtration vanishes at some index, in particular for a faithful action on a Noetherian
  local ring with finite `G_0`.
* `TauCeti.IsLocalRing.mem_ker_toRingAut_of_mem_ramificationGroup_one_of_pow_eq_one`: over a
  Noetherian local ring, an element of `G_1` killed by a power nonzero in the residue field acts
  trivially on `S`.
* `TauCeti.IsLocalRing.ramificationGroup_eq_bot_of_charZero` and
  `TauCeti.IsLocalRing.ramificationGroup_one_eq_bot_of_charZero`: in residue characteristic zero,
  a finite `G_i` (`i > 0`) is trivial if the filtration has trivial intersection, and in particular
  `G_1 = ⊥` when the action on a Noetherian local ring is faithful and `G_1` is finite.
* `TauCeti.IsLocalRing.ramificationGroup_eq_bot_of_not_dvd_card_ramificationGroup_zero`: for a
  faithful action on a Noetherian local ring, every positive-depth `G_i` (`i > 0`) is trivial when
  the residue characteristic does not divide `#G_0`.
* `TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem`: for a separable residue
  extension, membership of `σ ∈ G_0` in `G_n` is decided at a generator of the maximal ideal, and
  `TauCeti.IsLocalRing.lowerIndex_eq_addVal_smul_sub` computes the lower index there.
* `TauCeti.IsLocalRing.coe_tameCharacter_of_smul_eq_mul`: the tame character computed at any
  uniformizer.
* `TauCeti.IsLocalRing.toAdd_ramificationGroupToResidueField_of_mul_eq`: for `π' = π a`, the
  positive-depth coordinate at `π` is the coordinate at `π'` multiplied by the `(n + 1)`-st power
  of the residue of `a`.
* `TauCeti.IsLocalRing.ker_tameCharacter` and `TauCeti.IsLocalRing.tameCharacterGraded_injective`,
  `TauCeti.IsLocalRing.ker_ramificationGroupToResidueField` and
  `TauCeti.IsLocalRing.ramificationGroupGradedToResidueField_injective`: for a separable residue
  extension, the kernels are `G_1` and `G_{n+2}`, and the graded maps are injective.
* `TauCeti.IsLocalRing.tameCharacter_injective_iff` and
  `TauCeti.IsLocalRing.isCyclic_ramificationGroup_zero_of_ramificationGroup_one_eq_bot`: over a
  discrete valuation ring with a separable residue extension over a local base `R` fixed by `G_0`,
  `tameCharacter` is injective if and only if `G_1 = ⊥`, and when `G_0` is also finite and
  `G_1 = ⊥`, `G_0` is cyclic.
* `TauCeti.IsLocalRing.isCyclic_ramificationGroupGraded_zero`,
  `TauCeti.IsLocalRing.card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one`, and
  `TauCeti.IsLocalRing.not_dvd_index_ramificationGroup_one`: a finite `G_0 / G_1` is cyclic,
  divides `#k - 1`, and is of order prime to a positive residue characteristic `p` (with
  `¬ p ∣ [G_0 : G_1]` in all characteristics).
* `TauCeti.IsLocalRing.mem_ramificationGroup_one_of_tameCharacter_eq_one_of_pow_mem`: an element
  of the kernel of the tame character lies in `G_1` as soon as a power of it with exponent nonzero
  in the residue field does, without separability.
* `TauCeti.IsLocalRing.coe_tameCharacter_eq_neg_one_of_sq_eq_one`: for a faithful action, an
  involution in `G_0` has tame character `-1`.
* `TauCeti.IsLocalRing.ker_tameCharacter_of_charZero`,
  `TauCeti.IsLocalRing.tameCharacterGraded_injective_of_charZero`,
  `TauCeti.IsLocalRing.tameCharacter_injective_of_charZero`, and
  `TauCeti.IsLocalRing.isCyclic_ramificationGroup_zero_of_charZero`: over a discrete valuation ring
  in residue characteristic zero with finite inertia `G_0` (and without separability hypotheses),
  `ker tameCharacter = G_1` and `tameCharacterGraded` is injective, and when the action is also
  faithful, `tameCharacter` is injective and `G_0` is cyclic.
* `TauCeti.IsLocalRing.eq_ramificationGroupOneSylow`,
  `TauCeti.IsLocalRing.natCard_ramificationGroup_one`, and
  `TauCeti.IsLocalRing.ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero`:
  for a separable residue extension over a fixed local base (with faithful action, finite `G_0`,
  and residue characteristic `p`), `G_1` is the only Sylow `p`-subgroup of `G_0`, of order the
  `p`-part of `#G_0`, and is trivial exactly when `p ∤ #G_0`.
* `ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero_of_finite_residueField`
  (in `TauCeti.IsLocalRing`): the same criterion `G_1 = ⊥ ↔ ¬ p ∣ #G_0` for a separable residue
  extension over a fixed local base without assuming `G_0` is finite, under
  `[Finite (ResidueField S)]`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2, Propositions 5 to 7 and the
  corollaries of Proposition 7.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France **89** (1961), 105–154, §3.1, Proposition 1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.8.5, for the Taylor-expansion form of the uniformizer criterion.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti

/-! ### The first-order expansion of powers of a ring automorphism -/

section FirstOrder

variable {G : Type*} [Monoid G] {S : Type*} [Ring S] [MulSemiringAction G S]

/-- If `σ - 1` maps `S` into an ideal `I` and `I` into an ideal `J`, then the powers of `σ` act to
first order like multiples of `σ`: `σ ^ m x - x ≡ m (σ x - x)` modulo `J`. -/
theorem smul_pow_sub_sub_nsmul_mem {I J : Ideal S} {σ : G}
    (hI : ∀ x : S, σ • x - x ∈ I) (hJ : ∀ y ∈ I, σ • y - y ∈ J) (m : ℕ) (x : S) :
    σ ^ m • x - x - m • (σ • x - x) ∈ J := by
  -- Every power of `σ` moves `x` by an element of `I`.
  have hy (k : ℕ) : σ ^ k • x - x ∈ I := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ← sub_add_sub_cancel _ (σ ^ k • x)]
      exact add_mem (hI _) ih
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : σ ^ (m + 1) • x - x - (m + 1) • (σ • x - x) =
        (σ ^ m • x - x - m • (σ • x - x)) + (σ • (σ ^ m • x - x) - (σ ^ m • x - x)) := by
      simp only [pow_succ', mul_smul, smul_sub, add_nsmul, one_nsmul]
      abel
    rw [hsplit]
    exact add_mem ih (hJ _ (hy m))

end FirstOrder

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
      rw [smul_mul',
        (by ring : σ • a * σ • b - a * b = (σ • a - a) * σ • b + a * (σ • b - b))]
      refine add_mem ?_ ?_
      · rw [(by omega : n + (k + 1) + 1 = (n + k + 1) + 1), pow_add]
        exact Ideal.mul_mem_mul (ih ha) hb'
      · rw [(by omega : n + (k + 1) + 1 = (k + 1) + (n + 1)), pow_add]
        exact Ideal.mul_mem_mul ha (hσ b)
    · rw [smul_add, (by ring : σ • a + σ • b - (a + b) = (σ • a - a) + (σ • b - b))]
      exact add_mem ha hb

/-- At positive depth the powers of `σ ∈ G_{n+1}` act to first order like multiples of `σ`:
`σ ^ m x - x ≡ m (σ x - x)` modulo `𝔪 ^ (n + 3)`. -/
private theorem smul_pow_sub_sub_nsmul_mem_maximalIdeal_pow {n : ℕ} {σ : G}
    (hσ : σ ∈ ramificationGroup G S (n + 1 : ℕ)) (m : ℕ) (x : S) :
    σ ^ m • x - x - m • (σ • x - x) ∈ maximalIdeal S ^ (n + 3) :=
  smul_pow_sub_sub_nsmul_mem (mem_ramificationGroup_natCast_iff.mp hσ)
    (fun _ hy ↦ Ideal.pow_le_pow_right (by omega)
      (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup hσ hy)) m x

/-- A positive integer index is a successor of a natural number. -/
private theorem exists_natCast_add_one_eq {i : ℤ} (hi : 0 < i) : ∃ n : ℕ, i = (n + 1 : ℕ) :=
  ⟨(i - 1).toNat, by omega⟩

/-- **At positive depth the commutator of `G_i` lies in `G_{i+1}`.** For `i > 0`,
`⁅G_i, G_i⁆ ≤ G_{i+1}`. -/
theorem commutator_ramificationGroup_le {i : ℤ} (hi : 0 < i) :
    ⁅ramificationGroup G S i, ramificationGroup G S i⁆ ≤ ramificationGroup G S (i + 1) := by
  obtain ⟨n, rfl⟩ := exists_natCast_add_one_eq hi
  rw [Subgroup.commutator_le]
  intro σ hσ τ hτ
  rw [(by push_cast; ring : ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ)),
    mem_ramificationGroup_natCast_iff]
  intro x
  let y : S := (σ⁻¹ * τ⁻¹) • x
  have hσy : σ • y - y ∈ maximalIdeal S ^ (n + 1 + 1) :=
    mem_ramificationGroup_natCast_iff.mp hσ y
  have hτy : τ • y - y ∈ maximalIdeal S ^ (n + 1 + 1) :=
    mem_ramificationGroup_natCast_iff.mp hτ y
  have h1 := Ideal.pow_le_pow_right (by omega : n + 3 ≤ n + 1 + (n + 1) + 1)
    (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup hσ hτy)
  have h2 := Ideal.pow_le_pow_right (by omega : n + 3 ≤ n + 1 + (n + 1) + 1)
    (smul_sub_mem_maximalIdeal_pow_of_mem_ramificationGroup hτ hσy)
  have hsplit : (σ * τ * σ⁻¹ * τ⁻¹) • x - x =
      (σ • (τ • y - y) - (τ • y - y)) - (τ • (σ • y - y) - (σ • y - y)) := by
    have hxy₁ : (σ * τ * σ⁻¹ * τ⁻¹) • x = σ • (τ • y) := by
      simp only [y, mul_smul]
    have hxy₂ : τ • (σ • y) = x := by
      simp only [y, ← mul_smul]
      group
      rw [one_smul]
    rw [hxy₁, ← hxy₂]
    simp only [smul_sub]
    abel
  rw [commutatorElement_def, hsplit]
  exact sub_mem h1 h2

/-- **At positive depth the graded piece `G_i / G_{i+1}` is commutative.** -/
theorem isMulCommutative_ramificationGroupGraded {i : ℤ} (hi : 0 < i) :
    IsMulCommutative (RamificationGroupGraded G S i) := by
  refine Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr ?_
  rw [commutator_def, Subgroup.commutator_le]
  intro σ _ τ _
  exact Subgroup.mem_subgroupOf.mpr
    (Subgroup.commutator_le.mp (commutator_ramificationGroup_le hi) _ σ.property _ τ.property)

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
  simpa using add_mem (smul_pow_sub_sub_nsmul_mem_maximalIdeal_pow hσ p x) hpd

/-- At positive depth, `σ ∈ G_i` lies in `G_{i+1}` as soon as some power `σ ^ m` does, for an
exponent `m` that is nonzero in the residue field. -/
theorem mem_ramificationGroup_add_one_of_pow_mem {i : ℤ} (hi : 0 < i) {σ : G}
    (hσ : σ ∈ ramificationGroup G S i) {m : ℕ} (hm : (m : ResidueField S) ≠ 0)
    (hpow : σ ^ m ∈ ramificationGroup G S (i + 1)) : σ ∈ ramificationGroup G S (i + 1) := by
  obtain ⟨n, rfl⟩ := exists_natCast_add_one_eq hi
  rw [(by push_cast; ring : ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ)),
    mem_ramificationGroup_natCast_iff] at hpow ⊢
  intro x
  have hu : IsUnit (m : S) := by
    rwa [← residue_ne_zero_iff_isUnit, map_natCast]
  refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
  rw [← nsmul_eq_mul]
  simpa using sub_mem (hpow x) (smul_pow_sub_sub_nsmul_mem_maximalIdeal_pow hσ m x)

/-- **In residue characteristic `p` every element of a positive-depth graded piece `G_i / G_{i+1}`
satisfies `x ^ p = 1`**, by `TauCeti.IsLocalRing.pow_mem_ramificationGroup_of_charP`. -/
theorem ramificationGroupGraded_pow_eq_one_of_charP (p : ℕ) [CharP (ResidueField S) p] {i : ℤ}
    (hi : 0 < i) (x : RamificationGroupGraded G S i) : x ^ p = 1 := by
  induction x using QuotientGroup.induction_on with
  | H σ =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact pow_mem_ramificationGroup_of_charP p hi σ.property

/-- **In residue characteristic `p` the positive-depth graded pieces `G_i / G_{i+1}` are
`p`-groups**: every element has order dividing `p`, by
`TauCeti.IsLocalRing.ramificationGroupGraded_pow_eq_one_of_charP`. -/
theorem isPGroup_ramificationGroupGraded (p : ℕ) [CharP (ResidueField S) p] {i : ℤ}
    (hi : 0 < i) : IsPGroup p (RamificationGroupGraded G S i) :=
  fun g ↦ ⟨1, by rw [pow_one]; exact ramificationGroupGraded_pow_eq_one_of_charP p hi g⟩

/-- **In residue characteristic zero the positive-depth graded pieces `G_i / G_{i+1}` are
torsion-free.** -/
theorem isMulTorsionFree_ramificationGroupGraded [CharZero (ResidueField S)] {i : ℤ}
    (hi : 0 < i) : IsMulTorsionFree (RamificationGroupGraded G S i) := by
  refine .of_not_isOfFinOrder fun x hne hx ↦ hne ?_
  induction x using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨m, hmpos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow] at hpow
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact mem_ramificationGroup_add_one_of_pow_mem hi σ.property (Nat.cast_ne_zero.mpr hmpos.ne')
      hpow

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

/-- An element of `G_i` (`0 < i`) whose `m`-th power is `1`, for an `m` nonzero in the residue
field, lies in every ramification group `G_j`. -/
private theorem mem_iInf_ramificationGroup_of_pow_eq_one {i : ℤ} (hi : 0 < i) {σ : G}
    (hσ : σ ∈ ramificationGroup G S i) {m : ℕ} (hm : (m : ResidueField S) ≠ 0)
    (hpow : σ ^ m = 1) : σ ∈ ⨅ j, ramificationGroup G S j := by
  have hstep : ∀ k : ℕ, σ ∈ ramificationGroup G S (i + k) := by
    intro k
    induction k with
    | zero => simpa using hσ
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact mem_ramificationGroup_add_one_of_pow_mem (by omega) ih hm (hpow ▸ one_mem _)
  rw [Subgroup.mem_iInf]
  intro j
  exact ramificationGroup_antitone G S (by omega : j ≤ i + (j - i).toNat) (hstep (j - i).toNat)

/-- **In residue characteristic zero a finite positive-depth ramification group is trivial** if
the filtration has trivial intersection: a finite `G_i` with `i > 0` lies in every `G_j`. -/
theorem ramificationGroup_eq_bot_of_charZero [CharZero (ResidueField S)] {i : ℤ} (hi : 0 < i)
    [Finite (ramificationGroup G S i)] (hbot : ⨅ j, ramificationGroup G S j = ⊥) :
    ramificationGroup G S i = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  have hm : 0 < orderOf σ := by
    rw [← Subgroup.orderOf_mk σ hσ]
    exact orderOf_pos _
  rw [← hbot]
  exact mem_iInf_ramificationGroup_of_pow_eq_one hi hσ (Nat.cast_ne_zero.mpr hm.ne')
    (pow_orderOf_eq_one σ)

section

variable (G S) [IsNoetherianRing S] [FaithfulSMul G S]

/-- **The positive-depth ramification groups are `p`-groups**, for `p` the residue characteristic,
when the action on the Noetherian local ring `S` is faithful and `G_0` is finite. In particular the
first ramification group `G_1` is a `p`-group. -/
theorem isPGroup_ramificationGroup (p : ℕ) [CharP (ResidueField S) p]
    [Finite (ramificationGroup G S 0)] {i : ℤ} (hi : 0 < i) :
    IsPGroup p (ramificationGroup G S i) := by
  obtain ⟨N, hN⟩ := exists_forall_ramificationGroup_eq_bot G S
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
  have : Finite (ramificationGroup G S i) := finite_ramificationGroup_of_le G S hi.le
  rcases CharP.char_is_prime_or_zero (ResidueField S) p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    rcases (isPGroup_ramificationGroup G S p hi).card_eq_or_dvd with hcard | hpdvd
    · exact Subgroup.card_eq_one.mp hcard
    · exact (hp (hpdvd.trans (Subgroup.card_dvd_of_le (ramificationGroup_antitone G S hi.le)))).elim
  · have : CharZero (ResidueField S) := CharP.charP_to_charZero (ResidueField S)
    exact ramificationGroup_eq_bot_of_charZero hi (iInf_ramificationGroup_eq_bot G S)

end

end Positive

section HigherRamification

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- Over a Noetherian local ring, every element of `G_1` whose order is nonzero in
`ResidueField S` acts trivially on `S`. -/
theorem mem_ker_toRingAut_of_mem_ramificationGroup_one_of_pow_eq_one
    [IsNoetherianRing S] {σ : G} (hσ : σ ∈ ramificationGroup G S 1) {m : ℕ}
    (hm : (m : ResidueField S) ≠ 0) (hpow : σ ^ m = 1) :
    σ ∈ MonoidHom.ker (MulSemiringAction.toRingAut G S) := by
  rw [← iInf_ramificationGroup_eq_ker]
  exact mem_iInf_ramificationGroup_of_pow_eq_one zero_lt_one hσ hm hpow

variable (G S) in
/-- Over a Noetherian local ring with residue field of characteristic zero, faithful action, and
finite wild inertia group `G_1`, the wild inertia group `G_1` is trivial. -/
@[simp]
theorem ramificationGroup_one_eq_bot_of_charZero
    [IsNoetherianRing S] [FaithfulSMul G S] [CharZero (ResidueField S)]
    [Finite (ramificationGroup G S 1)] :
    ramificationGroup G S 1 = ⊥ :=
  ramificationGroup_eq_bot_of_charZero zero_lt_one (iInf_ramificationGroup_eq_bot G S)

end HigherRamification

/-! ### The uniformizer criterion for a separable residue extension -/

section Separable

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]
variable (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S] [IsLocalHom (algebraMap R S)]
  [SMulCommClass G R S] [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
include R

/-- The inductive step of the uniformizer criterion: an element of `G_n` that moves a generator of
the maximal ideal by an element of `𝔪 ^ (n + 2)` lies in `G_{n+1}`. The residue class of `x` is a
simple root of the reduction of some `g : R[X]`; Taylor expansion of `g` at `x` reads
`σ (g x) - g x ≡ g' x (σ x - x)` modulo `𝔪 ^ (n + 2)`, and `g x` is a multiple of the generator. -/
private theorem mem_ramificationGroup_succ_of_smul_sub_mem {π : S}
    (hπ : maximalIdeal S = Ideal.span {π}) {n : ℕ} {σ : G} (hσ : σ ∈ ramificationGroup G S n)
    (hσπ : σ • π - π ∈ maximalIdeal S ^ (n + 2)) : σ ∈ ramificationGroup G S (n + 1 : ℕ) := by
  rw [mem_ramificationGroup_natCast_iff] at hσ ⊢
  intro x
  obtain ⟨g, hval, hder⟩ := exists_aeval_mem_maximalIdeal_isUnit_aeval_derivative (R := R) x
  -- Taylor expansion of `g` at `x` in the direction `d = σ x - x`.
  obtain ⟨c, hc⟩ := Polynomial.binom_expansion (g.map (algebraMap R S)) x (σ • x - x)
  rw [add_sub_cancel, derivative_map] at hc
  simp only [eval_map, ← aeval_def, aeval_smul] at hc
  -- The left side `σ (g x) - g x` lies in `𝔪 ^ (n + 2)`, since `g x` is a multiple of `π`.
  obtain ⟨y, hy⟩ : π ∣ aeval x g := Ideal.mem_span_singleton.mp (hπ ▸ hval)
  have h₁ : σ • aeval x g - aeval x g ∈ maximalIdeal S ^ (n + 2) := by
    rw [hy, smul_mul',
      (by ring : σ • π * σ • y - π * y = (σ • π - π) * σ • y + π * (σ • y - y))]
    refine add_mem (Ideal.mul_mem_right _ _ hσπ) ?_
    rw [pow_succ']
    exact Ideal.mul_mem_mul (hπ ▸ Ideal.mem_span_singleton_self π) (hσ y)
  have h₂ : c * (σ • x - x) ^ 2 ∈ maximalIdeal S ^ (n + 2) := by
    refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega : n + 2 ≤ (n + 1) * 2) ?_)
    rw [pow_mul]
    exact Ideal.pow_mem_pow (hσ x) 2
  refine (Ideal.unit_mul_mem_iff_mem _ hder).mp ?_
  rw [(by rw [hc]; ring : aeval x (derivative g) * (σ • x - x) =
    (σ • aeval x g - aeval x g) - c * (σ • x - x) ^ 2)]
  exact sub_mem h₁ h₂

end Separable

/-- **The uniformizer criterion.** If the residue extension of `S` over a local ring `R` fixed by
`G_0` is separable and `π` generates the maximal ideal of `S`, then an element `σ` of `G_0` lies
in `G_n` exactly when `σ π ≡ π` modulo `𝔪 ^ (n + 1)`. -/
theorem mem_ramificationGroup_natCast_iff_smul_sub_mem {G : Type*} [Group G] {S : Type*}
    [CommRing S] [IsLocalRing S] [MulSemiringAction G S] (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S}
    (hπ : maximalIdeal S = Ideal.span {π}) {σ : G} (hσ : σ ∈ ramificationGroup G S 0) {n : ℕ} :
    σ ∈ ramificationGroup G S n ↔ σ • π - π ∈ maximalIdeal S ^ (n + 1) := by
  refine ⟨fun h ↦ mem_ramificationGroup_natCast_iff.mp h π, fun h ↦ ?_⟩
  have hσ₀ : (⟨σ, hσ⟩ : ramificationGroup G S 0) ∈
      ramificationGroup (ramificationGroup G S 0) S n := by
    induction n with
    | zero => rw [← subgroupOf_ramificationGroup]; exact hσ
    | succ n ih =>
      exact mem_ramificationGroup_succ_of_smul_sub_mem R hπ
        (ih (Ideal.pow_le_pow_right (by omega) h)) h
  rwa [← subgroupOf_ramificationGroup, Subgroup.mem_subgroupOf] at hσ₀

section DiscreteValuationRing

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [MulSemiringAction G S]

/-! ### The lower index at a uniformizer -/

/-- For a separable residue extension, the lower index of an element of `G_0` acting on a discrete
valuation ring is read at a uniformizer: `i_G(σ) = v (σ π - π)`. -/
theorem lowerIndex_eq_addVal_smul_sub (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S} (hπ : Irreducible π) {σ : G}
    (hσ : σ ∈ ramificationGroup G S 0) :
    lowerIndex S σ = IsDiscreteValuationRing.addVal S (σ • π - π) := by
  refine (lowerIndex_le_addVal σ π).antisymm (ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_)
  rw [natCast_le_lowerIndex_iff_mem_ramificationGroup]
  cases m with
  | zero => simp [ramificationGroup_eq_top_of_le_neg_one]
  | succ m =>
    rw [← TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal] at hm
    simpa [add_sub_cancel_right] using
      (mem_ramificationGroup_natCast_iff_smul_sub_mem R hπ.maximalIdeal_eq hσ).mpr hm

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
over a local ring `R` fixed by `G_0` is separable. -/
theorem ker_tameCharacter (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    (tameCharacter G S).ker = (ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0) := by
  refine le_antisymm (fun σ hσ ↦ ?_) ramificationGroup_one_subgroupOf_le_ker_tameCharacter
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  rw [MonoidHom.mem_ker, tameCharacter_eq_one_iff_smul_sub_mem hπ] at hσ
  rw [Subgroup.mem_subgroupOf]
  exact_mod_cast (mem_ramificationGroup_natCast_iff_smul_sub_mem R hπ.maximalIdeal_eq σ.property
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

/-- For a separable residue extension over a local base `R` fixed by `G_0`, the tame character
embeds `G_0 / G_1` into `kˣ`. -/
theorem tameCharacterGraded_injective (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    Function.Injective (tameCharacterGraded G S) := by
  rw [tameCharacterGraded, QuotientGroup.injective_lift_iff, zero_add]
  exact (ker_tameCharacter R).symm

/-- **The tame quotient is cyclic**: a finite `G_0 / G_1` embeds into the multiplicative group of
the residue field when the residue extension over a local base `R` fixed by `G_0` is separable. -/
theorem isCyclic_ramificationGroupGraded_zero (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    [Finite (RamificationGroupGraded G S 0)] :
    IsCyclic (RamificationGroupGraded G S 0) :=
  isCyclic_of_injective_ringHom ((Units.coeHom _).comp (tameCharacterGraded G S))
    (Units.val_injective.comp (tameCharacterGraded_injective R))

variable (G S) in
/-- Under a separable residue extension over a local base `R` fixed by `G_0`, the tame character
`G_0 →* (ResidueField S)ˣ` is injective if and only if wild inertia `G_1` is trivial. -/
theorem tameCharacter_injective_iff (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    Function.Injective (tameCharacter G S) ↔ ramificationGroup G S 1 = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_tameCharacter R, Subgroup.subgroupOf_eq_bot, disjoint_iff,
    inf_of_le_left (ramificationGroup_antitone G S zero_le_one)]

variable (G S) in
/-- When `S` is a discrete valuation ring, `G_0` is finite, the residue extension over a local
base `R` fixed by `G_0` is separable, and wild inertia `G_1` is trivial, inertia `G_0` is
cyclic. -/
theorem isCyclic_ramificationGroup_zero_of_ramificationGroup_one_eq_bot (R : Type*) [CommRing R]
    [IsLocalRing R] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
    [Finite (ramificationGroup G S 0)] (h : ramificationGroup G S 1 = ⊥) :
    IsCyclic (ramificationGroup G S 0) :=
  isCyclic_of_injective_ringHom
    ((Units.coeHom (ResidueField S)).comp (tameCharacter G S))
    (Units.val_injective.comp ((tameCharacter_injective_iff G S R).mpr h))

/-- **The order of the tame quotient is prime to a positive residue characteristic `p`** (and
nonzero in characteristic zero): the index of `G_1` in `G_0` is not divisible by `p` when
`G_0 / G_1` is finite and the residue extension over a local base `R` fixed by `G_0` is separable.
The quotient embeds into `kˣ`, which has no element of order `p` when `k` has characteristic `p`,
and for `p = 0` the statement is the nonvanishing of the index. -/
theorem not_dvd_index_ramificationGroup_one (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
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

/-- **Tame elements of the kernel of the tame character lie in `G_1`.** If `θ_0(σ) = 1` and some
power `σ ^ m`, for an exponent `m` that is nonzero in the residue field, lies in `G_1`, then
`σ ∈ G_1`. This is the depth-zero counterpart of
`TauCeti.IsLocalRing.mem_ramificationGroup_add_one_of_pow_mem`, and it needs no hypothesis on the
residue extension, in contrast to `TauCeti.IsLocalRing.ker_tameCharacter`. -/
theorem mem_ramificationGroup_one_of_tameCharacter_eq_one_of_pow_mem
    {σ : ramificationGroup G S 0} (hθ : tameCharacter G S σ = 1) {m : ℕ}
    (hm : (m : ResidueField S) ≠ 0) (hpow : (σ : G) ^ m ∈ ramificationGroup G S 1) :
    (σ : G) ∈ ramificationGroup G S 1 := by
  have hI (x : S) : (σ : G) • x - x ∈ maximalIdeal S := by
    simpa using (mem_ramificationGroup_natCast_iff (n := 0)).mp σ.property x
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hσπ := (tameCharacter_eq_one_iff_smul_sub_mem hπ).mp hθ
  -- Since `θ_0(σ) = 1`, the operator `σ - 1` maps `𝔪` into `𝔪 ^ 2`.
  have hJ (y : S) (hy : y ∈ maximalIdeal S) : (σ : G) • y - y ∈ maximalIdeal S ^ 2 := by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp (hπ.maximalIdeal_eq ▸ hy)
    rw [smul_mul', (by ring : (σ : G) • z * (σ : G) • π - z * π =
      (σ : G) • z * ((σ : G) • π - π) + ((σ : G) • z - z) * π)]
    refine add_mem (Ideal.mul_mem_left _ _ hσπ) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (hI z) ((mem_maximalIdeal π).mpr hπ.not_isUnit)
  -- So `σ ^ m x - x ≡ m (σ x - x)` modulo `𝔪 ^ 2`, where `m` is a unit.
  refine (mem_ramificationGroup_natCast_iff (n := 1)).mpr fun x ↦ ?_
  have hu : IsUnit (m : S) := by
    rwa [← residue_ne_zero_iff_isUnit, map_natCast]
  refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
  rw [← nsmul_eq_mul]
  simpa using sub_mem ((mem_ramificationGroup_natCast_iff (n := 1)).mp hpow x)
    (smul_pow_sub_sub_nsmul_mem hI hJ m x)

/-- **An involution in inertia has tame character `-1`.** If `G` acts faithfully and `σ ∈ G_0`
satisfies `σ ^ 2 = 1` and `σ ≠ 1`, then `θ_0(σ) = -1`. No hypothesis on the residue extension or
the residue characteristic is needed. In residue characteristic two, `-1 = 1`. Otherwise
`θ_0(σ) = 1` would put `σ` in `G_1`, by
`TauCeti.IsLocalRing.mem_ramificationGroup_one_of_tameCharacter_eq_one_of_pow_mem`, where an
element of order prime to the residue characteristic acts trivially. -/
theorem coe_tameCharacter_eq_neg_one_of_sq_eq_one [FaithfulSMul G S]
    {σ : ramificationGroup G S 0} (hσ2 : σ ^ 2 = 1) (hσ1 : σ ≠ 1) :
    (tameCharacter G S σ : ResidueField S) = -1 := by
  have hsq : (tameCharacter G S σ : ResidueField S) * tameCharacter G S σ = 1 := by
    rw [← Units.val_mul, ← map_mul, ← pow_two, hσ2, map_one, Units.val_one]
  obtain h | h := mul_self_eq_one_iff.mp hsq
  swap
  · exact h
  by_cases h2 : (2 : ResidueField S) = 0
  · rw [h]
    linear_combination h2
  have hpow : (σ : G) ^ 2 = 1 := by rw [← Subgroup.coe_pow, hσ2, Subgroup.coe_one]
  have hm : ((2 : ℕ) : ResidueField S) ≠ 0 := by exact_mod_cast h2
  have htriv := mem_ker_toRingAut_of_mem_ramificationGroup_one_of_pow_eq_one
    (mem_ramificationGroup_one_of_tameCharacter_eq_one_of_pow_mem (Units.ext h) hm
      (hpow ▸ one_mem _)) hm hpow
  rw [TauCeti.MulSemiringAction.ker_toRingAut_eq_bot, Subgroup.mem_bot] at htriv
  exact absurd (Subtype.ext htriv) hσ1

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
the residue extension over a local ring `R` fixed by `G_0` is separable. -/
theorem ker_ramificationGroupToResidueField (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S} (hπ : Irreducible π)
    (n : ℕ) :
    (ramificationGroupToResidueField hπ n).ker =
      (ramificationGroup G S ((n : ℤ) + 1 + 1)).subgroupOf
        (ramificationGroup G S ((n : ℤ) + 1)) := by
  refine le_antisymm (fun σ hσ ↦ ?_)
    (ramificationGroup_add_one_subgroupOf_le_ker_ramificationGroupToResidueField hπ n)
  rw [MonoidHom.mem_ker, ramificationGroupToResidueField_eq_one_iff hπ] at hσ
  have hσ₀ : (σ : G) ∈ ramificationGroup G S 0 :=
    ramificationGroup_antitone G S (by omega) σ.property
  rw [Subgroup.mem_subgroupOf]
  exact_mod_cast (mem_ramificationGroup_natCast_iff_smul_sub_mem R hπ.maximalIdeal_eq hσ₀
    (n := n + 2)).mpr hσ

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

/-- For a separable residue extension over a local base `R` fixed by `G_0`, the positive-depth
graded piece `G_{n+1} / G_{n+2}` embeds into the additive group of the residue field. -/
theorem ramificationGroupGradedToResidueField_injective (R : Type*) [CommRing R] [IsLocalRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [SMulCommClass (ramificationGroup G S 0) R S]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] {π : S} (hπ : Irreducible π)
    (n : ℕ) : Function.Injective (ramificationGroupGradedToResidueField (G := G) hπ n) := by
  rw [ramificationGroupGradedToResidueField, QuotientGroup.injective_lift_iff]
  exact (ker_ramificationGroupToResidueField R hπ n).symm

/-! ### Wild inertia as the Sylow subgroup of inertia -/

section

variable (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S] [IsLocalHom (algebraMap R S)]
  [SMulCommClass (ramificationGroup G S 0) R S]
  [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
variable (G S)
include R

/-- When the residue extension over a local base `R` fixed by `G_0` is separable, the order of
the tame quotient `G_0 / G_1` divides `#(ResidueField S) - 1`. -/
theorem card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one :
    Nat.card (RamificationGroupGraded G S 0) ∣ Nat.card (ResidueField S) - 1 := by
  rw [← Nat.card_units]
  exact Subgroup.card_dvd_of_injective _ (tameCharacterGraded_injective R)

section

variable [FaithfulSMul G S]

section

variable [Finite (ramificationGroup G S 0)]

/-- **Wild inertia is a Sylow subgroup of inertia.** For a faithful action with finite `G_0`, a
separable residue extension over a local base `R` fixed by `G_0`, and residue characteristic `p`,
the first ramification group `G_1`, viewed inside `G_0`, is a Sylow `p`-subgroup: it is a
`p`-group (`TauCeti.IsLocalRing.isPGroup_ramificationGroup`) whose index is prime to `p`
(`TauCeti.IsLocalRing.not_dvd_index_ramificationGroup_one`). -/
noncomputable def ramificationGroupOneSylow (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p] :
    Sylow p (ramificationGroup G S 0) :=
  (isPGroup_ramificationGroup G S p (i := 1) one_pos).comap_subtype.toSylow
    (not_dvd_index_ramificationGroup_one R p)

@[simp]
theorem ramificationGroupOneSylow_coe (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p] :
    (ramificationGroupOneSylow G S R p : Subgroup (ramificationGroup G S 0)) =
      (ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0) :=
  (rfl)

/-- **`G_1` is the only Sylow `p`-subgroup of `G_0`**: the Sylow subgroup
`TauCeti.IsLocalRing.ramificationGroupOneSylow` is normal. -/
theorem eq_ramificationGroupOneSylow (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p]
    (Q : Sylow p (ramificationGroup G S 0)) : Q = ramificationGroupOneSylow G S R p := by
  have hnormal :
      (ramificationGroupOneSylow G S R p : Subgroup (ramificationGroup G S 0)).Normal := by
    rw [ramificationGroupOneSylow_coe]
    infer_instance
  let _ := Sylow.unique_of_normal _ hnormal
  exact Subsingleton.elim _ _

/-- The order of `G_1` is the `p`-part of the order of `G_0`: `#G_1 = p ^ (v_p #G_0)`. -/
theorem natCard_ramificationGroup_one (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p] :
    Nat.card (ramificationGroup G S 1) =
      p ^ (Nat.card (ramificationGroup G S 0)).factorization p := by
  rw [← Sylow.card_eq_multiplicity (ramificationGroupOneSylow G S R p),
    ramificationGroupOneSylow_coe]
  exact Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe
      (ramificationGroup_antitone G S (by omega : (0 : ℤ) ≤ 1))).toEquiv.symm

/-- **Wild inertia is trivial if and only if `p` does not divide `#G_0`** (the tamely ramified
case). -/
theorem ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField S) p] :
    ramificationGroup G S 1 = ⊥ ↔ ¬ p ∣ Nat.card (ramificationGroup G S 0) := by
  have hp : p.Prime := Fact.out
  rw [← Subgroup.card_eq_one, natCard_ramificationGroup_one G S R p,
    pow_eq_one_iff_right hp.ne_one, Nat.factorization_eq_zero_iff]
  simp only [hp, not_true_eq_false, false_or, Nat.card_pos.ne', or_false]

end

/-- **Wild inertia is trivial if and only if `p` does not divide `#G_0`** when `ResidueField S` is
finite (the tamely ramified case), without assuming `G_0` is finite. -/
theorem ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero_of_finite_residueField
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField S) p] [Finite (ResidueField S)] :
    ramificationGroup G S 1 = ⊥ ↔ ¬ p ∣ Nat.card (ramificationGroup G S 0) := by
  by_cases hfin : Finite (ramificationGroup G S 0)
  · exact ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero G S R p
  · have hinf := not_finite_iff_infinite.mp hfin
    rw [Nat.card_eq_zero_of_infinite]
    simp only [dvd_zero, not_true_eq_false, iff_false]
    intro h
    have hker := ker_tameCharacter R (G := G) (S := S)
    rw [h, Subgroup.bot_subgroupOf, MonoidHom.ker_eq_bot_iff] at hker
    exact hfin (Finite.of_injective _ hker)

end

end

/-! ### Residue characteristic zero -/

section CharZero

variable [CharZero (ResidueField S)] [Finite (ramificationGroup G S 0)]

variable (G S) in
/-- In residue characteristic zero with finite inertia `G_0`, the kernel of `tameCharacter` is
`G_1` (without any base ring `R`, separability, or faithfulness hypothesis). -/
@[simp]
theorem ker_tameCharacter_of_charZero :
    (tameCharacter G S).ker =
      (ramificationGroup G S 1).subgroupOf (ramificationGroup G S 0) := by
  have := isSeparable_residueField_fixedPoints_subalgebra_of_charZero ℤ S (ramificationGroup G S 0)
  exact ker_tameCharacter (FixedPoints.subalgebra ℤ S (ramificationGroup G S 0))

variable (G S) in
/-- **Tame character embedding in characteristic zero.** In residue characteristic zero with
finite inertia `G_0`, `G_0 / G_1` embeds into `(ResidueField S)ˣ` (without any base ring `R`,
separability, or faithfulness hypothesis). -/
theorem tameCharacterGraded_injective_of_charZero :
    Function.Injective (tameCharacterGraded G S) := by
  rw [tameCharacterGraded, QuotientGroup.injective_lift_iff, zero_add]
  exact (ker_tameCharacter_of_charZero G S).symm

variable (G S) in
/-- In residue characteristic zero with faithful action and finite inertia `G_0`, the tame
character `G_0 →* (ResidueField S)ˣ` is injective (without any base ring `R` or separability
hypothesis). -/
theorem tameCharacter_injective_of_charZero [FaithfulSMul G S] :
    Function.Injective (tameCharacter G S) := by
  have : Finite (ramificationGroup G S 1) :=
    finite_ramificationGroup_of_le G S zero_le_one
  rw [← MonoidHom.ker_eq_bot_iff, ker_tameCharacter_of_charZero,
    ramificationGroup_one_eq_bot_of_charZero, Subgroup.bot_subgroupOf]

variable (G S) in
/-- **Inertia is cyclic in residue characteristic zero.** When `S` is a discrete valuation ring,
`ResidueField S` has characteristic zero, the action is faithful, and `G_0` is finite, `G_0`
itself is cyclic (without any base ring `R` or separability hypothesis). -/
theorem isCyclic_ramificationGroup_zero_of_charZero [FaithfulSMul G S] :
    IsCyclic (ramificationGroup G S 0) :=
  isCyclic_of_injective_ringHom
    ((Units.coeHom (ResidueField S)).comp (tameCharacter G S))
    (Units.val_injective.comp (tameCharacter_injective_of_charZero G S))

end CharZero

end DiscreteValuationRing

end IsLocalRing

end TauCeti
