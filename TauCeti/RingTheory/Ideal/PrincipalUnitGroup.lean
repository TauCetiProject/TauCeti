/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.LocalRing.Residue
import TauCeti.RingTheory.Ideal.Operations

/-!
# The units congruent to one modulo an ideal

For an ideal `I` of a ring `R`, the units `u` with `u - 1 ∈ I` form a subgroup of `Rˣ`, the
principal unit group of `I`. The name is borrowed from Mathlib's
`ValuationSubring.principalUnitGroup`, which for a valuation subring `A` of a field `K` is a
subgroup of `Kˣ`; under `ValuationSubring.unitGroupMulEquiv` it corresponds to this subgroup of
`Aˣ` for the maximal ideal of `A`. Here `I` is arbitrary. When `I` consists of topologically
nilpotent elements of a complete linearly topologized `ℚ`-algebra, the exponential is an
isomorphism from the additive group of `I` onto this group (`Ideal.expMulEquiv`).

The ring `R` need not be commutative, and `I` is then a left ideal; the quotient constructions
ask for the ideal being divided out to be two-sided. The principal unit group of a two-sided
ideal `I` is the kernel of reduction of units modulo `I`, hence normal, and when `I` lies in the
Jacobson radical this reduction is surjective, so that `Rˣ ⧸ (1 + I) ≃ (R ⧸ I)ˣ`. For ideals
`J' ≤ J` with `J * J ≤ J'`, `J'` two-sided and `J` in the Jacobson radical, the map `1 + x ↦ x`
identifies `(1 + J) ⧸ (1 + J')` with the additive group `J ⧸ J'`, because
`(1 + x)(1 + y) = 1 + (x + y) + x y` with `x y ∈ J'`. Without `J' ≤ J`, the same map identifies
`(1 + J) ⧸ ((1 + J) ∩ (1 + J'))` with `J ⧸ (J ∩ J')`; these are the quotients the API states, via
`Subgroup.subgroupOf` and `Submodule.comap J.subtype J'`. Applied to the powers of an ideal `I` in
the Jacobson radical, this gives the filtration of `1 + I` by the subgroups `1 + I ^ n`, whose
successive quotients are the additive groups `I ^ n ⧸ I ^ (n + 1)`.
When `I ^ n = 0` the filtration reaches the trivial group at step `n` (`principalUnitGroup_bot`),
so `1 + I` is an iterated extension of additive groups.

## Main definitions

* `Ideal.principalUnitGroup`: the units `u` with `u - 1 ∈ I`.
* `Ideal.principalUnitGroupMap`: a ring homomorphism carrying one ideal into another induces a
  homomorphism of their principal unit groups.
* `Ideal.unitsQuotientPrincipalUnitGroupEquiv`: for a two-sided `I` in the Jacobson radical,
  `Rˣ ⧸ (1 + I) ≃* (R ⧸ I)ˣ`.
* `Ideal.principalUnitGroupToQuotient`: for `J * J ≤ J'`, the homomorphism `1 + x ↦ x mod J'`
  from `1 + J` to the additive group of `J ⧸ (J ∩ J')`, which is `J ⧸ J'` when `J' ≤ J`.
* `Ideal.principalUnitGroupQuotientEquiv`: for `J * J ≤ J'` with `J'` two-sided and `J` in the
  Jacobson radical, `(1 + J) ⧸ ((1 + J) ∩ (1 + J')) ≃* J ⧸ (J ∩ J')`, which reads
  `(1 + J) ⧸ (1 + J') ≃* J ⧸ J'` when `J' ≤ J`.
* `Ideal.principalUnitGroupPowQuotientEquiv`: for a two-sided `I` in the Jacobson radical, the
  successive quotients `(1 + I ^ (n + 1)) ⧸ (1 + I ^ (n + 2)) ≃* I ^ (n + 1) ⧸ I ^ (n + 2)` of the
  filtration by powers.

## Main results

* `Ideal.pow_injective_principalUnitGroup`: a unit exponent acts injectively on principal units
  for ideals contained in the Jacobson radical.
* `Ideal.principalUnitGroup_ker`: the principal unit group of the kernel of a ring homomorphism
  is the kernel of the induced map on units.
* `Ideal.normal_principalUnitGroup`: the principal unit group of a two-sided ideal is normal.
* `Ideal.unitsMap_quotientMk_surjective`: reduction of units modulo a two-sided ideal in the
  Jacobson radical is surjective.
* `Ideal.unitsMap_quotientMk_surjective_of_isLocalRing`: over a local ring, which need not be
  commutative, reduction of units modulo a two-sided ideal is surjective.
* `Ideal.principalUnitGroup_pow_antitone`: the subgroups `1 + I ^ n` decrease with `n`.
* `Ideal.isOpen_principalUnitGroup`: the principal unit group of an open ideal is open.
* `Ideal.pow_pow_mem_principalUnitGroup_pow`: if the natural number `n` has its image `(n : R)`
  in `J`, then `u ^ n ^ m ∈ 1 + J ^ (m + 1)` for every `u ∈ 1 + J`;
  `Ideal.pow_pow_eq_one_of_mem_principalUnitGroup`: hence `u ^ n ^ m = 1` for every `u ∈ 1 + J`
  when `J ^ (m + 1) = 0`, so that for `n > 0` the group `1 + J` has exponent dividing `n ^ m`.
* `Ideal.pow_mem_principalUnitGroup_span_pow_succ`: in a commutative ring, for `s ≥ 1` the `n`-th
  power map sends `1 + (n) ^ s` into `1 + (n) ^ (s + 1)`.
* `Ideal.pow_mem_principalUnitGroup_span_pow_add_two_iff`: for a prime `p` that is a
  nonzerodivisor and `1 < (p - 1) s`, a unit `u ∈ 1 + (p) ^ s` has `u ^ p ∈ 1 + (p) ^ (s + 2)`
  exactly when `u ∈ 1 + (p) ^ (s + 1)`.
* `Ideal.exists_pow_inv_mul_mem_principalUnitGroup_span_pow_add`: for a prime `p` in the
  Jacobson radical and `1 < (p - 1) s`, every unit of `1 + (p) ^ (s + 1)` is the `p`-th power of
  a unit of `1 + (p) ^ s` modulo `1 + (p) ^ (s + n + 1)`, for every `n`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2, for the filtration of the units of a local ring.
-/

public section

namespace Ideal

variable {R : Type*} [Ring R]

/-- An element congruent to one modulo a left ideal remains so under natural powers. -/
theorem pow_sub_one_mem (I : Ideal R) {a : R} (ha : a - 1 ∈ I) (n : ℕ) :
    a ^ n - 1 ∈ I := by
  rw [← geom_sum_mul]
  exact I.mul_mem_left _ ha

variable (I : Ideal R) in
/-- The principal unit group of an ideal `I`: the units `u` with `u - 1 ∈ I`. -/
def principalUnitGroup : Subgroup Rˣ where
  carrier := {u | (u : R) - 1 ∈ I}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have huv : ((u * v : Rˣ) : R) - 1 = u * ((v : R) - 1) + ((u : R) - 1) := by
      rw [Units.val_mul, mul_sub, mul_one, sub_add_sub_cancel]
    rw [Set.mem_ofPred_eq, huv]
    exact add_mem (I.mul_mem_left _ hv) hu
  inv_mem' {u} hu := by
    have hu' : ((u⁻¹ : Rˣ) : R) - 1 = -(↑u⁻¹ * ((u : R) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [Set.mem_ofPred_eq, hu']
    exact neg_mem (I.mul_mem_left _ hu)

@[simp]
theorem mem_principalUnitGroup {I : Ideal R} {u : Rˣ} :
    u ∈ I.principalUnitGroup ↔ (u : R) - 1 ∈ I :=
  Iff.rfl

theorem principalUnitGroup_mono : Monotone (principalUnitGroup (R := R)) :=
  fun _ _ h _ hu ↦ h hu

/-- A ring homomorphism carrying `I` into `J` sends principal units of `I` to those of `J`. -/
def principalUnitGroupMap {S : Type*} [Ring S] (f : R →+* S) {I : Ideal R} {J : Ideal S}
    (h : I ≤ J.comap f) : I.principalUnitGroup →* J.principalUnitGroup :=
  ((Units.map f.toMonoidHom).comp I.principalUnitGroup.subtype).codRestrict _ fun u ↦ by
    have hu := Ideal.mem_comap.mp (h (mem_principalUnitGroup.mp u.property))
    simpa [map_sub] using hu

@[simp]
theorem coe_principalUnitGroupMap_apply {S : Type*} [Ring S] (f : R →+* S)
    {I : Ideal R} {J : Ideal S} (h : I ≤ J.comap f) (u : I.principalUnitGroup) :
    (principalUnitGroupMap f h u : Sˣ) = Units.map f.toMonoidHom (u : Rˣ) :=
  (rfl)

@[simp]
theorem principalUnitGroupMap_id (I : Ideal R) (h : I ≤ I.comap (RingHom.id R)) :
    principalUnitGroupMap (RingHom.id R) h = MonoidHom.id I.principalUnitGroup := by
  apply MonoidHom.ext
  intro u
  apply Subtype.ext
  apply Units.ext
  simp only [coe_principalUnitGroupMap_apply, Units.coe_map, MonoidHom.id_apply]
  exact RingHom.id_apply _

/-- Principal-unit maps respect composition of ring homomorphisms carrying the given ideals
into one another. -/
@[simp ←]
theorem principalUnitGroupMap_comp {S T : Type*} [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    principalUnitGroupMap (g.comp f) (fun _ hx ↦ hg (hf hx)) =
      (principalUnitGroupMap g hg).comp (principalUnitGroupMap f hf) := by
  apply MonoidHom.ext
  intro u
  apply Subtype.ext
  simp only [MonoidHom.comp_apply, coe_principalUnitGroupMap_apply]
  exact DFunLike.congr_fun (Units.map_comp f.toMonoidHom g.toMonoidHom) (u : Rˣ)

@[simp]
theorem principalUnitGroup_top : (⊤ : Ideal R).principalUnitGroup = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_principalUnitGroup.mpr Submodule.mem_top

@[simp]
theorem principalUnitGroup_bot : (⊥ : Ideal R).principalUnitGroup = ⊥ := by
  ext u
  rw [mem_principalUnitGroup, Submodule.mem_bot, sub_eq_zero, Subgroup.mem_bot, Units.val_eq_one]

/-- The principal unit group of the kernel of a ring homomorphism is the kernel of the induced
map on units. -/
theorem principalUnitGroup_ker {S : Type*} [Ring S] (f : R →+* S) :
    (RingHom.ker f).principalUnitGroup = (Units.map f.toMonoidHom).ker := by
  ext u
  simp [mem_principalUnitGroup, sub_eq_zero, Units.ext_iff]

/-- The principal unit groups `1 + I ^ n` of the powers of an ideal `I` decrease with `n`. -/
theorem principalUnitGroup_pow_antitone (I : Ideal R) :
    Antitone fun n : ℕ ↦ (I ^ n).principalUnitGroup :=
  fun _ _ h ↦ principalUnitGroup_mono (pow_le_pow_right h)

/-- In a ring with continuous subtraction, the principal unit group of an open ideal is open in
the units, which carry the topology of `Units.embedProduct`. -/
theorem isOpen_principalUnitGroup [TopologicalSpace R] [ContinuousSub R] {I : Ideal R}
    (hI : IsOpen (I : Set R)) : IsOpen (I.principalUnitGroup : Set Rˣ) :=
  (hI.preimage (continuous_id.sub continuous_const)).preimage Units.continuous_val

/-- The principal unit group of a two-sided ideal `I` is the kernel of reduction of units
modulo `I`. -/
theorem principalUnitGroup_eq_ker_unitsMap (I : Ideal R) [I.IsTwoSided] :
    I.principalUnitGroup = (Units.map (Quotient.mk I).toMonoidHom).ker := by
  rw [← principalUnitGroup_ker, mk_ker]

/-- The principal unit group of a two-sided ideal is normal, being the kernel of reduction of
units modulo the ideal. -/
instance normal_principalUnitGroup (I : Ideal R) [I.IsTwoSided] : I.principalUnitGroup.Normal :=
  I.principalUnitGroup_eq_ker_unitsMap ▸ inferInstance

/-- Reduction of units modulo a two-sided ideal contained in the Jacobson radical is
surjective. -/
theorem unitsMap_quotientMk_surjective {I : Ideal R} [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (Units.map (Quotient.mk I).toMonoidHom) := by
  -- Reduction modulo `I` followed by reduction modulo the Jacobson radical is reduction modulo
  -- the radical, which is a local homomorphism (`TauCeti.Ring.isLocalHom_mk_jacobson`).
  have : IsLocalHom ((Quotient.factor hI).comp (Quotient.mk I)) := by
    rw [Quotient.factor_comp_mk]
    infer_instance
  have := isLocalHom_of_comp (Quotient.mk I) (Quotient.factor hI)
  exact IsLocalRing.surjective_units_map_of_local_ringHom _ Quotient.mk_surjective this

/-- Over a local ring, which need not be commutative, reduction of units modulo a two-sided ideal
`I` is surjective. A proper left ideal `I` of a local ring contains no unit, so it lies in the
Jacobson radical, which consists of the non-units; and modulo `I = ⊤` there is only one unit. -/
theorem unitsMap_quotientMk_surjective_of_isLocalRing [IsLocalRing R] (I : Ideal R)
    [I.IsTwoSided] : Function.Surjective (Units.map (Quotient.mk I).toMonoidHom) := by
  rcases eq_or_ne I ⊤ with rfl | hI
  · have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Quotient.subsingleton_iff.mpr rfl
    exact fun _ ↦ ⟨1, Subsingleton.elim _ _⟩
  exact unitsMap_quotientMk_surjective fun x hx ↦
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hu ↦ hI (I.eq_top_of_isUnit_mem hx hu)

/-- For a two-sided ideal `I` contained in the Jacobson radical, the units of `R` modulo the
principal unit group of `I` are the units of `R ⧸ I`. -/
noncomputable def unitsQuotientPrincipalUnitGroupEquiv {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) :
    Rˣ ⧸ I.principalUnitGroup ≃* (R ⧸ I)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq I.principalUnitGroup_eq_ker_unitsMap).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (unitsMap_quotientMk_surjective hI))

@[simp]
theorem unitsQuotientPrincipalUnitGroupEquiv_mk {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (u : Rˣ) :
    unitsQuotientPrincipalUnitGroupEquiv hI u = Units.map (Quotient.mk I).toMonoidHom u := by
  simp only [unitsQuotientPrincipalUnitGroupEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

/-- For ideals with `J * J ≤ J'`, the map `1 + x ↦ x mod J'` is a homomorphism from the principal
unit group of `J` to the additive group of `J ⧸ (J ∩ J')` (written `Submodule.comap J.subtype J'`;
this is `J ⧸ J'` when `J' ≤ J`): `(1 + x)(1 + y) = 1 + (x + y) + x y` with `x y ∈ J'`. -/
def principalUnitGroupToQuotient (J J' : Ideal R) (h : J * J ≤ J') :
    J.principalUnitGroup →* Multiplicative (J ⧸ Submodule.comap J.subtype J') where
  toFun u := .ofAdd (Submodule.Quotient.mk ⟨((u : Rˣ) : R) - 1,
      mem_principalUnitGroup.mp u.property⟩)
  map_one' := by
    rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
    simp
  map_mul' u v := by
    rw [← ofAdd_add, ← Submodule.Quotient.mk_add]
    congr 1
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    convert h (mul_mem_mul (mem_principalUnitGroup.mp u.property)
        (mem_principalUnitGroup.mp v.property))
      using 1
    simp only [Subgroup.coe_mul, Units.val_mul, Submodule.coe_sub, Submodule.subtype_apply,
      Submodule.coe_add]
    noncomm_ring

@[simp]
theorem principalUnitGroupToQuotient_apply {J J' : Ideal R} (h : J * J ≤ J')
    (u : J.principalUnitGroup) :
    principalUnitGroupToQuotient J J' h u =
      .ofAdd (Submodule.Quotient.mk ⟨((u : Rˣ) : R) - 1, mem_principalUnitGroup.mp u.property⟩) :=
  (rfl)

theorem ker_principalUnitGroupToQuotient {J J' : Ideal R} (h : J * J ≤ J') :
    (principalUnitGroupToQuotient J J' h).ker =
      J'.principalUnitGroup.subgroupOf J.principalUnitGroup := by
  ext u
  rw [MonoidHom.mem_ker, principalUnitGroupToQuotient_apply, ofAdd_eq_one,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Subgroup.mem_subgroupOf]
  simp

/-- When `J` lies in the Jacobson radical, every element of `J ⧸ (J ∩ J')` is the class of `u - 1`
for a principal unit `u` of `J`: if `x ∈ J`, then `1 + x` is a unit. -/
theorem principalUnitGroupToQuotient_surjective {J J' : Ideal R} (h : J * J ≤ J')
    (hJ : J ≤ Ring.jacobson R) : Function.Surjective (principalUnitGroupToQuotient J J' h) := by
  intro q
  obtain ⟨⟨x, hx⟩, hq⟩ := Submodule.Quotient.mk_surjective _ q.toAdd
  have hunit : IsUnit (1 + x) :=
    (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (hJ hx)).mpr isUnit_one
  refine ⟨⟨hunit.unit, ?_⟩, ?_⟩
  · simpa [mem_principalUnitGroup] using hx
  · apply Multiplicative.toAdd.injective
    rw [principalUnitGroupToQuotient_apply, toAdd_ofAdd, ← hq]
    congr 2
    simp

/-- For ideals with `J * J ≤ J'`, `J'` two-sided and `J` contained in the Jacobson radical, the
quotient of the principal unit group of `J` by its intersection with that of `J'` is the additive
group `J ⧸ (J ∩ J')`, by `1 + x ↦ x`. When `J' ≤ J` this is `(1 + J) ⧸ (1 + J') ≃* J ⧸ J'`. -/
noncomputable def principalUnitGroupQuotientEquiv {J J' : Ideal R} [J'.IsTwoSided] (h : J * J ≤ J')
    (hJ : J ≤ Ring.jacobson R) :
    J.principalUnitGroup ⧸ J'.principalUnitGroup.subgroupOf J.principalUnitGroup ≃*
      Multiplicative (J ⧸ Submodule.comap J.subtype J') :=
  (QuotientGroup.quotientMulEquivOfEq (ker_principalUnitGroupToQuotient h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (principalUnitGroupToQuotient_surjective h hJ))

@[simp]
theorem principalUnitGroupQuotientEquiv_mk {J J' : Ideal R} [J'.IsTwoSided] (h : J * J ≤ J')
    (hJ : J ≤ Ring.jacobson R) (u : J.principalUnitGroup) :
    principalUnitGroupQuotientEquiv h hJ u = principalUnitGroupToQuotient J J' h u := by
  simp only [principalUnitGroupQuotientEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

/-- The successive quotients of the filtration of the principal unit group of a two-sided ideal
`I` in the Jacobson radical by the principal unit groups of its powers:
`(1 + I ^ (n + 1)) ⧸ (1 + I ^ (n + 2)) ≃* I ^ (n + 1) ⧸ I ^ (n + 2)`, by `1 + x ↦ x`. -/
noncomputable def principalUnitGroupPowQuotientEquiv {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    (I ^ (n + 1)).principalUnitGroup ⧸
        (I ^ (n + 2)).principalUnitGroup.subgroupOf (I ^ (n + 1)).principalUnitGroup ≃*
      Multiplicative (↥(I ^ (n + 1)) ⧸ Submodule.comap (I ^ (n + 1)).subtype (I ^ (n + 2))) :=
  principalUnitGroupQuotientEquiv
    (by rw [← Submodule.pow_add _ n.succ_ne_zero]; exact pow_le_pow_right (by omega))
    ((pow_le_self n.succ_ne_zero).trans hI)

@[simp]
theorem principalUnitGroupPowQuotientEquiv_mk {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (n : ℕ) (u : (I ^ (n + 1)).principalUnitGroup) :
    principalUnitGroupPowQuotientEquiv hI n u =
      .ofAdd (Submodule.Quotient.mk ⟨((u : Rˣ) : R) - 1, mem_principalUnitGroup.mp u.property⟩) :=
  principalUnitGroupQuotientEquiv_mk _ _ u

/-- If the natural number `n` has its image `(n : R)` in `J`, then the `n ^ m`-th power of a
principal unit of `J` is a principal unit of `J ^ (m + 1)`. -/
theorem pow_pow_mem_principalUnitGroup_pow {J : Ideal R} {n : ℕ} (hn : (n : R) ∈ J)
    {u : Rˣ} (hu : u ∈ J.principalUnitGroup) (m : ℕ) :
    u ^ n ^ m ∈ (J ^ (m + 1)).principalUnitGroup := by
  rw [mem_principalUnitGroup, Units.val_pow_eq_pow_val]
  simpa using
    pow_pow_sub_pow_pow_mem_pow_succ hn (Commute.one_right _) (mem_principalUnitGroup.mp hu) m

/-- If the natural number `n` has its image `(n : R)` in `J` and `J ^ (m + 1) = 0`, then
`u ^ n ^ m = 1` for every principal unit `u` of `J`. For `n > 0` this bounds the order of `u` by a
divisor of `n ^ m`. For instance, for the maximal ideal `𝔪` of a local ring of positive residue
characteristic `p` with `𝔪 ^ (m + 1) = 0`, the group `1 + 𝔪` has exponent dividing `p ^ m`. -/
theorem pow_pow_eq_one_of_mem_principalUnitGroup {J : Ideal R} {n m : ℕ} (hn : (n : R) ∈ J)
    (hJ : J ^ (m + 1) = ⊥) {u : Rˣ} (hu : u ∈ J.principalUnitGroup) : u ^ n ^ m = 1 := by
  simpa [hJ] using pow_pow_mem_principalUnitGroup_pow hn hu m

end Ideal

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R} {n : ℕ}

/-- For an ideal contained in the Jacobson radical, raising principal units to the
`n`-th power is injective when `n` is a unit in `R`. No Henselian hypothesis is needed. -/
theorem pow_injective_principalUnitGroup (hI : I ≤ Ring.jacobson R) (hn : IsUnit (n : R)) :
    Function.Injective (fun u : I.principalUnitGroup ↦ u ^ n) := by
  intro u v huv
  apply Subtype.ext
  apply Units.ext
  have huv' : (u.val : R) - (v.val : R) ∈ Ring.jacobson R := by
    simpa using hI (I.sub_mem (mem_principalUnitGroup.mp u.property)
      (mem_principalUnitGroup.mp v.property))
  have h := pow_sub_pow_mem_iff_of_sub_mem_jacobson ⊥ hn huv' v.val.isUnit
  simpa only [mem_bot, sub_eq_zero] using h.mp (by
    rw [mem_bot, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    exact congrArg (fun w : I.principalUnitGroup ↦ (w.val : R)) huv)

/-- Membership in the principal unit group of a power of a principal ideal. -/
private theorem mem_principalUnitGroup_span_singleton_pow {x : R} {s : ℕ} {u : Rˣ} :
    u ∈ (span {x} ^ s).principalUnitGroup ↔ x ^ s ∣ (u : R) - 1 := by
  rw [mem_principalUnitGroup, span_singleton_pow, mem_span_singleton]

/-- **The `n`-th power map climbs the `n`-adic filtration.** For `s ≥ 1`, the `n`-th power of a
principal unit of `(n) ^ s` is a principal unit of `(n) ^ (s + 1)`. -/
theorem pow_mem_principalUnitGroup_span_pow_succ (n : ℕ) {s : ℕ} (hs : s ≠ 0) {u : Rˣ}
    (hu : u ∈ (span {(n : R)} ^ s).principalUnitGroup) :
    u ^ n ∈ (span {(n : R)} ^ (s + 1)).principalUnitGroup := by
  obtain ⟨a, ha⟩ := mem_principalUnitGroup_span_singleton_pow.mp hu
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  -- `(1 + x) ^ n - 1 = n x + x² c`, and `x² ∈ (n) ^ (2t + 2) ⊆ (n) ^ (t + 2)`.
  obtain ⟨c, hc⟩ := sq_dvd_add_pow_sub_sub ((n : R) ^ (t + 1) * a) 1 n
  refine mem_principalUnitGroup_span_singleton_pow.mpr ⟨a + (n : R) ^ t * a ^ 2 * c, ?_⟩
  rw [Units.val_pow_eq_pow_val, ← sub_add_cancel (u : R) 1, ha, add_comm _ 1]
  simp only [one_pow, one_mul] at hc
  linear_combination hc

/-- **The binomial expansion at depth `s`.** If `p` is prime and `1 < (p - 1) s`, a unit `u` with
`u - 1 = pˢ a` has `u ^ p - 1 = pˢ⁺¹ (a + p w)` for some `w`. -/
private theorem exists_pow_sub_one_eq_prime_pow_succ_mul {p : ℕ} (hp : p.Prime) {s : ℕ}
    (hs : 1 < (p - 1) * s) {u : Rˣ} {a : R} (ha : (u : R) - 1 = (p : R) ^ s * a) :
    ∃ w, ((u ^ p : Rˣ) : R) - 1 = (p : R) ^ (s + 1) * (a + p * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hs)
  have hpk : p ≠ 2 ∨ k ≠ 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    simp at hs
  obtain ⟨w, hw⟩ := TauCeti.exists_one_add_prime_pow_succ_nsmul_pow_eq hp hpk a
  refine ⟨w, ?_⟩
  simp only [nsmul_eq_mul, Nat.cast_pow] at hw
  rw [Units.val_pow_eq_pow_val, ← sub_add_cancel (u : R) 1, ha, add_comm _ 1, hw,
    add_sub_cancel_left]

/-- **The `p`-th power map detects the next step of the `p`-adic filtration.** Let `p` be a prime
that is a nonzerodivisor of `R`, and let `1 < (p - 1) s`. A principal unit `u` of `(p) ^ s` has
`u ^ p ∈ 1 + (p) ^ (s + 2)` exactly when `u ∈ 1 + (p) ^ (s + 1)`. -/
theorem pow_mem_principalUnitGroup_span_pow_add_two_iff {p : ℕ} (hp : p.Prime)
    (hreg : IsLeftRegular (p : R)) {s : ℕ} (hs : 1 < (p - 1) * s) {u : Rˣ}
    (hu : u ∈ (span {(p : R)} ^ s).principalUnitGroup) :
    u ^ p ∈ (span {(p : R)} ^ (s + 2)).principalUnitGroup ↔
      u ∈ (span {(p : R)} ^ (s + 1)).principalUnitGroup := by
  refine ⟨fun h ↦ ?_, fun h ↦ pow_mem_principalUnitGroup_span_pow_succ p s.succ_ne_zero h⟩
  obtain ⟨a, ha⟩ := mem_principalUnitGroup_span_singleton_pow.mp hu
  obtain ⟨w, hw⟩ := exists_pow_sub_one_eq_prime_pow_succ_mul hp hs ha
  obtain ⟨b, hb⟩ := mem_principalUnitGroup_span_singleton_pow.mp h
  -- `pˢ⁺¹ (a + p w) = pˢ⁺² b`, so `a = p (b - w)` and `u - 1 = pˢ⁺¹ (b - w)`.
  have hab : a + p * w = p * b := hreg.pow (s + 1)
    (show (p : R) ^ (s + 1) * (a + p * w) = (p : R) ^ (s + 1) * (p * b) by
      rw [← hw, hb, pow_succ _ (s + 1), mul_assoc])
  refine mem_principalUnitGroup_span_singleton_pow.mpr ⟨b - w, ?_⟩
  rw [ha, eq_sub_of_add_eq hab]
  ring

/-- One step of the successive approximation of `p`-th roots: if `v = 1 + pˢ⁺¹ a`, then
`u = 1 + pˢ a` is a unit, and `u ^ p ≡ v` modulo `1 + (p) ^ (s + 2)`. -/
private theorem exists_pow_inv_mul_mem_principalUnitGroup_span_pow_add_two {p : ℕ}
    (hp : p.Prime) (hJ : span {(p : R)} ≤ Ring.jacobson R) {s : ℕ} (hs : 1 < (p - 1) * s)
    {v : Rˣ} (hv : v ∈ (span {(p : R)} ^ (s + 1)).principalUnitGroup) :
    ∃ u ∈ (span {(p : R)} ^ s).principalUnitGroup,
      (u ^ p)⁻¹ * v ∈ (span {(p : R)} ^ (s + 2)).principalUnitGroup := by
  obtain ⟨a, ha⟩ := mem_principalUnitGroup_span_singleton_pow.mp hv
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hmem : (p : R) ^ s * a ∈ Ring.jacobson R :=
    hJ <| mul_mem_right _ _ <|
      pow_mem_of_mem _ (mem_span_singleton_self _) _ (Nat.pos_of_ne_zero hs0)
  let u : Rˣ := ((TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hmem).mpr isUnit_one).unit
  have hu : (u : R) - 1 = (p : R) ^ s * a := by simp [u]
  obtain ⟨w, hw⟩ := exists_pow_sub_one_eq_prime_pow_succ_mul hp hs hu
  refine ⟨u, mem_principalUnitGroup_span_singleton_pow.mpr ⟨a, hu⟩,
    mem_principalUnitGroup_span_singleton_pow.mpr ⟨-(↑(u ^ p)⁻¹ * w), ?_⟩⟩
  -- `(u ^ p)⁻¹ v - 1 = (u ^ p)⁻¹ ((v - 1) - (u ^ p - 1)) = -(u ^ p)⁻¹ pˢ⁺² w`.
  have hv' : (v : R) = 1 + (p : R) ^ (s + 1) * a := by rw [← ha, add_sub_cancel]
  have hup : ((u ^ p : Rˣ) : R) = 1 + (p : R) ^ (s + 1) * (a + p * w) := by
    rw [← hw, add_sub_cancel]
  have hinv : ((u ^ p)⁻¹ : Rˣ) * (u ^ p : Rˣ) = (1 : R) := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Units.val_mul, hv']
  linear_combination hinv - (((u ^ p)⁻¹ : Rˣ) : R) * hup

/-- **Successive approximation of `p`-th roots.** Let `p` be a prime in the Jacobson radical of
`R`, and let `1 < (p - 1) s`. For every principal unit `v` of `(p) ^ (s + 1)` and every `n` there
is a principal unit `u` of `(p) ^ s` with `(u ^ p)⁻¹ v ∈ 1 + (p) ^ (s + n + 1)`. -/
theorem exists_pow_inv_mul_mem_principalUnitGroup_span_pow_add {p : ℕ} (hp : p.Prime)
    (hJ : span {(p : R)} ≤ Ring.jacobson R) {s : ℕ} (hs : 1 < (p - 1) * s) {v : Rˣ}
    (hv : v ∈ (span {(p : R)} ^ (s + 1)).principalUnitGroup) (n : ℕ) :
    ∃ u ∈ (span {(p : R)} ^ s).principalUnitGroup,
      (u ^ p)⁻¹ * v ∈ (span {(p : R)} ^ (s + n + 1)).principalUnitGroup := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simpa using hv⟩
  | succ n ih =>
    obtain ⟨u, hu, huv⟩ := ih
    obtain ⟨t, ht, htv⟩ := exists_pow_inv_mul_mem_principalUnitGroup_span_pow_add_two hp hJ
      (hs.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right s n))) huv
    refine ⟨u * t, mul_mem hu (principalUnitGroup_pow_antitone _ (Nat.le_add_right s n) ht), ?_⟩
    rw [mul_pow, mul_inv, mul_comm (u ^ p)⁻¹, mul_assoc]
    exact htv

end Ideal
