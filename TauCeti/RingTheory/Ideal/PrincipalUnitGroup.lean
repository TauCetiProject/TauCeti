/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RingTheory.Jacobson.Basic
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
* `Ideal.sub_one_mem_span_pow_mul_of_pow_sub_one_mem`: in a commutative domain, for an ideal
  `I ≤ (p ^ 2)` with `p` a natural number, a `q`-th root `u ≡ 1 mod I` of an element
  `u ^ q ≡ 1 mod p ^ (k + 1) I`, `q` prime, satisfies `u ≡ 1 mod p ^ k I`. Its coprime-cancellation
  step is `Ideal.mem_span_singleton_mul_of_mul_mem`.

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

section CommRing

variable {R : Type*} [CommRing R]

/-- **Cancelling a coprime factor relative to an ideal.** If `x ∈ I`, `a` and `s` are coprime and
`x * s ∈ (a) * I`, then `x ∈ (a) * I`. For `I = ⊤` this is `IsCoprime.dvd_of_dvd_mul_right`. -/
theorem mem_span_singleton_mul_of_mul_mem {I : Ideal R} {a s x : R} (hx : x ∈ I)
    (has : IsCoprime a s) (hxs : x * s ∈ span {a} * I) : x ∈ span {a} * I := by
  obtain ⟨b, c, hbc⟩ := has
  have hx' : x = a * (b * x) + c * (x * s) := by linear_combination (-x) * hbc
  rw [hx']
  exact add_mem (mem_span_singleton_mul.mpr ⟨b * x, I.mul_mem_left b hx, rfl⟩)
    ((span {a} * I).mul_mem_left c hxs)

/-- **Prime roots of principal units.** Let `p` be a natural number and `I` an ideal contained in
`(p ^ 2)`. If `u ≡ 1 mod I` and `u ^ q ≡ 1 mod p ^ (k + 1) I` for a prime `q`, then
`u ≡ 1 mod p ^ k I`. In other words, extracting a `q`-th root of a principal unit of `I` costs at
most one factor of `p` in the congruence. When `q ∤ p` it costs nothing: `u ≡ 1 mod p ^ (k + 1) I`
already holds. -/
theorem sub_one_mem_span_pow_mul_of_pow_sub_one_mem [IsDomain R] {p q k : ℕ}
    (hq : q.Prime) {I : Ideal R} (hI : I ≤ span {(p : R) ^ 2}) {u : R} (hu : u - 1 ∈ I)
    (h : u ^ q - 1 ∈ span {(p : R) ^ (k + 1)} * I) : u - 1 ∈ span {(p : R) ^ k} * I := by
  -- `u ^ q - 1 = (u - 1) S` for the geometric sum `S ≡ q mod (u - 1)`, so `S ≡ q mod p ^ 2`.
  have hmul : (u - 1) * ∑ i ∈ Finset.range q, u ^ i = u ^ q - 1 := by
    rw [mul_comm, geom_sum_mul]
  obtain ⟨c, hc⟩ : ∃ c : R, ∑ i ∈ Finset.range q, u ^ i = q + c * (p : R) ^ 2 := by
    obtain ⟨c, hc⟩ := mem_span_singleton'.mp <| hI <| by
      have : ∑ i ∈ Finset.range q, u ^ i - q = ∑ i ∈ Finset.range q, (u ^ i - 1) := by
        simp [Finset.sum_sub_distrib]
      exact this ▸ Submodule.sum_mem _ fun i _ ↦ pow_sub_one_mem I hu i
    exact ⟨c, by rw [hc]; ring⟩
  rw [← hmul, hc] at h
  rcases Nat.coprime_or_dvd_of_prime hq p with hqp | ⟨r, rfl⟩
  · -- If `q ∤ p`, the factor `S = q + c p ^ 2` is coprime to `p ^ (k + 1)` and cancels.
    have hcop : IsCoprime ((p : R) ^ (k + 1)) (q + c * (p : R) ^ 2) := by
      refine IsCoprime.pow_left ?_
      rw [show (q : R) + c * (p : R) ^ 2 = q + p * (c * p) by ring]
      exact (Nat.Coprime.cast hqp.symm).add_mul_left_right _
    exact mul_mono_left (span_singleton_le_span_singleton.mpr (pow_dvd_pow _ k.le_succ))
      (mem_span_singleton_mul_of_mul_mem hu hcop h)
  · -- If `p = q r`, then `S = q t` with `t ≡ 1 mod p`; cancel `q` and then `t`.
    set t : R := 1 + (q * r : ℕ) * (c * r)
    have hst : (q : R) + c * ((q * r : ℕ) : R) ^ 2 = q * t := by simp only [t]; push_cast; ring
    have hpk : span {((q * r : ℕ) : R) ^ (k + 1)} * I =
        span {(q : R)} * (span {(r : R) * ((q * r : ℕ) : R) ^ k} * I) := by
      rw [← mul_assoc, span_singleton_mul_span_singleton, pow_succ]
      push_cast
      ring_nf
    by_cases hq0 : (q : R) = 0
    · -- Then `p = 0` in `R`, so `I = ⊥` and `u = 1`.
      rw [show u - 1 = 0 by simpa [hq0] using hI hu]
      exact zero_mem _
    rw [hst, hpk, mem_span_singleton_mul] at h
    obtain ⟨z, hz, hzq⟩ := h
    rw [show (u - 1) * (q * t) = q * ((u - 1) * t) by ring] at hzq
    rw [mul_left_cancel₀ hq0 hzq] at hz
    have hcop : IsCoprime (((q * r : ℕ) : R) ^ k) t :=
      (isCoprime_one_right.add_mul_left_right _).pow_left
    refine mem_span_singleton_mul_of_mul_mem hu hcop (mul_mono_left ?_ hz)
    exact span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)

end CommRing

end Ideal
