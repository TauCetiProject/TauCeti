/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite

/-!
# Units along ring homomorphisms

A surjective ring homomorphism whose kernel consists of nilpotent elements reflects units
(`RingHom.isLocalHom_of_surjective_of_isNilpotent_ker`, and
`RingHom.isLocalHom_of_surjective_of_isNilpotent_ker'` for a nilpotent kernel ideal); the
rings need not be commutative. Here unit reflection is Mathlib's `IsLocalHom`; neither ring is
required to be local. If the target is local, so is the source
(`RingHom.isLocalRing_of_surjective_of_isNilpotent_ker`, and
`RingHom.isLocalRing_of_surjective_of_isNilpotent_ker'` for a nilpotent kernel ideal). Surjectivity
is not needed when every unit of the target has finite order, for instance when the target is an
algebraic extension of a finite field; then it is enough that the kernel lies in the Jacobson
radical (`RingHom.isLocalHom_of_isMulTorsion_units_of_ker_le_jacobson`).

Together with Mathlib's kernel containment for unit-reflecting maps, this allows unit reflection
to propagate through inverse systems with locally nilpotent transition kernels. Elementwise
nilpotence suffices, without a uniform exponent.

A homomorphism from a local ring to a nontrivial ring need not reflect units, but an element with
the same image as a unit is a unit (`RingHom.isUnit_of_map_eq_map`). Hence, if the source is
commutative and a nonunit `p` of it becomes a unit `π` in the target, an equation
`π ^ a * f u = f b * π ^ e` with `u` a unit forces `e ≤ a` (`RingHom.le_of_zpow_mul_map_eq`).

A surjective map out of a semilocal ring (one with finitely many maximal ideals) is surjective
on units. This is the semilocal counterpart of Mathlib's
`IsLocalRing.surjective_units_map_of_local_ringHom`; it needs no unit reflection. By the Chinese
remainder theorem a lift of a unit can be corrected by an element of the kernel so that it avoids
every maximal ideal.

A surjective unit-reflecting map is `|ker f|`-to-one on units
(`RingHom.natCard_units_eq_natCard_ker_mul`): the units are exactly the preimage of the units, and
every fibre of the underlying additive map is a coset of the kernel. Applied to the matrix ring
this counts the general linear group over `ℤ/pᵏ` from that over `𝔽_p`.

For a surjection of local rings `A → A'`, the image of the maximal ideal of `A` has radical the
maximal ideal of `A'` (`TauCeti.IsLocalRing.radical_map_maximalIdeal_of_surjective`): the closed
point of `Spec A'` is the only point over the closed point of `Spec A`. The quotient map
`A → A ⧸ I` is the basic case (`TauCeti.IsLocalRing.radical_map_maximalIdeal_quotient`). For
composable homomorphisms of local rings `A → A' → A''` with this property for `A → A'`, it holds
for `A' → A''` exactly when it holds for `A → A''`
(`TauCeti.IsLocalRing.radical_map_maximalIdeal_iff_of_isScalarTower`).

A homomorphism of local rings that reaches every residue class of its target is local
(`IsLocalHom.of_forall_exists_sub_mem_maximalIdeal`): its composite with the residue map is a
surjection onto a field, whose kernel can only be the maximal ideal. So is every homomorphism from a
local ring to a local ring with finite residue field (`RingHom.isLocalHom_of_finite_residueField`).

Along a local homomorphism to a commutative local ring only the unit ideal extends to the unit ideal
(`RingHom.map_eq_top_iff_of_isLocalHom`). Hence, in a commutative square
`ψ ∘ f = e ∘ φ` with `e` such a homomorphism, an ideal extends to the unit ideal along `ψ ∘ f`
exactly when it does so along `φ` (`TauCeti.IsLocalRing.map_map_eq_top_iff_of_isLocalHom`).
-/

public section

namespace RingHom

/-- A surjective ring homomorphism with elementwise nilpotent kernel reflects units.
No uniform nilpotence exponent is required, and the rings need not be commutative: the kernel lies
in the Jacobson radical (`TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul`), so
`TauCeti.Ring.isLocalHom_of_ker_le_jacobson` applies. -/
theorem isLocalHom_of_surjective_of_isNilpotent_ker {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hnil : ∀ x, f x = 0 → IsNilpotent x) :
    IsLocalHom f :=
  TauCeti.Ring.isLocalHom_of_ker_le_jacobson hf fun x hx =>
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y =>
      hnil _ (by simp [(mem_ker).1 hx])

/-- A surjective ring homomorphism whose kernel is a nilpotent ideal reflects units. This is
`RingHom.isLocalHom_of_surjective_of_isNilpotent_ker` with a uniform nilpotence exponent for the
kernel. -/
theorem isLocalHom_of_surjective_of_isNilpotent_ker' {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hnil : IsNilpotent (ker f)) : IsLocalHom f :=
  let ⟨n, hn⟩ := hnil
  f.isLocalHom_of_surjective_of_isNilpotent_ker hf fun x hx =>
    ⟨n, by simpa [hn] using Ideal.pow_mem_pow (mem_ker.mpr hx) n⟩

/-- A ring homomorphism whose kernel lies in the Jacobson radical reflects units when every unit of
its target has finite order: a power of a preimage of a unit differs from `1` by an element of the
kernel. The homomorphism need not be surjective; for instance, it may be the reduction of `ℤ_ℓ` to
an algebraic closure of `𝔽_ℓ`. For surjective homomorphisms see
`TauCeti.Ring.isLocalHom_of_ker_le_jacobson`, which needs no condition on the units. -/
theorem isLocalHom_of_isMulTorsion_units_of_ker_le_jacobson {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (ht : IsMulTorsion Sˣ) (hf : ker f ≤ Ring.jacobson R) :
    IsLocalHom f where
  map_nonunit a ha := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
      (ha.unit_spec ▸ Units.isOfFinOrder_val.2 (ht ha.unit))
    have h : a ^ n - 1 ∈ ker f := by rw [mem_ker, map_sub, map_pow, hpow, map_one, sub_self]
    have h1 := (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (hf h)).2 isUnit_one
    exact (isUnit_pow_iff hn.ne').1 (by simpa using h1)

/-- A ring with a surjective homomorphism onto a local ring whose kernel consists of nilpotent
elements is local. For instance, a ring is local when it surjects onto a field with nilpotent
kernel; that kernel is then its maximal ideal (`IsLocalRing.ker_eq_maximalIdeal`). -/
theorem isLocalRing_of_surjective_of_isNilpotent_ker {R S : Type*} [Ring R] [Ring S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ x, f x = 0 → IsNilpotent x) : IsLocalRing R :=
  have := f.isLocalHom_of_surjective_of_isNilpotent_ker hf hnil
  f.domain_isLocalRing

/-- A ring with a surjective homomorphism onto a local ring whose kernel is a nilpotent ideal is
local. This is `RingHom.isLocalRing_of_surjective_of_isNilpotent_ker` with a uniform nilpotence
exponent for the kernel. -/
theorem isLocalRing_of_surjective_of_isNilpotent_ker' {R S : Type*} [Ring R] [Ring S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) (hnil : IsNilpotent (ker f)) :
    IsLocalRing R :=
  have := f.isLocalHom_of_surjective_of_isNilpotent_ker' hf hnil
  f.domain_isLocalRing

/-- An element of a local ring with the same image as a unit in a nontrivial ring is a unit. -/
theorem isUnit_of_map_eq_map {R S : Type*} [Ring R] [IsLocalRing R] [Ring S] [Nontrivial S]
    (f : R →+* S) {a b : R} (ha : IsUnit a) (h : f a = f b) : IsUnit b := by
  rw [← add_sub_cancel a b]
  refine TauCeti.isUnit_add_of_isUnit_of_not_isUnit ha fun hd ↦ ?_
  simpa [h] using hd.map f

/-- Let `p` be a nonunit of a commutative local ring that maps to a unit `π` of a ring. If
`π ^ a * f u = f b * π ^ e` for a unit `u`, then `e ≤ a`. -/
theorem le_of_zpow_mul_map_eq {R S : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Nontrivial S]
    (f : R →+* S) {p : R} (hp : ¬IsUnit p) {π : Sˣ} (hπ : (π : S) = f p) {a e : ℤ} {u b : R}
    (hu : IsUnit u) (h : (π ^ a : Sˣ) * f u = f b * (π ^ e : Sˣ)) : e ≤ a := by
  -- Otherwise `f u = f (p ^ n * b)` for `n = e - a > 0`.
  by_contra! hlt
  have hcomm : Commute (f b) (π ^ e : Sˣ) :=
    Commute.units_zpow_right (hπ ▸ (Commute.all b p).map f) e
  have hpow : f (p ^ (e - a).toNat) = (π ^ (e - a) : Sˣ) :=
    TauCeti.map_pow_toNat_eq_val_zpow f hπ.symm (by omega)
  have hfu : f u = f (p ^ (e - a).toNat * b) := by
    rw [map_mul, hpow, ← (π ^ a).mul_right_inj, h, hcomm.eq, ← mul_assoc,
      ← Units.val_zpow_eq_val_zpow_mul_val_zpow_sub]
  exact hp ((isUnit_pow_iff (by omega)).mp
    (isUnit_of_mul_isUnit_left (f.isUnit_of_map_eq_map hu hfu)))

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A surjective ring homomorphism out of a semilocal ring is surjective on units. -/
theorem surjective_units_map_of_surjective [_root_.Finite (MaximalSpectrum R)] (f : R →+* S)
    (hf : Function.Surjective f) : Function.Surjective (Units.map f.toMonoidHom) := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum R)
  intro u
  obtain ⟨a, ha⟩ := hf u
  obtain ⟨c, hc⟩ := hf ↑u⁻¹
  -- Write `1 = k + b` with `k ∈ ker f` and `b` in every maximal ideal not containing `ker f`.
  let s : Finset (MaximalSpectrum R) := {P | ¬ker f ≤ P.asIdeal}
  have hs : ker f ⊔ ⨅ P ∈ s, P.asIdeal = ⊤ := Ideal.sup_iInf_eq_top fun P hP ↦ by
    by_contra hne
    exact (Finset.mem_filter.mp hP).2
      (le_sup_left.trans_eq (P.isMaximal.eq_of_le hne le_sup_right).symm)
  obtain ⟨k, hk, b, hb, hkb⟩ := Submodule.mem_sup.mp (hs ▸ Submodule.mem_top (x := (1 : R)))
  -- The lift `a * b + k` of `u` lies in no maximal ideal `P`.
  have hunit : IsUnit (a * b + k) := by
    by_contra h
    obtain ⟨P, hP, haP⟩ := exists_max_ideal_of_mem_nonunits h
    refine hP.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    by_cases hkP : ker f ≤ P
    · -- Modulo `P` the lift is congruent to `a`, which is invertible modulo `ker f`.
      have hac : a * c - 1 ∈ ker f := by simp [mem_ker, ha, hc]
      rw [show (1 : R) = c * (a * b + k) + (a * c - c) * k - (a * c - 1) by
        linear_combination (-(a * c)) * hkb]
      exact P.sub_mem (P.add_mem (P.mul_mem_left _ haP) (P.mul_mem_left _ (hkP hk))) (hkP hac)
    · -- Modulo `P` the lift is congruent to `1`.
      have hbP : b ∈ P := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hb ⟨P, hP⟩) (by simpa [s])
      rw [show (1 : R) = (a * b + k) + (1 - a) * b by linear_combination -hkb]
      exact P.add_mem haP (P.mul_mem_left _ hbP)
  have hfb : f b = 1 := by simpa [mem_ker.mp hk] using congrArg f hkb
  exact ⟨hunit.unit, Units.ext (by simp [ha, hfb, mem_ker.mp hk])⟩

/-- **Units along a surjective local homomorphism.** If `f : R →+* S` is surjective and reflects
units, then `|Rˣ| = |ker f| · |Sˣ|`: the units of `R` are the preimage of the units of `S`, and
each fibre of `f` is a coset of its kernel. The rings need not be commutative, so this applies to
matrix rings. As an identity of `Nat.card`s it also holds when the rings are infinite. -/
theorem natCard_units_eq_natCard_ker_mul {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    [IsLocalHom f] (hf : Function.Surjective f) :
    Nat.card Rˣ = Nat.card (ker f) * Nat.card Sˣ := by
  have hS : Nat.card Sˣ = Nat.card {y : S | IsUnit y} :=
    Nat.card_congr <| Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans <|
      Equiv.subtypeEquivRight fun y ↦ IsUnit.mem_submonoid_iff y
  have hker : Nat.card (ker f) = Nat.card (f : R →+ S).ker :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun x ↦ by simp [mem_ker]
  rw [hS, hker, mul_comm, ← AddMonoidHom.natCard_preimage_of_surjective (f : R →+ S) hf]
  exact Nat.card_congr <| Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans <|
    Equiv.subtypeEquivRight fun x ↦ by simp [IsUnit.mem_submonoid_iff, isUnit_map_iff]

/-- An ideal extends to the unit ideal along a local homomorphism to a commutative local ring if and
only if it is the unit ideal. -/
@[simp]
theorem map_eq_top_iff_of_isLocalHom {V W : Type*} [Semiring V] [CommSemiring W] [IsLocalRing W]
    (e : V →+* W) [IsLocalHom e] {J : Ideal V} : J.map e = ⊤ ↔ J = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hJ ↦ ?_, fun h ↦ by rw [h, Ideal.map_top]⟩
  -- A proper ideal contains no unit, and `e` reflects units.
  have hle : J.map e ≤ IsLocalRing.maximalIdeal W := Ideal.map_le_iff_le_comap.mpr fun x hx ↦
    Ideal.mem_comap.mpr <| (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
      hJ (J.eq_top_of_isUnit_mem hx (isUnit_of_map_unit e x hu))
  exact (IsLocalRing.maximalIdeal.isMaximal W).ne_top (top_le_iff.mp (h ▸ hle))

end RingHom

namespace TauCeti.IsLocalRing

variable {A A' : Type*} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
  [Algebra A A']

/-- For a surjection of local rings `A → A'`, the closed point is the only point of `Spec A'`
over the closed point of `Spec A`. -/
theorem radical_map_maximalIdeal_of_surjective (hf : Function.Surjective (algebraMap A A')) :
    ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical =
      IsLocalRing.maximalIdeal A' := by
  rw [IsLocalRing.map_maximalIdeal_of_surjective _ hf]
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical

/-- For an ideal `I` of `A` with `A ⧸ I` local, the closed point is the only point of
`Spec (A ⧸ I)` over the closed point of `Spec A`. -/
theorem radical_map_maximalIdeal_quotient (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    ((IsLocalRing.maximalIdeal A).map (algebraMap A (A ⧸ I))).radical =
      IsLocalRing.maximalIdeal (A ⧸ I) :=
  radical_map_maximalIdeal_of_surjective (by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective)

/-- Let `A → A' → A''` be homomorphisms of local rings such that the closed point is the only
point of `Spec A'` over the closed point of `Spec A`. Then the closed point is the only point of
`Spec A''` over the closed point of `Spec A'` if and only if it is the only point of `Spec A''`
over the closed point of `Spec A`. -/
theorem radical_map_maximalIdeal_iff_of_isScalarTower {A'' : Type*} [CommRing A'']
    [IsLocalRing A''] [Algebra A' A''] [Algebra A A''] [IsScalarTower A A' A'']
    (h : ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical =
      IsLocalRing.maximalIdeal A') :
    ((IsLocalRing.maximalIdeal A').map (algebraMap A' A'')).radical =
        IsLocalRing.maximalIdeal A'' ↔
      ((IsLocalRing.maximalIdeal A).map (algebraMap A A'')).radical =
        IsLocalRing.maximalIdeal A'' := by
  have hmap : (IsLocalRing.maximalIdeal A).map (algebraMap A A'') =
      ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).map (algebraMap A' A'') := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  suffices ((IsLocalRing.maximalIdeal A').map (algebraMap A' A'')).radical =
      ((IsLocalRing.maximalIdeal A).map (algebraMap A A'')).radical by rw [this]
  refine le_antisymm ?_ (Ideal.radical_mono (hmap ▸ Ideal.map_mono (h ▸ Ideal.le_radical)))
  calc ((IsLocalRing.maximalIdeal A').map (algebraMap A' A'')).radical
      = ((((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical).map
          (algebraMap A' A'')).radical := by rw [h]
    _ ≤ ((((IsLocalRing.maximalIdeal A).map (algebraMap A A')).map
          (algebraMap A' A'')).radical).radical := Ideal.radical_mono (Ideal.map_radical_le _)
    _ = ((IsLocalRing.maximalIdeal A).map (algebraMap A A'')).radical := by
      rw [Ideal.radical_idem, hmap]

/-- In a commutative square `ψ ∘ f = e ∘ φ` of ring homomorphisms with `e` a local homomorphism to
a commutative local ring, an ideal `I` extends to the unit ideal along `ψ ∘ f` if and only if it
extends to the unit ideal along `φ`. -/
theorem map_map_eq_top_iff_of_isLocalHom {R S V W : Type*} [Semiring R] [Semiring S]
    [Semiring V] [CommSemiring W] [IsLocalRing W] {f : R →+* S} {φ : R →+* V}
    {e : V →+* W} {ψ : S →+* W} [IsLocalHom e] (h : ψ.comp f = e.comp φ) {I : Ideal R} :
    (I.map f).map ψ = ⊤ ↔ I.map φ = ⊤ := by
  rw [Ideal.map_map, h, ← Ideal.map_map, e.map_eq_top_iff_of_isLocalHom]

end TauCeti.IsLocalRing

/-- A ring homomorphism between local rings is local as soon as every element of the target is
congruent modulo the maximal ideal to an element of the image. -/
theorem IsLocalHom.of_forall_exists_sub_mem_maximalIdeal {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] {f : R →+* S}
    (h : ∀ s, ∃ r, s - f r ∈ IsLocalRing.maximalIdeal S) : IsLocalHom f := by
  have : IsLocalHom ((IsLocalRing.residue S).comp f) := .of_surjective _ fun y ↦ by
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, hr⟩ := h s
    refine ⟨r, (sub_eq_zero.1 ?_).symm⟩
    rwa [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact isLocalHom_of_comp f (IsLocalRing.residue S)

/-- Every ring homomorphism `f` from a local ring to a local ring with finite residue field is a
local homomorphism. -/
theorem RingHom.isLocalHom_of_finite_residueField {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [_root_.Finite (IsLocalRing.ResidueField S)] (f : R →+* S) :
    IsLocalHom f := by
  -- The residue field of `S` is finite, hence integral, over `R`.
  let := ((IsLocalRing.residue S).comp f).toAlgebra
  have : IsLocalHom ((IsLocalRing.residue S).comp f) :=
    TauCeti.IsLocalRing.isLocalHom_algebraMap_of_isIntegral R (IsLocalRing.ResidueField S)
  exact isLocalHom_of_comp f (IsLocalRing.residue S)
