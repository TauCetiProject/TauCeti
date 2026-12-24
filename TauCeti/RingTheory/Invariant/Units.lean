/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Invariant.Defs

/-!
# The invariant units of an invariant extension

Let a group `G` act on a commutative ring `B` with invariant ring `A`, that is, `A → B` is injective
and every element of `B` fixed by `G` comes from `A` (`Algebra.IsInvariant A B G`). Then the units of
`B` fixed by `G` are the units of `A`: a fixed unit and its inverse both come from `A`. In terms of
the representation of `G` on the `ℤ`-module `Bˣ`, the map `Aˣ → Bˣ` is an isomorphism onto the
invariants.

This applies to a Galois extension `L/F` of fields, and to the rings of integers `𝓞 F → 𝓞 L` of a
Galois extension of number fields.

## Main definitions

* `TauCeti.Algebra.IsInvariant.invariantsUnitsEquiv`: the invariants of `G` in `Bˣ` are `Aˣ`, as
  `ℤ`-modules.

## Main results

* `TauCeti.Algebra.IsInvariant.exists_unitsMap_eq`: a fixed unit of `B` comes from a unit of `A`.
* `TauCeti.Algebra.IsInvariant.coe_invariantsUnitsEquiv_symm_apply`,
  `TauCeti.Algebra.IsInvariant.unitsMap_invariantsUnitsEquiv_apply`: the isomorphism is the inverse
  of the map `Aˣ → Bˣ`.

## Implementation notes

The action of `G` on `Bˣ` is Mathlib's `Units.mulDistribMulActionRight`, which is not a global
instance. It is the action of `Gal(L/F)` on `(𝓞 L)ˣ`
(`NumberField.RingOfIntegers.unitsMulDistribMulAction`).
-/

public noncomputable section

open Representation

namespace TauCeti.Algebra.IsInvariant

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B] [Group G]
  [MulSemiringAction G B] [Algebra.IsInvariant A B G]

/-- A unit of `B` fixed by `G` comes from a unit of the invariant ring `A`. -/
theorem exists_unitsMap_eq {u : Bˣ} (hu : ∀ g : G, g • (u : B) = u) :
    ∃ v : Aˣ, Units.map (algebraMap A B : A →* B) v = u := by
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (u : B) hu
  obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) ((u⁻¹ : Bˣ) : B) fun g ↦ by
    refine u.isUnit.mul_left_cancel ?_
    nth_rw 1 [← hu g]
    rw [← smul_mul', Units.mul_inv, smul_one]
  have hab : a * b = 1 := FaithfulSMul.algebraMap_injective A B <| by
    rw [map_mul, ha, hb, Units.mul_inv, map_one]
  exact ⟨Units.mkOfMulEqOne a b hab, Units.ext (by simpa using ha)⟩

attribute [local instance] Units.mulDistribMulActionRight

variable [SMulCommClass G A B]

variable (A B G) in
/-- The map `Aˣ → Bˣ`, with values in the invariants of `G`. -/
private def unitsToInvariants : Additive Aˣ →ₗ[ℤ] (ofMulDistribMulAction G Bˣ).invariants :=
  (Units.map (algebraMap A B : A →* B)).toAdditive.toIntLinearMap.codRestrict _
    fun v ↦ (mem_invariants _ _).2 fun g ↦ Additive.toMul.injective <| Units.ext <| by simp

omit [FaithfulSMul A B] [Algebra.IsInvariant A B G] in
private theorem coe_unitsToInvariants_apply (v : Additive Aˣ) :
    (unitsToInvariants A B G v : Additive Bˣ) =
      Additive.ofMul (Units.map (algebraMap A B : A →* B) v.toMul) := by
  simp [unitsToInvariants]

private theorem bijective_unitsToInvariants : Function.Bijective (unitsToInvariants A B G) := by
  refine ⟨fun v w h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_unitsToInvariants_apply, coe_unitsToInvariants_apply] at h'
    exact Additive.toMul.injective <| Units.map_injective
      (FaithfulSMul.algebraMap_injective A B) (Additive.ofMul.injective h')
  · obtain ⟨v, hv⟩ := exists_unitsMap_eq (A := A) (G := G) (u := u.toMul) fun g ↦ by
      have h := (mem_invariants _ _).1 hu g
      rw [ofMulDistribMulAction_apply_apply] at h
      rw [← Units.coe_smul, ← toMul_ofMul (g • u.toMul), h]
    exact ⟨Additive.ofMul v, Subtype.ext <| by
      rw [coe_unitsToInvariants_apply, toMul_ofMul, hv, ofMul_toMul]⟩

variable (A B G) in
/-- **The units of `B` fixed by `G` are the units of the invariant ring `A`**, as `ℤ`-modules. The
inverse is the map `Aˣ → Bˣ`. -/
def invariantsUnitsEquiv : (ofMulDistribMulAction G Bˣ).invariants ≃ₗ[ℤ] Additive Aˣ :=
  (LinearEquiv.ofBijective _ bijective_unitsToInvariants).symm

/-- The inverse of `invariantsUnitsEquiv` is the map `Aˣ → Bˣ`. -/
@[simp]
theorem coe_invariantsUnitsEquiv_symm_apply (v : Additive Aˣ) :
    ((invariantsUnitsEquiv A B G).symm v : Additive Bˣ) =
      Additive.ofMul (Units.map (algebraMap A B : A →* B) v.toMul) := by
  rw [invariantsUnitsEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    coe_unitsToInvariants_apply]

/-- The unit of `A` given by `invariantsUnitsEquiv` maps to the invariant unit of `B` it came
from. -/
@[simp]
theorem unitsMap_invariantsUnitsEquiv_apply (u : (ofMulDistribMulAction G Bˣ).invariants) :
    Units.map (algebraMap A B : A →* B) (invariantsUnitsEquiv A B G u).toMul =
      (u : Additive Bˣ).toMul := by
  rw [← toMul_ofMul (Units.map _ _), ← coe_invariantsUnitsEquiv_symm_apply (G := G),
    LinearEquiv.symm_apply_apply]

end TauCeti.Algebra.IsInvariant
