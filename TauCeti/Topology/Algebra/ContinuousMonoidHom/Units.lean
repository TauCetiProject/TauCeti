/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid

/-!
# Continuous homomorphisms of unit groups

A continuous monoid homomorphism `f : M →ₜ* N` induces the continuous homomorphism
`Units.map f : Mˣ →ₜ* Nˣ` of unit groups, continuous by Mathlib's `Continuous.units_map`. Mathlib
bundles the induced map only for continuous multiplicative equivalences
(`Units.mapContinuousMulEquiv`).

## Main declarations

* `ContinuousMonoidHom.unitsVal`: a units-valued homomorphism viewed in the ambient monoid.
* `ContinuousMonoidHom.continuous_unitsVal_comp_subtype`: continuity on submonoids.
* `ContinuousMonoidHom.unitsMap`: the continuous homomorphism of unit groups induced by a
  continuous monoid homomorphism.
-/

public section

namespace ContinuousMonoidHom

variable {M N : Type*} [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]

/-- A continuous homomorphism into the units of a monoid, viewed in the monoid itself. -/
def unitsVal (χ : M →ₜ* Nˣ) : M →ₜ* N :=
  ⟨(Units.coeHom N).comp χ.toMonoidHom, Units.continuous_val.comp χ.continuous⟩

@[simp]
theorem unitsVal_apply (χ : M →ₜ* Nˣ) (x : M) : χ.unitsVal x = (χ x : N) :=
  (rfl)

/-- Restricting a continuous units-valued homomorphism to a submonoid and viewing its
values in the ambient monoid gives a continuous monoid homomorphism. -/
theorem continuous_unitsVal_comp_subtype (κ : M →ₜ* Nˣ)
    {A : Type*} [SetLike A M] [SubmonoidClass A M] {H : A} :
    Continuous ((Units.coeHom N).comp (κ.toMonoidHom.comp (SubmonoidClass.subtype H))) :=
  κ.unitsVal.continuous.comp continuous_subtypeVal

@[simp]
theorem unitsVal_one : (1 : M →ₜ* Nˣ).unitsVal = 1 := by
  ext x
  simp

/-- A continuous homomorphism into units is determined by its values in the ambient monoid. -/
theorem unitsVal_injective : Function.Injective (unitsVal (M := M) (N := N)) :=
  fun χ ψ h ↦ ContinuousMonoidHom.ext fun x ↦ Units.ext (by simpa using congr($h x))

@[simp]
theorem unitsVal_inj {χ ψ : M →ₜ* Nˣ} : χ.unitsVal = ψ.unitsVal ↔ χ = ψ :=
  unitsVal_injective.eq_iff

/-- Forgetting the units preserves and reflects triviality. -/
@[simp]
theorem unitsVal_eq_one {χ : M →ₜ* Nˣ} : χ.unitsVal = 1 ↔ χ = 1 := by
  rw [← unitsVal_one, unitsVal_inj]

/-- The continuous homomorphism `Units.map f : Mˣ →ₜ* Nˣ` of unit groups induced by a continuous
monoid homomorphism `f : M →ₜ* N`. -/
def unitsMap (f : M →ₜ* N) : Mˣ →ₜ* Nˣ :=
  ⟨Units.map (f : M →* N), Continuous.units_map _ (map_continuous f)⟩

@[simp]
theorem coe_unitsMap_apply (f : M →ₜ* N) (u : Mˣ) : (f.unitsMap u : N) = f u :=
  (rfl)

end ContinuousMonoidHom
