/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Continuous homomorphisms of unit groups

A continuous monoid homomorphism `f : M →ₜ* N` induces the continuous homomorphism
`Units.map f : Mˣ →ₜ* Nˣ` of unit groups, continuous by Mathlib's `Continuous.units_map`. Mathlib
bundles the induced map only for continuous multiplicative equivalences
(`Units.mapContinuousMulEquiv`).

## Main definitions

* `ContinuousMonoidHom.unitsVal`: a units-valued homomorphism viewed in the ambient monoid.
* `ContinuousMonoidHom.unitsMap`: the continuous homomorphism of unit groups induced by a
  continuous monoid homomorphism.
* `Int.unitsCast` sends signs continuously to the units of a ring with a topology.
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

namespace Int
variable (R : Type*) [Ring R] [TopologicalSpace R]

/-- The continuous cast of integer units into the units of a ring. -/
def unitsCast : ℤˣ →ₜ* Rˣ :=
  (⟨(castRingHom R).toMonoidHom, continuous_of_discreteTopology⟩ : ℤ →ₜ* R).unitsMap

@[simp] theorem coe_unitsCast (u : ℤˣ) : (unitsCast R u : R) = (u : ℤ) := by
  simp [unitsCast]

@[simp] theorem unitsCast_neg_one : unitsCast R (-1) = -1 := Units.ext (by simp)

variable [NeZero (2 : R)]
@[simp] theorem unitsCast_eq_one_iff {u : ℤˣ} : unitsCast R u = 1 ↔ u = 1 := by
  simpa only [Units.ext_iff, coe_unitsCast, Units.coe_map, RingHom.coe_toMonoidHom,
    coe_castRingHom, NeZero.ne (2 : R), or_false] using unitsMap_castRingHom_eq_one_iff (R := R) u

/-- The images of the two signs are distinct when two is nonzero. -/
theorem unitsCast_injective : Function.Injective (unitsCast R) :=
  (injective_iff_map_eq_one' _).mpr fun _ ↦ unitsCast_eq_one_iff R

@[simp] theorem unitsCast_eq_neg_one_iff {u : ℤˣ} : unitsCast R u = -1 ↔ u = -1 := by
  rw [← unitsCast_neg_one, (unitsCast_injective R).eq_iff]

/-- Casting a continuous sign character into a ring where two is nonzero preserves its kernel. -/
theorem ker_unitsCast_comp {G : Type*} [Group G] [TopologicalSpace G]
    (f : G →ₜ* ℤˣ) : ((unitsCast R).comp f : G →* Rˣ).ker = f.toMonoidHom.ker := by
  rw [ContinuousMonoidHom.toMonoidHom_comp, ContinuousMonoidHom.coe_toMonoidHom]
  exact MonoidHom.ker_comp_of_injective _ _ (unitsCast_injective R)

end Int
