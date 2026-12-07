/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Ideal.Operations.Pi

/-!
# Coordinatewise reduction to the residue field

Reduction on a product of copies of a local ring `R` is a surjective semilinear map
`IsLocalRing.residuePi R ι : (ι → R) →ₛₗ[residue R] (ι → ResidueField R)`. For a finite product
its kernel is `𝔪 • ⊤`, so inverse images under reduction identify residue subspaces with the
submodules containing `𝔪 • ⊤`.

## Main results

* `IsLocalRing.residuePi`: coordinatewise reduction, as a semilinear map.
* `IsLocalRing.residuePi_surjective`: it is surjective.
* `IsLocalRing.ker_residuePi`: for finite `ι`, its kernel is `maximalIdeal R • ⊤`.

## Provenance

* sqrt-of-2, [Tau Ceti PR #51046](https://github.com/TauCetiProject/TauCeti/pull/51046):
  earlier formalization of this map, whose approach is followed here.
-/

public section

open scoped Pointwise

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*}

variable (R ι) in
/-- The coordinatewise residue map on a product of copies of a commutative local ring. -/
def residuePi : (ι → R) →ₛₗ[residue R] (ι → ResidueField R) where
  toFun x := residue R ∘ x
  map_add' x y := funext fun i ↦ map_add (residue R) (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul (residue R) a (x i)

/-- Coordinatewise reduction applies the residue homomorphism in each coordinate. -/
@[simp]
theorem residuePi_apply (x : ι → R) (i : ι) : residuePi R ι x i = residue R (x i) := (rfl)

/-- As a function, coordinatewise reduction is postcomposition with the residue homomorphism. -/
theorem coe_residuePi : ⇑(residuePi R ι) = (residue R ∘ ·) := (rfl)

/-- Every vector over the residue field lifts. -/
theorem residuePi_surjective : Function.Surjective (residuePi R ι) :=
  residue_surjective.comp_left

/-- A vector with finitely many coordinates reduces to zero exactly when it lies in
`maximalIdeal R • ⊤`. -/
@[simp]
theorem ker_residuePi [Finite ι] : LinearMap.ker (residuePi R ι) = maximalIdeal R • ⊤ := by
  rw [Submodule.smul_top_eq_pi]
  ext x
  simp [LinearMap.mem_ker, funext_iff, residue_eq_zero_iff]

end IsLocalRing
