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

Reduction on a product of copies of a local ring is a surjective semilinear map. For a finite
product its kernel is the maximal ideal times the whole module, so taking inverse images under
reduction identifies residue subspaces with the submodules containing that ideal multiple.
-/

public section

open scoped Pointwise

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*}

/-- The coordinatewise residue map on a product of copies of a commutative local ring. -/
def residuePi (R ι : Type*) [CommRing R] [IsLocalRing R] :
    (ι → R) →ₛₗ[residue R] (ι → ResidueField R) where
  toFun x := residue R ∘ x
  map_add' x y := funext fun i ↦ map_add (residue R) (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul (residue R) a (x i)

/-- Coordinatewise reduction applies the residue homomorphism in each coordinate. -/
@[simp]
theorem residuePi_apply (x : ι → R) (i : ι) : residuePi R ι x i = residue R (x i) := (rfl)

/-- As a function, coordinatewise reduction is postcomposition with the residue homomorphism. -/
theorem coe_residuePi : ⇑(residuePi R ι) = (residue R ∘ ·) := (rfl)

/-- Every residue vector has a lift. -/
theorem residuePi_surjective : Function.Surjective (residuePi R ι) :=
  residue_surjective.comp_left

/-- A finite vector reduces to zero precisely when it belongs to the maximal ideal multiple
of the coordinate module. -/
@[simp]
theorem ker_residuePi [Finite ι] : LinearMap.ker (residuePi R ι) = maximalIdeal R • ⊤ := by
  rw [Submodule.smul_top_eq_pi]
  ext x
  simp [LinearMap.mem_ker, funext_iff, residue_eq_zero_iff]

end IsLocalRing
