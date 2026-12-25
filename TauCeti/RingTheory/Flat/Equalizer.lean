/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic

/-!
# Tensoring on the right with a flat module preserves equalizers

Mathlib's `Module.Flat.eqLocus_lTensor_eq` describes the equalizer of two linear maps tensored with
a flat module on the left. This file has the version for tensoring on the right.

## Main results

* `Module.Flat.eqLocus_rTensor_eq`: if `P` is flat over `R`, and `f` and `g` are linear maps over an
  `R`-algebra, then the equalizer of `f ⊗ id` and `g ⊗ id` on `M ⊗[R] P` is the image of the tensor
  product of the equalizer of `f` and `g` with `P`.
-/

public section

open TensorProduct

variable (R : Type*) {A : Type*} [CommRing R] [Semiring A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  (P : Type*) [AddCommGroup P] [Module R P]

/-- Let `A` be an algebra over a commutative ring `R`, let `f` and `g` be `A`-linear maps `M → N`,
and let `P` be a flat `R`-module. The equalizer of `f ⊗ id` and `g ⊗ id` on `M ⊗[R] P` is the image
of the tensor product of the equalizer of `f` and `g` with `P`. -/
theorem Module.Flat.eqLocus_rTensor_eq [Module.Flat R P] (f g : M →ₗ[A] N) :
    LinearMap.eqLocus (AlgebraTensorModule.rTensor R P f) (AlgebraTensorModule.rTensor R P g) =
      LinearMap.range (AlgebraTensorModule.rTensor R P (LinearMap.eqLocus f g).subtype) := by
  -- An algebra over a ring has negatives.
  let : Ring A := Algebra.semiringToRing R
  rw [LinearMap.eqLocus_eq_ker_sub, LinearMap.eqLocus_eq_ker_sub, ← map_sub, ← LinearMap.exact_iff,
    AlgebraTensorModule.coe_rTensor, AlgebraTensorModule.coe_rTensor]
  refine Module.Flat.rTensor_exact P ?_
  rw [LinearMap.coe_restrictScalars, LinearMap.coe_restrictScalars]
  exact LinearMap.exact_subtype_ker_map (f - g)
