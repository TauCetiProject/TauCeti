/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended

/-!
# The affine deformation parameter

The extended Rees algebra lies over the affine line via the homomorphism sending the
polynomial variable to the deformation parameter. This homomorphism is injective and the
parameter acts regularly, even when the base ring has zero divisors.

Adapted from `structureMap` and `parameter_isSMulRegular` in Paul-Lez/GromovWitten,
[Cones/DeformationSpace.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpace.lean)
(Apache-2.0).
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Multiplication by the deformation parameter is injective in the extended Rees algebra. -/
theorem tInv_isSMulRegular : IsSMulRegular I.extendedReesAlgebra (tInv I) := by
  intro x y h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  simp only [smul_eq_mul, Subalgebra.coe_mul, coe_tInv] at he
  exact (isUnit_T (-1)).mul_left_cancel he

/-- The structure map of the affine deformation to the parameter line. -/
noncomputable def structureMap : Polynomial R →ₐ[R] I.extendedReesAlgebra :=
  Polynomial.aeval (tInv I)

/-- The affine coordinate maps to the deformation parameter. -/
@[simp]
theorem structureMap_X : structureMap I Polynomial.X = tInv I :=
  Polynomial.aeval_X _

/-- The structure map is injective because its composite with the Laurent inclusion is
polynomial inclusion followed by inversion of Laurent exponents. -/
theorem structureMap_injective : Function.Injective (structureMap I) := by
  have he : I.extendedReesAlgebra.val.comp (structureMap I) =
      (invert (R := R)).toAlgHom.comp Polynomial.toLaurentAlg := by
    apply Polynomial.algHom_ext
    simp [structureMap_X, coe_tInv]
  intro x y h
  apply Polynomial.toLaurent_injective
  apply (invert (R := R)).injective
  exact (congrFun (congrArg DFunLike.coe he) x).symm.trans
    ((congrArg Subtype.val h).trans (congrFun (congrArg DFunLike.coe he) y))

end Ideal.extendedReesAlgebra
