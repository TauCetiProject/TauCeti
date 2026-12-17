/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Basic
import TauCeti.Data.SignType.Basic

/-!
# The sign of the determinant of a representation over an ordered ring

For a representation `ρ` of a monoid `G` over a linearly ordered commutative ring `R`, the sign
of the determinant of `ρ g` is multiplicative in `g` (`Representation.sign_det_mul`). When `G` is
a group, it squares to `1` (`Representation.sign_det_mul_self`), since `ρ g` is invertible. This
sign is the character by which `G` acts on the orientation line of the representation.
-/

public section

namespace Representation

variable {R G V : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V]
  [Module R V]

section Monoid

variable [Monoid G]

/-- The sign of the determinant of a representation over an ordered ring is multiplicative. -/
theorem sign_det_mul (ρ : Representation R G V) (g h : G) :
    (SignType.sign (LinearMap.det (ρ (g * h))) : ℤ) =
      SignType.sign (LinearMap.det (ρ g)) * SignType.sign (LinearMap.det (ρ h)) := by
  rw [map_mul, map_mul, sign_mul, SignType.coe_mul]

end Monoid

section Group

variable [Group G]

/-- The sign of the determinant of `ρ g` is `±1`, so it squares to `1`: `ρ g` is invertible, so
its determinant is nonzero. -/
theorem sign_det_mul_self (ρ : Representation R G V) (g : G) :
    (SignType.sign (LinearMap.det (ρ g)) : ℤ) * SignType.sign (LinearMap.det (ρ g)) = 1 := by
  have hdet : LinearMap.det (ρ g) ≠ 0 :=
    (LinearMap.isUnit_det _ ((Group.isUnit g).map ρ)).ne_zero
  exact TauCeti.coe_sign_mul_coe_sign_of_ne_zero hdet

end Group

end Representation
