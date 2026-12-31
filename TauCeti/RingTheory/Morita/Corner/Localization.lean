/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import TauCeti.RingTheory.Morita.Corner.Exact

/-!
# Serre localization at an idempotent

For any idempotent `e` in a ring `A`, the functor `M ↦ eM` exhibits the category of left
`eAe`-modules as the Serre quotient of left `A`-modules by the modules annihilated by `e`.
This lets one isolate the part of a module category seen by a chosen set of idempotents.

The right adjoint in `IsIdempotentElem.cornerCoindAdjunction` is fully faithful.
Exactness of the corner functor then gives the localization by Mathlib's
`CategoryTheory.Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint`.
-/

public section

open CategoryTheory

universe v u

namespace IsIdempotentElem

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- Taking the corner realizes the Serre quotient by the modules annihilated by `e`. -/
instance isLocalization_cornerFunctor :
    he.cornerFunctor.{max u v}.IsLocalization he.cornerFunctor.kernel.isoModSerre :=
  Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint he.cornerCoindAdjunction

end IsIdempotentElem
