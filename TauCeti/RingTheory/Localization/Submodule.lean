/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Submodule

/-!
# Ideals as submodules of an algebra

For an algebra `S` over a commutative semiring `R`, Mathlib's `IsLocalization.coeSubmodule S I` is
the image in `S` of an ideal `I` of `R`, as an `R`-submodule. Multiplying a submodule of `S` by
this image is the same as letting `I` act on it (`IsLocalization.coeSubmodule_mul_eq_smul`).
-/

public section

namespace IsLocalization

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Multiplying a submodule of an algebra by the image of an ideal of the base ring is the action
of the ideal on the submodule. -/
theorem coeSubmodule_mul_eq_smul (I : Ideal R) (N : Submodule R S) :
    coeSubmodule S I * N = I • N :=
  -- Mathlib defines the algebra map from ideals of `R` to submodules of `S` by the same formula
  -- as `coeSubmodule`, so this is the defining equation of that algebra structure.
  (Algebra.smul_def I N).symm

end IsLocalization
