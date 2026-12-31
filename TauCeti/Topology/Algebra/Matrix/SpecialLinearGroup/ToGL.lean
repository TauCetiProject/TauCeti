/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The inclusion of the special linear group as a continuous homomorphism

The inclusion `SL n R → GL n R` over a topological commutative ring, as a continuous homomorphism.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- The inclusion of `SL(n, R)` into the general linear group, as a continuous homomorphism. -/
def toGLContinuousMonoidHom : SpecialLinearGroup n R →ₜ* GL n R :=
  ⟨toGL, continuous_toGL⟩

/-- The continuous inclusion into the general linear group is `SpecialLinearGroup.toGL`. -/
@[simp]
theorem coe_toGLContinuousMonoidHom :
    ⇑(toGLContinuousMonoidHom : SpecialLinearGroup n R →ₜ* GL n R) = toGL :=
  (rfl)

/-- The homomorphism underlying the continuous inclusion into the general linear group is
`SpecialLinearGroup.toGL`. -/
@[simp]
theorem toMonoidHom_toGLContinuousMonoidHom :
    ((toGLContinuousMonoidHom : SpecialLinearGroup n R →ₜ* GL n R) :
      SpecialLinearGroup n R →* GL n R) = toGL :=
  (rfl)

end Matrix.SpecialLinearGroup
