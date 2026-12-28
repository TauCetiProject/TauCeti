/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The determinant as a continuous homomorphism

The determinant `GL n R → Rˣ` over a topological commutative ring, as a continuous homomorphism.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

variable (n R) in
/-- The determinant of the general linear group as a continuous homomorphism to the units. -/
noncomputable def continuousDet : GL n R →ₜ* Rˣ := ⟨det, GeneralLinearGroup.continuous_det⟩

/-- The continuous determinant evaluates to the determinant. -/
@[simp]
theorem continuousDet_apply (g : GL n R) : continuousDet n R g = det g := (rfl)

end Matrix.GeneralLinearGroup
