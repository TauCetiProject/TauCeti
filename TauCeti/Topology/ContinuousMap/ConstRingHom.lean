/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Constant functions as a ring homomorphism

For a topological semiring `R`, not necessarily commutative, `ContinuousMap.constRingHom X R` is
the ring homomorphism `R →+* C(X, R)` taking an element to the constant function with that value.
Mathlib's `ContinuousMap.C` is the algebra map from a commutative semiring of scalars.
-/

public section

namespace ContinuousMap

variable (X R : Type*) [TopologicalSpace X] [Semiring R] [TopologicalSpace R]
  [IsTopologicalSemiring R]

/-- The constant functions, as a ring homomorphism `R →+* C(X, R)`. -/
def constRingHom : R →+* C(X, R) where
  toFun := const X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X R}

@[simp]
theorem constRingHom_apply (r : R) (x : X) : constRingHom X R r x = r :=
  (rfl)

end ContinuousMap
