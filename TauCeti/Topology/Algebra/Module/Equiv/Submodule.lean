/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# The continuous linear equivalence between equal submodules

Mathlib's `ContinuousLinearEquiv.ofEq p q h : p ≃L[R] q`, for equal submodules `p = q`, does not
change the underlying vector (`ContinuousLinearEquiv.coe_ofEq_apply`), the continuous counterpart
of `LinearEquiv.coe_ofEq_apply`.
-/

public section

namespace ContinuousLinearEquiv

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [TopologicalSpace M] [Module R M]

/-- `ContinuousLinearEquiv.ofEq` does not change the underlying vector. -/
@[simp]
theorem coe_ofEq_apply {p q : Submodule R M} (h : p = q) (x : p) :
    (ContinuousLinearEquiv.ofEq p q h x : M) = x :=
  rfl

end ContinuousLinearEquiv
