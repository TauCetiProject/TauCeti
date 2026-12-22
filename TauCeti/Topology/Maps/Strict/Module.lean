/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Strict.Module

/-!
# The first isomorphism theorem for strict linear maps

A strict continuous linear map `f : M → N` induces the isomorphism of topological modules
`ContinuousLinearEquiv.quotKerEquivRange : M ⧸ ker f ≃L range f`. This file gives its values,
in the form of `LinearMap.quotKerEquivRange_apply_mk` and
`LinearMap.quotKerEquivRange_symm_apply_image` for the underlying linear equivalence.

## Main results

* `ContinuousLinearEquiv.quotKerEquivRange_apply_mk`: the class of `x` is sent to `f x`.
* `ContinuousLinearEquiv.quotKerEquivRange_symm_apply_image`: `f x` is sent back to the class of
  `x`.
-/

public section

open Topology

namespace ContinuousLinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [TopologicalSpace M] [TopologicalSpace N] {f : M →ₗ[R] N} (hf : IsStrictMap f)

/-- The isomorphism `M ⧸ ker f ≃L range f` of a strict linear map `f` sends the class of `x` to
`f x`. -/
@[simp]
theorem quotKerEquivRange_apply_mk (x : M) :
    (quotKerEquivRange hf (Submodule.Quotient.mk x) : N) = f x :=
  (rfl)

/-- The inverse of the isomorphism `M ⧸ ker f ≃L range f` of a strict linear map `f` sends `f x`
to the class of `x`. -/
@[simp]
theorem quotKerEquivRange_symm_apply_image (x : M) (h : f x ∈ LinearMap.range f) :
    (quotKerEquivRange hf).symm ⟨f x, h⟩ = (LinearMap.ker f).mkQ x :=
  (quotKerEquivRange hf).symm_apply_apply ((LinearMap.ker f).mkQ x)

end ContinuousLinearEquiv
