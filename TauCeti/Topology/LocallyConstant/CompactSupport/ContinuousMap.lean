/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Locally constant functions with compact support as continuous functions with compact support

A locally constant function with compact support, with values in a topological module `M`, is a
continuous function with compact support. This gives an injective linear map
`C_c^∞(X, M) → C_c(X, M)`.

It is not in `TauCeti.Topology.LocallyConstant.CompactSupport`, so that the algebraic theory of
smooth representations does not import `CompactlySupportedContinuousMap`, whose coercion instances
slow down instance search there.

## Main definitions

* `LocallyConstant.compactlySupported.toCompactlySupportedContinuousMap R X M`: the inclusion
  `C_c^∞(X, M) → C_c(X, M)`, as a linear map.
-/

public section

noncomputable section

open Function
open scoped CompactlySupported

namespace LocallyConstant.compactlySupported

variable {R X M : Type*} [Semiring R] [TopologicalSpace X] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

variable (R X M) in
/-- The inclusion `C_c^∞(X, M) → C_c(X, M)` of the locally constant functions with compact support
into the continuous functions with compact support, as a linear map. -/
def toCompactlySupportedContinuousMap : compactlySupported R X M →ₗ[R] C_c(X, M) where
  toFun f := ⟨⟨(f : LocallyConstant X M), (f : LocallyConstant X M).continuous⟩,
    mem_compactlySupported.1 f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `toCompactlySupportedContinuousMap` does not change the underlying function. -/
@[simp]
theorem coe_toCompactlySupportedContinuousMap (f : compactlySupported R X M) :
    ⇑(toCompactlySupportedContinuousMap R X M f) = (f : LocallyConstant X M) :=
  (rfl)

/-- A locally constant function with compact support is determined by the continuous function with
compact support that it defines. -/
theorem toCompactlySupportedContinuousMap_injective :
    Injective (toCompactlySupportedContinuousMap R X M) :=
  fun _ _ h ↦ compactlySupported.ext fun x ↦ by simpa using congr($h x)

end LocallyConstant.compactlySupported
