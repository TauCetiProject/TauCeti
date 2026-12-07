/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Continuous realization of Schwartz–Bruhat functions

When the coefficient module is topological, a compactly supported locally constant function
is also a compactly supported continuous function. The resulting linear map allows integration
and `Lᵖ` constructions on continuous functions to be used for Schwartz–Bruhat functions.
-/

public section

namespace LocallyConstant.compactlySupported

variable {X M R : Type*} [TopologicalSpace X] [Semiring R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

/-- Regard a Schwartz–Bruhat function as a compactly supported continuous function. -/
def toCompactlySupportedContinuousMap :
    compactlySupported R X M →ₗ[R] CompactlySupportedContinuousMap X M where
  toFun f := ⟨(f : LocallyConstant X M).toContinuousMap, mem_compactlySupported.mp f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The continuous realization has the original pointwise values. -/
@[simp]
theorem coe_toCompactlySupportedContinuousMap (f : compactlySupported R X M) :
    ⇑(toCompactlySupportedContinuousMap f) = ⇑(f : LocallyConstant X M) := (rfl)

end LocallyConstant.compactlySupported
