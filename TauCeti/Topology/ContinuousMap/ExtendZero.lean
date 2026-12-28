/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Extension by zero of a continuous function on a set

A continuous function `u : C(s, F)` on a subset `s` of a topological space `X` is extended by zero
to a function `ContinuousMap.extendZero u : X → F`. The extension is linear in `u` and continuous
on `s`; it need not be continuous on `X`. Compare `CompactlySupportedContinuousMap.extendZero` and
`ZeroAtInftyContinuousMap.extendZero`, for functions on an open subset whose extension is
continuous.

## Main definitions

* `ContinuousMap.extendZero`: the extension by zero of a continuous function on a set.

## Main results

* `ContinuousMap.continuousOn_extendZero`: the extension by zero is continuous on the set.
* `ContinuousMap.norm_extendZero_le`: on a compact set, the sup norm bounds the extension by zero.
-/

public section

noncomputable section

namespace ContinuousMap

variable {X F : Type*} [TopologicalSpace X] {s : Set X} [TopologicalSpace F]

/-- The extension by zero to the whole space of a continuous function on a set. -/
def extendZero [Zero F] (u : C(s, F)) : X → F := Function.extend Subtype.val u 0

/-- On the set the extension by zero is the given function. -/
theorem extendZero_of_mem [Zero F] (u : C(s, F)) {x : X} (hx : x ∈ s) :
    u.extendZero x = u ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply _ _ (⟨x, hx⟩ : s)

/-- On the set the extension by zero is the given function. -/
@[simp]
theorem extendZero_apply [Zero F] (u : C(s, F)) (x : s) : u.extendZero x = u x :=
  u.extendZero_of_mem x.property

/-- Outside the set the extension by zero vanishes. -/
@[simp]
theorem extendZero_of_notMem [Zero F] (u : C(s, F)) {x : X} (hx : x ∉ s) : u.extendZero x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- The extension by zero of the zero function is zero. -/
@[simp]
theorem extendZero_zero [Zero F] : (0 : C(s, F)).extendZero = 0 := by
  simp [extendZero, Function.extend_zero]

/-- The extension by zero of a sum. -/
@[simp]
theorem extendZero_add [AddZeroClass F] [ContinuousAdd F] (u v : C(s, F)) :
    (u + v).extendZero = u.extendZero + v.extendZero := by
  simp [extendZero, ← Function.extend_add]

/-- The extension by zero of a negative. -/
@[simp]
theorem extendZero_neg [AddGroup F] [ContinuousNeg F] (u : C(s, F)) :
    (-u).extendZero = -u.extendZero := by
  simp [extendZero, ← Function.extend_neg]

/-- The extension by zero of a difference. -/
@[simp]
theorem extendZero_sub [AddGroup F] [ContinuousSub F] (u v : C(s, F)) :
    (u - v).extendZero = u.extendZero - v.extendZero := by
  simp [extendZero, ← Function.extend_sub]

/-- The extension by zero of a scalar multiple. -/
@[simp]
theorem extendZero_smul {M : Type*} [Zero F] [SMulZeroClass M F] [ContinuousConstSMul M F] (c : M)
    (u : C(s, F)) : (c • u).extendZero = c • u.extendZero := by
  simp [extendZero, ← Function.extend_smul]

/-- The extension by zero is continuous on the set. -/
theorem continuousOn_extendZero [Zero F] (u : C(s, F)) : ContinuousOn u.extendZero s :=
  u.continuous.continuousOn_extend_subtypeVal 0

/-- The sup norm of a continuous function on a compact set bounds its extension by zero. -/
theorem norm_extendZero_le {F : Type*} [SeminormedAddCommGroup F] [CompactSpace s] (u : C(s, F))
    (x : X) : ‖u.extendZero x‖ ≤ ‖u‖ := by
  by_cases hx : x ∈ s
  · rw [u.extendZero_of_mem hx]
    exact u.norm_coe_le_norm _
  · simp [hx]

end ContinuousMap
