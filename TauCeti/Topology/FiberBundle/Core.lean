/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Topology.FiberBundle.Basic

/-!
# Fibre actions and coordinate changes of a fibre bundle core

A fibre bundle core `Z` prescribes coordinate changes `Z.coordChange i j` between its charts, and
Mathlib glues from it a fibre bundle whose atlas consists of the local trivializations
`Z.localTriv i`. The coordinate changes between these trivializations, in the sense of
`Bundle.Trivialization.coordChange`, are the prescribed ones over the overlaps of the base sets
(`FiberBundleCore.localTriv_coordChange`). This identifies the transition functions of the glued
bundle, for instance to check that they are smooth.

The fibre `Z.Fiber b` stores a point of the model fibre `F` in the preferred chart at `b`.
`FiberBundleCore.smulFiber` and `FiberBundleCore.mulActionFiber` act on these stored coordinates.
These constructions are explicit because the result can depend on the choice of chart.
In particular, right multiplication only needs multiplication on `F`
(`FiberBundleCore.fiber_op_smul`). Equivariance in other charts requires the coordinate changes
to commute with the action.
-/

public section

open Bundle

namespace FiberBundleCore

variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F] (Z : FiberBundleCore ι B F)

-- The action uses only the model coordinates. Inline both transports before compilation
-- so that even a noncomputable choice of charts does not enter the executable action.
/-- Act on a fibre of the core using the scalar action on its stored coordinates. -/
@[expose, macro_inline, reducible] def smulFiber (M : Type*) [SMul M F] (b : B) :
    SMul M (Z.Fiber b) :=
  ‹SMul M F›

/-- A monoid action on the model fibre acts on each fibre of the core. -/
@[expose, macro_inline, reducible] def mulActionFiber (M : Type*) [Monoid M] [MulAction M F]
    (b : B) : MulAction M (Z.Fiber b) :=
  ‹MulAction M F›

/-- In stored coordinates the scalar action is the given action on `F`. Both sides print as
`m • v`, so this is left out of the simp set in favour of rules such as
`FiberBundleCore.fiber_op_smul`. -/
theorem fiber_smul {M : Type*} [SMul M F] {b : B} (m : M) (v : Z.Fiber b) :
    letI := Z.smulFiber M b
    m • v = @HSMul.hSMul M F F _ m v :=
  rfl

/-- The opposite scalar action on a fibre is right multiplication in the model fibre. -/
-- Let constructor rules such as `AssociatedBundle.op_smul_mk` fire before expanding coordinates.
@[simp low] theorem fiber_op_smul [Mul F] {b : B} (g : Fᵐᵒᵖ) (v : Z.Fiber b) :
    letI := Z.smulFiber Fᵐᵒᵖ b
    g • v = @HMul.hMul F F F _ v g.unop :=
  rfl

/-- **The local trivializations of a fibre bundle core change by its coordinate changes.** Over
the overlap of the base sets of the charts `i` and `j`, the coordinate change from the local
trivialization of `Z` at `i` to the one at `j` is the coordinate change `Z.coordChange i j`. -/
theorem localTriv_coordChange {i j : ι} {b : B} (hb : b ∈ Z.baseSet i ∩ Z.baseSet j) (v : F) :
    (Z.localTriv i).coordChange (Z.localTriv j) b v = Z.coordChange i j b v := by
  simp only [Trivialization.coordChange, localTriv_symm_apply, localTriv_apply]
  exact Z.coordChange_comp i (Z.indexAt b) j b ⟨⟨hb.1, Z.mem_baseSet_at b⟩, hb.2⟩ v

end FiberBundleCore
