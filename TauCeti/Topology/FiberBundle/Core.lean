/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# Coordinate changes of the trivializations of a fibre bundle core

A fibre bundle core `Z` prescribes coordinate changes `Z.coordChange i j` between its charts, and
Mathlib glues from it a fibre bundle whose atlas consists of the local trivializations
`Z.localTriv i`. The coordinate changes between these trivializations, in the sense of
`Bundle.Trivialization.coordChange`, are the prescribed ones over the overlaps of the base sets
(`FiberBundleCore.localTriv_coordChange`). This identifies the transition functions of the glued
bundle, for instance to check that they are smooth.
-/

public section

open Bundle

namespace FiberBundleCore

variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F] (Z : FiberBundleCore ι B F)

/-- **The local trivializations of a fibre bundle core change by its coordinate changes.** Over
the overlap of the base sets of the charts `i` and `j`, the coordinate change from the local
trivialization of `Z` at `i` to the one at `j` is the coordinate change `Z.coordChange i j`. -/
theorem localTriv_coordChange {i j : ι} {b : B} (hb : b ∈ Z.baseSet i ∩ Z.baseSet j) (v : F) :
    (Z.localTriv i).coordChange (Z.localTriv j) b v = Z.coordChange i j b v := by
  simp only [Trivialization.coordChange, localTriv_symm_apply, localTriv_apply]
  exact Z.coordChange_comp i (Z.indexAt b) j b ⟨⟨hb.1, Z.mem_baseSet_at b⟩, hb.2⟩ v

end FiberBundleCore
