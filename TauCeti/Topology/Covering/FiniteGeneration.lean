/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.GroupAction.FiniteGeneration
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Finite generation of the group of a cocompact covering

Let `p : E → X` be the quotient of a space `E` by a covering action of a group `Γ`
(`IsQuotientCoveringMap p Γ`), with `X` Hausdorff. Then the action is properly discontinuous
(`IsQuotientCoveringMap.properlyDiscontinuousSMul`). If moreover `X` is compact and `E` is
connected, then `Γ` is finitely generated (`IsQuotientCoveringMap.groupFG_of_compactSpace`), as is
every group acting properly discontinuously with compact orbit space on a connected, weakly locally
compact space (`ProperlyDiscontinuousSMul.groupFG_of_compactSpace`).

## Main results

* `IsQuotientCoveringMap.groupFG_of_compactSpace`: the group of a covering action with compact
  Hausdorff quotient on a connected space is finitely generated.
-/

public section

namespace IsQuotientCoveringMap

variable {E X Γ : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group Γ] [MulAction Γ E]
  {p : E → X}

/-- **The group of a cocompact covering is finitely generated.** If `Γ` acts on a connected
space `E` by a covering action with compact Hausdorff quotient, then `Γ` is finitely generated. -/
theorem groupFG_of_compactSpace (hp : IsQuotientCoveringMap p Γ)
    [T2Space X] [CompactSpace X] [ConnectedSpace E] : Group.FG Γ := by
  have := hp.toContinuousConstSMul
  have := hp.properlyDiscontinuousSMul
  -- Every point has a compact neighbourhood, the image of one in `X` under a local inverse.
  have : WeaklyLocallyCompactSpace E := ⟨fun e ↦ by
    set φ := hp.isLocalHomeomorph.localInverseAt e
    have he : p e ∈ φ.source := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    obtain ⟨L, hL, hLφ, hLc⟩ := local_compact_nhds (φ.open_source.mem_nhds he)
    refine ⟨φ '' L, hLc.image_of_continuousOn (φ.continuousOn.mono hLφ), ?_⟩
    have h := φ.image_mem_nhds he hL
    rwa [hp.isLocalHomeomorph.localInverseAt_apply_self] at h⟩
  -- The orbit space is homeomorphic to `X`.
  have : CompactSpace (MulAction.orbitRel.Quotient Γ E) :=
    (hp.toIsQuotientMap.orbitRelQuotientHomeomorph fun _ _ ↦ hp.apply_eq_iff_mem_orbit).symm
      |>.compactSpace
  exact ProperlyDiscontinuousSMul.groupFG_of_compactSpace Γ E

end IsQuotientCoveringMap
