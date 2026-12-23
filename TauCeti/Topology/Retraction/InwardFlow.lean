/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Inward flows and the interior homotopy bridge

The open-stage simple-connectivity bridge of the A3 exhaustion asks for
`IsSimplyConnected (L n) → IsSimplyConnected (interior (L n))`. This file records the exact
homotopy data that discharges it: an **inward flow** on a set `L` consists of a continuous push
`push : C(L, interior L)` together with a homotopy from the identity on `L` to
`inclusion ∘ push` that keeps trajectories starting in `interior L` inside `interior L`. Such
data are produced by a boundary collar or by an inward gradient flow of a defining function of a
compact regular domain.

From inward-flow data we construct a homotopy equivalence `interior L ≃ₕ L`, hence transfer
simple connectivity by `IsSimplyConnected.interior_of_homotopyEquiv`.

## Main results

* `TauCeti.InwardFlowData`: the explicit inward-flow homotopy interface on `L`.
* `TauCeti.InwardFlowData.homotopyEquiv`: an inward flow gives `interior L ≃ₕ L`, whose forward
  map is the inclusion of the interior and whose inverse is `push`.
* `TauCeti.InwardFlowData.isSimplyConnected_interior`: simple connectivity passes from `L` to
  `interior L` under inward-flow data.
* `IsSimplyConnected.interior_of_homotopyEquiv`: simple connectivity passes from `L` to
  `interior L` when `interior L` is homotopy equivalent to `L`.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Explicit inward-flow homotopy data for a set `L`: a continuous inward push
`push : C(L, interior L)` and a homotopy from `id_L` to `inclusion ∘ push` that preserves the
interior for trajectories starting in the interior. This is the homotopy data produced by a collar
or inward gradient flow for a compact regular domain. -/
structure InwardFlowData (L : Set X) where
  /-- The inward push from `L` into its interior. -/
  push : C(↥L, ↥(interior L))
  /-- A homotopy from the identity on `L` to `inclusion ∘ push`. -/
  homotopy : ContinuousMap.Homotopy (ContinuousMap.id ↥L)
    ((ContinuousMap.inclusion interior_subset).comp push)
  /-- The homotopy keeps trajectories starting in the interior inside the interior. -/
  homotopy_mapsTo : ∀ (x : ↥L) (t : I), (x : X) ∈ interior L →
    ((homotopy (t, x)) : X) ∈ interior L

namespace InwardFlowData

variable {L : Set X} (h : InwardFlowData L)

/-- Inward-flow data give a homotopy equivalence `interior L ≃ₕ L`. -/
noncomputable def homotopyEquiv : ContinuousMap.HomotopyEquiv (↥(interior L)) (↥L) :=
  ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (A := interior L) (B := L)
    interior_subset (fun p => (h.homotopy p : X))
    (continuous_subtypeVal.comp h.homotopy.continuous)
    (fun p => (h.homotopy p).property)
    (fun x => congrArg Subtype.val (h.homotopy.map_zero_left x))
    (fun x => by
      rw [h.homotopy.apply_one]
      exact (h.push x).property)
    (fun t x hx => h.homotopy_mapsTo x t hx)

/-- The forward map of `homotopyEquiv` is the inclusion of the interior into `L`. -/
@[simp]
theorem homotopyEquiv_apply (x : ↥(interior L)) :
    h.homotopyEquiv x = ContinuousMap.inclusion interior_subset x := by
  apply Subtype.ext
  simp only [homotopyEquiv, ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_apply]
  rfl

/-- The inverse of `homotopyEquiv` is the inward push. -/
@[simp]
theorem homotopyEquiv_symm_apply (x : ↥L) : h.homotopyEquiv.symm x = h.push x := by
  apply Subtype.ext
  simp only [homotopyEquiv, ContinuousMap.HomotopyEquiv.coe_ofWeakDeformationRetraction_symm_apply]
  exact congrArg (fun y : ↥L => (y : X)) (h.homotopy.apply_one x)

/-- Simple connectivity passes from `L` to `interior L` under inward-flow data. -/
theorem isSimplyConnected_interior (h : InwardFlowData L) (hL : IsSimplyConnected L) :
    IsSimplyConnected (interior L) :=
  h.homotopyEquiv.simplyConnectedSpace_iff.mpr hL

end InwardFlowData

end TauCeti

/-- Simple connectivity passes from a set `L` to its interior when the interior is homotopy
equivalent to `L`. This isolates the topological transfer from the geometric task of producing a
homotopy equivalence `interior L ≃ₕ L` (a collar or inward-flow statement for compact regular
domains). -/
theorem IsSimplyConnected.interior_of_homotopyEquiv {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : IsSimplyConnected L)
    (h : Nonempty (ContinuousMap.HomotopyEquiv (↥(interior L)) (↥L))) :
    IsSimplyConnected (interior L) := by
  obtain ⟨e⟩ := h
  exact e.simplyConnectedSpace_iff.mpr hL
