/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.Exhaustion
public import TauCeti.Topology.Homotopy.DeformationRetract
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Inward flows and the interior homotopy bridge

The second open-stage bridge of the A3 exhaustion asks for
`IsSimplyConnected (L n) → IsSimplyConnected (interior (L n))`. This file records the exact
homotopy data that discharges it: an **inward flow** on a set `L` consists of a continuous push
`push : C(L, interior L)` together with a homotopy from the identity on `L` to
`inclusion ∘ push` that keeps trajectories starting in `interior L` inside `interior L`. Such
data are produced by a boundary collar or by an inward gradient flow of a defining function of a
compact regular domain.

From inward-flow data we construct a homotopy equivalence `interior L ≃ₕ L`, hence transfer
simple connectivity by `TauCeti.isSimplyConnected_interior_of_homotopyEquiv`.

## Main results

* `TauCeti.InwardFlowData`: the explicit inward-flow homotopy interface on `L`.
* `TauCeti.InwardFlowData.homotopyEquiv`: an inward flow gives `interior L ≃ₕ L`.
* `TauCeti.InwardFlowData.isSimplyConnected_interior`: simple connectivity passes from `L` to
  `interior L` under inward-flow data.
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
      have hval := congrArg Subtype.val (h.homotopy.map_one_left x)
      change (h.homotopy.toFun (1, x) : X) ∈ interior L
      rw [hval]
      exact (h.push x).property)
    (fun t x hx => h.homotopy_mapsTo x t hx)

/-- The homotopy equivalence as a nonempty existence statement. -/
theorem nonempty_homotopyEquiv (h : InwardFlowData L) :
    Nonempty (ContinuousMap.HomotopyEquiv (↥(interior L)) (↥L)) :=
  ⟨InwardFlowData.homotopyEquiv (h := h)⟩

/-- Simple connectivity passes from `L` to `interior L` under inward-flow data. -/
theorem isSimplyConnected_interior (h : InwardFlowData L) (hL : IsSimplyConnected L) :
    IsSimplyConnected (interior L) :=
  isSimplyConnected_interior_of_homotopyEquiv (nonempty_homotopyEquiv (L := L) h) hL

end InwardFlowData

end TauCeti
