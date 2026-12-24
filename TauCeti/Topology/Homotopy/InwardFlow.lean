/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Inward homotopies and interior simple connectivity

Let `L` be a subset of a topological space `X`. An inward homotopy on `L` is a homotopy
`H : unitInterval × L → X` from the identity on `L` to a map into `interior L` which keeps
trajectories starting in `interior L` inside `interior L` and stays in `L`. Such homotopy data are
produced by a boundary collar or by an inward gradient flow of a defining function of a compact
regular domain.

The homotopy data make the inclusion `interior L → L` a homotopy equivalence by
`ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction` in
`TauCeti.Topology.Homotopy.DeformationRetract`, so simple connectivity passes from `L` to its
interior.

## Main results

* `IsSimplyConnected.interior_of_weakDeformationRetraction`: inward-homotopy data on `L` transfer
  simple connectivity from `L` to `interior L`.
-/

public section

open Set Topology

/-- **Simple connectivity passes from a set to its interior through an inward homotopy.**
Let `L ⊆ X`, and let `H : unitInterval × L → X` be a homotopy from the identity on `L` to a map
into `interior L` that stays in `L` and keeps trajectories starting in `interior L` inside
`interior L`. Then `interior L` is simply connected whenever `L` is. -/
theorem IsSimplyConnected.interior_of_weakDeformationRetraction {X : Type*} [TopologicalSpace X]
    {L : Set X} (hL : IsSimplyConnected L) {H : unitInterval × ↥L → X}
    (hH : Continuous H) (hHB : ∀ p, H p ∈ L) (h₀ : ∀ x, H (0, x) = x)
    (h₁ : ∀ x, H (1, x) ∈ interior L)
    (hHA : ∀ t (x : ↥L), (x : X) ∈ interior L → H (t, x) ∈ interior L) :
    IsSimplyConnected (interior L) :=
  (ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (A := interior L) (B := L)
    interior_subset H hH hHB h₀ h₁ hHA).simplyConnectedSpace_iff.mpr hL

end
