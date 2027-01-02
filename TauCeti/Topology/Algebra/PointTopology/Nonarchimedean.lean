/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# The points of an affine group over a nonarchimedean local field form a nonarchimedean group

Let `R` be a locally compact, totally disconnected topological ring, for instance a nonarchimedean
local field. The group of `R`-points of an affine group of finite type is locally
compact and totally disconnected, so its open subgroups form a neighbourhood basis of `1`, by van
Dantzig's theorem (`TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`).

## Main results

* `TauCeti.PointTopology.instNonarchimedeanGroup`: the group of points is nonarchimedean.
-/

public section

open scoped TensorProduct

namespace TauCeti.PointTopology

/-- **The points of an affine group of finite type form a nonarchimedean group**, for values in a
locally compact, totally disconnected ring. -/
instance instNonarchimedeanGroup {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [CommRing R] [Algebra k R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [LocallyCompactSpace R] [TotallyDisconnectedSpace R] [Algebra.FiniteType R (R ⊗[k] H)] :
    NonarchimedeanGroup (WithConv (H →ₐ[k] R)) :=
  have : IsTopologicalRing R := IsTopologicalSemiring.toIsTopologicalRing ‹_›
  IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace

end TauCeti.PointTopology
