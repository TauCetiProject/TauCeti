/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The units of a totally disconnected monoid

The coercion `Mˣ → M` is continuous and injective, so the group of units of a totally disconnected
topological monoid is totally disconnected (`Units.instTotallyDisconnectedSpace`). For instance
`GL n R = (Matrix n n R)ˣ` is totally disconnected when `R` is, since matrices over a totally
disconnected space are.

Together with Mathlib's weak local compactness of a group of units and van Dantzig's theorem
(`TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`), this makes
`GL n K` a nonarchimedean, indeed locally profinite, group for every nonarchimedean local field
`K`: its compact open subgroups form a basis of neighbourhoods of `1`.
-/

public section

namespace Units

/-- **The units of a totally disconnected monoid are totally disconnected**, since the coercion
`Mˣ → M` is continuous and injective. -/
instance instTotallyDisconnectedSpace {M : Type*} [Monoid M] [TopologicalSpace M]
    [TotallyDisconnectedSpace M] : TotallyDisconnectedSpace Mˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end Units
