/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# The general linear group over a totally disconnected ring

The coercion `GL n R → Matrix n n R` is continuous and injective, so `GL n R` is totally
disconnected when `R` is (`Matrix.GeneralLinearGroup.instTotallyDisconnectedSpace`).

Together with Mathlib's weak local compactness of a group of units and van Dantzig's theorem
(`TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`), this makes
`GL n K` a nonarchimedean, indeed locally profinite, group for every nonarchimedean local field
`K`: its compact open subgroups form a basis of neighbourhoods of `1`. This is what the theory of
smooth representations of `GL n K` uses.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- **`GL n R` is totally disconnected when `R` is**, since the coercion to matrices is continuous
and injective and matrices over `R` are totally disconnected. -/
instance instTotallyDisconnectedSpace {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (GL n R) :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end Matrix.GeneralLinearGroup
