/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic

/-!
# Connected components of level sets

For a map `F : X → Y` on a topological space, the connected component `L` of a point `x` in its
level `F⁻¹(F x)` is also the connected component in its own level of every point `y` of `L`
(`TauCeti.connectedComponentIn_preimage_singleton_eq`): the levels of `x` and `y` agree, and a
connected component is the component of each of its points.
-/

public section

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] {F : X → Y} {x y : X}

/-- Every point `y` of the connected component of `x` in its level `F⁻¹(F x)` has this component as
its own component in its level `F⁻¹(F y)`. -/
theorem connectedComponentIn_preimage_singleton_eq
    (hy : y ∈ connectedComponentIn (F ⁻¹' {F x}) x) :
    connectedComponentIn (F ⁻¹' {F y}) y = connectedComponentIn (F ⁻¹' {F x}) x := by
  rw [(connectedComponentIn_subset _ _ hy : F y = F x)]
  exact (connectedComponentIn_eq hy).symm

end TauCeti
