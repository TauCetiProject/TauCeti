/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.IsoClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic

/-!
# Isomorphism classes of `Spinᶜ` structures

The isomorphism classes of `Spinᶜ` structures on a real vector bundle over a topological space, as a
case of the isomorphism classes of lifts of the orthonormal frame bundle
(`TauCeti.OrthonormalFrameLift.IsoClass`). The orientation induced by a class `c` is
`c.fiberOrientation TauCeti.SpinCStructure.det_toSpecialOrthogonal_pos`.

## Main definitions

* `TauCeti.SpinCStructure.IsoClass`: the isomorphism classes of `Spinᶜ` structures.
-/

public section

open Bundle CliffordAlgebra

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (F : Type*) (E : X → Type*)
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] (n : ℕ) [NeZero n]

/-- The **isomorphism classes of `Spinᶜ` structures** of rank `n` on the bundle `E`, for the
isomorphisms which respect the frames. -/
abbrev SpinCStructure.IsoClass : Type _ :=
  OrthonormalFrameLift.IsoClass F E n
    (spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    ((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) _))

end TauCeti
