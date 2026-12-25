/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import Mathlib.Tactic.TypeStar

/-!
# Proper evaluation of an ambient isotopy

Evaluation factors through the total homeomorphism of the time cylinder followed by the
projection along the compact unit interval. Its properness lets one apply homotopy invariance
of local degree and degree to the identity and final maps of an oriented manifold.

## Main result

* `TauCeti.AmbientIsotopy.isProperMap` proves properness of ambient isotopy evaluation.

## References

* The proof follows `AmbientIsotopyLocalOrientation.lean`, which uses the projection argument
  from the translation homotopy in `TauCeti.HomologicalOrientation.degree_addRight`.
  Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
  Released under Apache 2.0 license as described in the file LICENSE.
  [Public source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Auxiliary/Topology/AmbientIsotopyLocalOrientation.lean)
  [License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open unitInterval

namespace TauCeti.AmbientIsotopy

/-- Evaluation of an ambient isotopy is proper on the time cylinder. -/
theorem isProperMap {X : Type*} [TopologicalSpace X] (Φ : AmbientIsotopy X) :
    IsProperMap Φ.toContinuousMap := by
  have h : (Φ.toContinuousMap : I × X → X) = Prod.snd ∘ Φ.totalHomeomorph := by
    funext p
    rw [Function.comp_apply, totalHomeomorph_apply]
  rw [h]
  exact isProperMap_snd_of_compactSpace.comp Φ.totalHomeomorph.isProperMap

end TauCeti.AmbientIsotopy
