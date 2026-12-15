/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean unit spheres

`TauCeti.unitSphere` is the subtype of Mathlib’s `Metric.sphere` of radius one in real
`EuclideanSpace`, with the inherited subspace topology.
-/

public section

namespace TauCeti

/-- The unit `s`-sphere in real Euclidean space of dimension `s + 1`. -/
noncomputable abbrev unitSphere (s : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (s + 1))) 1)

end TauCeti
