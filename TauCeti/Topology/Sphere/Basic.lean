/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean unit spheres

`unitSphere` uses Mathlib’s `Metric.sphere` in `EuclideanSpace` so that its subtype inherits
the subspace topology. `mem_unitSphere_iff` characterizes its points by their norm.
-/

public section

namespace TauCeti

/-- The unit `s`-sphere in real Euclidean space of dimension `s + 1`. -/
noncomputable abbrev unitSphere (s : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (s + 1))) 1

-- Not `@[simp]`: `mem_sphere_zero_iff_norm` already simplifies membership in this abbreviation.
/-- The norm-one membership criterion stated in terms of `unitSphere s`. -/
theorem mem_unitSphere_iff {s : ℕ} {x : EuclideanSpace ℝ (Fin (s + 1))} :
    x ∈ unitSphere s ↔ ‖x‖ = 1 :=
  mem_sphere_zero_iff_norm

end TauCeti
