/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Euclidean unit spheres

`unitSphere` uses Mathlib’s `Metric.sphere` in `EuclideanSpace` so that its subtype inherits
the subspace topology. `mem_unitSphere_iff` characterizes its points by their norm, and
`LinearIsometry.image_unitSphere` gives invariance under orthogonal linear maps.
The bundled restriction to a sphere homeomorphism is `LinearIsometryEquiv.unitSphereHomeomorph`,
built from the isometric restriction in `TauCeti.Geometry.Sphere.LinearIsometry`.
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

/-- A linear isometry of the ambient Euclidean space maps `TauCeti.unitSphere s` onto itself.
The simp rule is `LinearIsometry.image_sphere_zero`. -/
theorem LinearIsometry.image_unitSphere {s : ℕ}
    (f : EuclideanSpace ℝ (Fin (s + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (s + 1))) :
    f '' TauCeti.unitSphere s = TauCeti.unitSphere s :=
  f.image_sphere_zero 1
