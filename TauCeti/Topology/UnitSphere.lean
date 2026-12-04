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
the subspace topology. `mem_unitSphere` characterizes its points by their norm, and
`unitSphere_isometry_image` gives invariance under orthogonal linear maps.
-/

public section

namespace TauCeti

/-- The unit `s`-sphere in real Euclidean space of dimension `s + 1`. -/
noncomputable abbrev unitSphere (s : ℕ) : Set (EuclideanSpace ℝ (Fin (s + 1))) :=
  Metric.sphere 0 1

/-- The norm-one membership criterion stated in terms of `unitSphere s`.
Use this lemma explicitly: the underlying metric sphere already has a `simp` rule. -/
theorem mem_unitSphere {s : ℕ} {x : EuclideanSpace ℝ (Fin (s + 1))} : x ∈ unitSphere s ↔ ‖x‖ = 1 :=
  mem_sphere_zero_iff_norm

/-- A linear isometry of the ambient Euclidean space maps `unitSphere s` onto itself. -/
@[simp]
theorem unitSphere_isometry_image {s : ℕ}
    (f : EuclideanSpace ℝ (Fin (s + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (s + 1))) :
    f '' unitSphere s = unitSphere s := by
  have hf : Function.Surjective f :=
    LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective
  simpa only [map_zero, LinearIsometryEquiv.coe_ofSurjective] using
    (LinearIsometryEquiv.ofSurjective f hf).image_sphere 0 1

end TauCeti
