/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# The CW structure on the sphere as a space

The CW structure `TauCeti.sphereCWComplex` lives on the unit sphere `Sⁿ` as a subset of
`EuclideanSpace ℝ ι`. The sphere is also a space in its own right, the subtype
`sphere (0 : EuclideanSpace ℝ ι) 1`, on which its manifold structure lives. This file transports
the CW structure to the whole of that space (`TauCeti.sphereSpaceCWComplex`), along the
identification of the points of the sphere with the points of the subtype, which is an embedding
on the closed set `Sⁿ` (`Topology.IsEmbedding.relCWComplex`). It keeps the two cells: for
`1 ≤ k ≤ n`, `skeletonLT k`, the `(k - 1)`-skeleton, is the pole
(`TauCeti.skeletonLT_sphereSpaceCWComplex`), and the `n`-skeleton is everything
(`TauCeti.skeletonLT_sphereSpaceCWComplex_eq_univ`).

## Main definitions

* `TauCeti.sphereSpaceCWComplex h`: the CW structure on the sphere as a space, with one `0`-cell
  at the pole and one `n`-cell.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

/-- A point of the unit sphere, read as a point of the sphere as a space, and the pole outside the
sphere. -/
private def toSphere (x : EuclideanSpace ℝ ι) : sphere (0 : EuclideanSpace ℝ ι) 1 :=
  open scoped Classical in
  if hx : x ∈ sphere (0 : EuclideanSpace ℝ ι) 1 then ⟨x, hx⟩ else spherePolePoint h

private theorem toSphere_coe (y : sphere (0 : EuclideanSpace ℝ ι) 1) : toSphere h y = y := by
  simp only [toSphere, y.property, ↓reduceDIte]

private theorem isEmbedding_domRestrict_toSphere :
    IsEmbedding ((sphere (0 : EuclideanSpace ℝ ι) 1).domRestrict (toSphere h)) := by
  rw [show (sphere (0 : EuclideanSpace ℝ ι) 1).domRestrict (toSphere h) = id from
    funext (toSphere_coe h)]
  exact .id

private theorem image_toSphere : toSphere h '' sphere (0 : EuclideanSpace ℝ ι) 1 = univ :=
  eq_univ_of_forall fun y ↦ ⟨y, y.property, toSphere_coe h y⟩

/-- **The CW structure on the sphere as a space**: the CW structure `TauCeti.sphereCWComplex` on the
subset `Sⁿ` of `EuclideanSpace ℝ ι`, transported to the subtype `sphere (0 : EuclideanSpace ℝ ι) 1`.
It has one `0`-cell, at the pole `TauCeti.spherePolePoint h`, and one `n`-cell. -/
@[instance_reducible]
def sphereSpaceCWComplex : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  letI := sphereCWComplex h
  @RelCWComplex.toCWComplex _ _ _ ((isEmbedding_domRestrict_toSphere h).relCWComplex
    isClosed_sphere subset_rfl isClosed_empty (by rw [preimage_empty, empty_inter])
    ((image_toSphere h).symm ▸ subset_univ _) (by rw [empty_union, image_toSphere h]))

/-- For `1 ≤ k ≤ n`, `skeletonLT k` of the CW structure on the sphere as a space, the
`(k - 1)`-skeleton, is the pole. -/
theorem skeletonLT_sphereSpaceCWComplex {k : ℕ∞} (hk : 1 ≤ k) (hkn : k ≤ n) :
    letI := sphereSpaceCWComplex h
    (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) k :
      Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = {spherePolePoint h} := by
  let := sphereCWComplex h
  refine (IsEmbedding.coe_skeletonLT_relCWComplex (isEmbedding_domRestrict_toSphere h)
    isClosed_sphere subset_rfl isClosed_empty (by rw [preimage_empty, empty_inter])
    ((image_toSphere h).symm ▸ subset_univ _) (by rw [empty_union, image_toSphere h]) k).trans ?_
  rw [empty_union, skeletonLT_sphereCWComplex h hk hkn, image_singleton, ← coe_spherePolePoint h,
    toSphere_coe]

/-- The `n`-skeleton of the CW structure on the sphere as a space, `skeletonLT (n + 1)`, is
everything: there are no cells of dimension greater than `n`. -/
theorem skeletonLT_sphereSpaceCWComplex_eq_univ :
    letI := sphereSpaceCWComplex h
    (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) ((n + 1 : ℕ) : ℕ∞) :
      Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = univ :=
  letI := sphereSpaceCWComplex h
  skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1) fun m hm ↦
    letI := sphereCWComplex h
    haveI := isEmpty_cell_sphereCWComplex h hm
    (IsEmbedding.relCWComplexCellEquiv (isEmbedding_domRestrict_toSphere h) isClosed_sphere
      subset_rfl isClosed_empty (by rw [preimage_empty, empty_inter])
      ((image_toSphere h).symm ▸ subset_univ _) (by rw [empty_union, image_toSphere h]) m).isEmpty

end TauCeti
