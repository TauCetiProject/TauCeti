/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Retraction.CutOpen

/-!
# Ray-slit presentations

This file records the ray-slit interface for cutting a space `X` along a simple proper ray
`ray : Path (p : OnePoint X) ∞`. It states the data a cut along a proper ray must carry. The cut
surface and its quotient map are packaged by the existing `CutOpenData X Y Z` structure. For a
real cut-open boundary coordinate `Z = ℝ`, `TietzeExtension ℝ` applies directly
(`cut.theta : C(B, ℝ)`); the interval-coordinate presentation `IntervalRaySlitData` below uses
`Z = I = [0, 1]`, the coordinate space of the cut-open boundary coordinate `theta`. There
`theta` takes a value in `{0, 1}` exactly over the finite ray, with both values occurring over
every point of it; `I` is a Tietze extension space through Mathlib's
`unitInterval.instTietzeExtension` (`Mathlib.Analysis.Complex.Tietze`).

The cut is tied to the ray: the fibres of the gluing map `cut.q` with at least two points are
exactly the points of the finite ray, the cut boundary is exactly the preimage of the original
boundary together with the finite ray, and the ray meets the original boundary only at its base
point `p`. A real-coordinate ray-slit presentation is `RaySlitData X Y ℝ`;
`IntervalRaySlitData` specializes the coordinate space to `I` and adds the bank conditions for
`theta`. The base point `p` lies on the original boundary, and the boundary loop `gamma` starts
and ends at `p`; both are derived from the ray fields rather than assumed.

The boundary parametrization `gamma` of any cut-open presentation is automatically surjective
(`TauCeti.CutOpenData.gamma_surjective`, in `TauCeti.Topology.Retraction.CutOpen`).

Given a ray-slit presentation `M`, `CutOpenData.exists_retraction` applied to `M.cut` yields a
retraction of `X` onto the original boundary, provided the cut space is normal and the coordinate
space `Z` is a Tietze extension space.

The structures `RaySlitData` and `IntervalRaySlitData` are an interface intended for the
cut-open retraction argument in the surface exhaustion theorem (Anghel–Stan, Theorem 12): a
surface with boundary circle and a proper embedded ray is to be cut along the ray, and the
resulting cut-open presentation is to supply the retraction step. Constructing such a
presentation from an arbitrary surface is a separate topological task and is not done here; this
file states the interface only.

## Main results

* `Path.finiteRay`: the image in `X` of a proper ray, i.e. the points of `X` hit by the ray.
* `Path.mem_finiteRay`, `Path.mem_finiteRay_iff_exists_lt_one`: membership in the finite ray,
  and the characterization by a parameter `t < 1`.
* `Path.source_mem_finiteRay`: the base point of a ray lies on its finite part.
* `TauCeti.RaySlitData`: the data of a ray-slit presentation — a cut-open presentation `cut` of
  `X`, the base point `p` and the simple proper ray, with the conditions tying the cut to the ray.
  The lemmas `ray_eq_p_iff`, `p_mem_boundary`, `B_eq`, `image_B_eq` and
  `finiteRay_inter_boundary` are proved at this level.
* `TauCeti.IntervalRaySlitData`: the unit-interval-coordinate presentation, with a boundary loop
  `gamma : C(I, boundary)` closed at the base point and a cut-open boundary coordinate `theta`
  that takes a value in `{0, 1}` exactly over the finite ray, with both values occurring over
  every point of it. The base point conditions `gamma_zero` and `gamma_one` are derived from the
  ray and bank fields.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6, Theorem 12 (the surface exhaustion theorem). Their proof cuts a
  noncompact surface along a proper ray and applies Tietze extension on the cut-open surface to
  construct a retraction onto the compact core; the ray-slit interface stated here is the data
  such a cut should satisfy. Only the interface is stated in this file; the general cut-space
  construction from a surface and a proper ray is not part of it.
-/

public section

open scoped unitInterval OnePoint

namespace Path

/-- The finite part of a ray `ray : Path (p : OnePoint X) ∞` in the one-point compactification of
`X`: the image of the ray in `X`, i.e. the set of points of `X` that the ray hits (necessarily at
parameters `t < 1`, see `Path.mem_finiteRay_iff_exists_lt_one`). -/
def finiteRay {X : Type*} [TopologicalSpace X] {p : OnePoint X} (ray : Path p ∞) : Set X :=
  ((↑) : X → OnePoint X) ⁻¹' Set.range ray

/-- A point of `X` lies on the finite part of a ray iff the ray hits it. -/
@[simp]
theorem mem_finiteRay {X : Type*} [TopologicalSpace X] {p : OnePoint X} (ray : Path p ∞)
    {x : X} : x ∈ finiteRay ray ↔ ∃ t : I, (ray t : OnePoint X) = x := by
  simp [finiteRay]

/-- The base point of a ray lies on its finite part. -/
@[simp]
theorem source_mem_finiteRay {X : Type*} [TopologicalSpace X] {p : X}
    (ray : Path (p : OnePoint X) ∞) : p ∈ ray.finiteRay :=
  ⟨0, ray.source'⟩

/-- A point of `X` hit by a ray is hit at a parameter `t < 1`. -/
theorem lt_one_of_apply_eq_coe {X : Type*} [TopologicalSpace X] {p : OnePoint X}
    (ray : Path p ∞) {x : X} {t : I} (h : (ray t : OnePoint X) = x) : (t : ℝ) < 1 := by
  by_contra hnot
  have ht1 : t = 1 := not_lt_top_iff.mp hnot
  rw [ht1] at h
  exact OnePoint.coe_ne_infty x (h.symm.trans ray.target')

/-- A point lies on the finite part of a ray iff the ray hits it at a parameter `t < 1`. -/
theorem mem_finiteRay_iff_exists_lt_one {X : Type*} [TopologicalSpace X] {p : OnePoint X}
    (ray : Path p ∞) {x : X} :
    x ∈ finiteRay ray ↔ ∃ t : I, (t : ℝ) < 1 ∧ (ray t : OnePoint X) = x := by
  rw [mem_finiteRay]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, lt_one_of_apply_eq_coe ray ht, ht⟩
  · rintro ⟨t, -, ht⟩
    exact ⟨t, ht⟩

end Path

namespace TauCeti

/-- Ray-slit data for coordinate space `Z`: a cut-open presentation `cut` of a space `X` along a
simple proper ray starting at a boundary point `p`, and the conditions tying the cut and the
boundary to the ray. The fibres of the gluing map with at least two points are exactly the points
of the finite ray, the cut boundary is exactly the preimage of the original boundary together with
the finite ray, and the ray meets the original boundary only at its base point. A real-coordinate
presentation is `RaySlitData X Y ℝ`; `IntervalRaySlitData` specializes `Z` to `I`.

The cut space `Y` is normal in the intended applications (it is a surface with boundary); then
`cut.exists_retraction` applies when `Z` is a Tietze extension space (for example `Z = ℝ` or
`Z = I`). -/
structure RaySlitData (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    (Z : Type*) [TopologicalSpace Z] where
  /-- The topological cut-open presentation (quotient gluing, cut boundary, coordinate data). -/
  cut : CutOpenData X Y Z
  /-- The base point of the ray on the original boundary. -/
  p : X
  /-- The simple proper ray, compactified at the point at infinity. -/
  ray : Path (p : OnePoint X) ∞
  /-- The ray is simple (injective). -/
  ray_injective : Function.Injective ray
  /-- The cut follows the ray: a point of `X` has two distinct preimages under the gluing map
  exactly when it lies on the finite part of the ray. -/
  cut_doubled_iff : ∀ x : X,
      (∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (cut.q : Y → X) y₁ = x ∧ (cut.q : Y → X) y₂ = x) ↔
        x ∈ ray.finiteRay
  /-- The ray meets the original boundary only at its base point: a point of `X` hit by the ray
  lies on the original boundary exactly when it is hit at parameter zero. -/
  ray_mem_boundary_iff : ∀ (t : I) (x : X), (ray t : OnePoint X) = x →
    (x ∈ cut.boundary ↔ t = 0)
  /-- The cut boundary lies over the original boundary or the finite ray. -/
  B_subset : cut.B ⊆ (cut.q : Y → X) ⁻¹' (cut.boundary ∪ ray.finiteRay)

namespace RaySlitData

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (M : RaySlitData X Y Z)

/-- The base point lies on the original boundary. -/
theorem p_mem_boundary : M.p ∈ M.cut.boundary :=
  (M.ray_mem_boundary_iff 0 M.p M.ray.source).mpr rfl

/-- The ray returns to its base point only at parameter zero. -/
@[simp]
theorem ray_eq_p_iff (t : I) : (M.ray t : OnePoint X) = (M.p : OnePoint X) ↔ t = 0 := by
  exact M.ray_injective.eq_iff' M.ray.source

/-- The cut boundary is exactly the preimage of the original boundary together with the finite
ray. -/
theorem B_eq : M.cut.B = (M.cut.q : Y → X) ⁻¹' (M.cut.boundary ∪ M.ray.finiteRay) := by
  refine Set.Subset.antisymm M.B_subset ?_
  intro y hy
  rw [Set.mem_preimage, Set.mem_union] at hy
  rcases hy with hb | hf
  · obtain ⟨b, hbB, hqb⟩ := M.cut.image_boundary.ge hb
    exact M.cut.preimage_image_B_subset ⟨b, hbB.1, hqb⟩
  · by_contra hyB
    obtain ⟨y₁, y₂, hne, hq1, hq2⟩ :=
      (M.cut_doubled_iff ((M.cut.q : Y → X) y)).mpr hf
    have h₁ : y₁ ∉ M.cut.B := fun h =>
      hyB (M.cut.preimage_image_B_subset ⟨y₁, h, hq1⟩)
    have h₂ : y₂ ∉ M.cut.B := fun h =>
      hyB (M.cut.preimage_image_B_subset ⟨y₂, h, hq2⟩)
    exact hne (M.cut.injOn_compl_B (by simpa using h₁) (by simpa using h₂)
      (hq1.trans hq2.symm))

/-- The image of the cut boundary under the gluing map is the original boundary together with the
finite ray. -/
theorem image_B_eq : (M.cut.q : Y → X) '' M.cut.B = M.cut.boundary ∪ M.ray.finiteRay := by
  rw [M.B_eq, Set.image_preimage_eq _ M.cut.isQuotientMap_q.surjective]

/-- The finite ray meets the original boundary exactly in the base point. -/
theorem finiteRay_inter_boundary : M.ray.finiteRay ∩ M.cut.boundary = {M.p} := by
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    obtain ⟨t, ht⟩ := (Path.mem_finiteRay (ray := M.ray)).mp hx
    have ht0 : t = 0 := (M.ray_mem_boundary_iff t x ht).mp hxb
    have ht' : (M.ray 0 : OnePoint X) = (x : OnePoint X) := by
      rw [← ht0]
      exact ht
    exact OnePoint.coe_injective (ht'.symm.trans M.ray.source')
  · rintro rfl
    exact ⟨Path.source_mem_finiteRay M.ray, M.p_mem_boundary⟩

end RaySlitData

/-- A cut-open presentation of a space `X` along a simple proper ray starting at a boundary point
`p`, with cut space `Y`, cut-open boundary coordinate `theta : C(B, I)` valued in the unit interval
`I = [0, 1]`, and boundary parametrization `gamma : C(I, boundary)` by a loop.

The cut follows the ray: the fibres of the gluing map with at least two points are exactly the
points of the finite ray, the bank values `0` and `1` of `theta` occur exactly over the finite ray
and both occur over each of its points, and the ray meets the original boundary only at `p`.

This is the unit-interval-coordinate presentation intended for the cut-open retraction in the
surface exhaustion theorem (Anghel–Stan, Theorem 12): the boundary loop `gamma` starts and ends
at the base point `p` (`gamma_zero` and `gamma_one`, derived from the ray and bank fields), and
`gamma` is automatically surjective (`CutOpenData.gamma_surjective`). No consistent assignment
of `0` and `1` to the two banks is assumed, and a doubled fibre may have more than two points. -/
structure IntervalRaySlitData (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    extends RaySlitData X Y I where
  /-- The bank coordinates: the cut-open boundary coordinate takes a bank value (`0` or `1`)
  exactly over the finite part of the ray. -/
  theta_bank_iff : ∀ b : cut.B,
      (cut.theta b = 0 ∨ cut.theta b = 1) ↔ (cut.q : Y → X) b ∈ ray.finiteRay
  /-- Both bank coordinates occur over every point of the finite ray. -/
  exists_theta_eq_of_mem_finiteRay : ∀ x ∈ ray.finiteRay, ∀ w ∈ ({0, 1} : Set I),
      ∃ b : cut.B, (cut.q : Y → X) b = x ∧ cut.theta b = w

namespace IntervalRaySlitData

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (M : IntervalRaySlitData X Y)

/-- Every bank parameter is attained over the base point, so `gamma` takes the value `p` there. -/
private theorem gamma_eq_p_of_mem (w : I) (hw : w ∈ ({0, 1} : Set I)) :
    (M.cut.gamma w : X) = M.p := by
  obtain ⟨b, hbq, hbθ⟩ :=
    M.exists_theta_eq_of_mem_finiteRay M.p (Path.source_mem_finiteRay M.ray) w hw
  rw [← hbθ]
  exact (M.cut.compatible_boundary b (by rw [hbq]; exact M.p_mem_boundary)).trans hbq

/-- The boundary parametrization starts at the base point. -/
@[simp]
theorem gamma_zero : (M.cut.gamma 0 : X) = M.p :=
  M.gamma_eq_p_of_mem 0 (by simp)

/-- The boundary parametrization ends at the base point. -/
@[simp]
theorem gamma_one : (M.cut.gamma 1 : X) = M.p :=
  M.gamma_eq_p_of_mem 1 (by simp)

end IntervalRaySlitData

end TauCeti
