/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import TauCeti.Topology.Retraction.CutOpen
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Ray slit presentations and cut-open retractions

This file fixes the minimal topological interface for cutting a space `X` along a simple proper ray
`ray : Path (p : OnePoint X) ∞`. The cut surface and its quotient map are packaged by the existing
`CutOpenData X Y Z` structure. For a real cut-open boundary coordinate `Z = ℝ`, `TietzeExtension ℝ`
applies directly (`cut.theta : C(B, ℝ)`); the interval-coordinate presentation
`IntervalRaySlitModel` below uses `Z = I = [0, 1]`, the natural coordinate space for the two banks
of the ray (`0` on one bank and `1` on the other), and `I` is a Tietze extension space through
Mathlib's `unitInterval.instTietzeExtension` (`Mathlib.Analysis.Complex.Tietze`).

The cut is tied to the ray: the fibres of the gluing map `cut.q` that are doubled (have two
distinct preimages) are exactly the points of the finite ray, and the ray meets the original
boundary only at its base point `p`. A real-coordinate ray-slit presentation is
`RaySlitCore X Y ℝ`; `IntervalRaySlitModel` specializes the coordinate space to `I` and adds the
bank conditions.

Given a ray-slit presentation `M`, `CutOpenData.exists_retraction` applied to `M.cut` yields a
retraction of `X` onto the boundary, provided the cut space is normal and the coordinate space `Z`
is a Tietze extension space.

## Main results

* `TauCeti.finiteRay`: the points of `X` hit by a proper ray before it reaches infinity.
* `TauCeti.mem_finiteRay`, `TauCeti.mem_finiteRay_iff_exists_lt_one`: membership in the finite ray,
  and the characterization by a parameter `t < 1`.
* `TauCeti.RaySlitCore`: the data of a ray-slit presentation — a cut-open presentation `cut` of
  `X`, the base point `p` and the simple proper ray, with the conditions tying the cut to the ray.
  The lemmas `ray_eq_p_iff` and `finiteRay_inter_boundary` are proved at this level.
* `TauCeti.IntervalRaySlitModel`: the unit-interval-coordinate presentation, with a boundary loop
  `gamma : C(I, boundary)` closed at the base point and the bank coordinates `0` and `1` on the
  two banks of the ray.
* `TauCeti.CutOpenData.gamma_surjective` (in `TauCeti.Topology.Retraction.CutOpen`): the boundary
  parametrization of any cut-open presentation is automatically surjective.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6, Theorem 12 (the surface exhaustion theorem). Their proof cuts a
  noncompact surface along a proper ray and applies Tietze extension on the cut-open surface to
  construct a retraction onto the compact core; this file supplies the ray-slit data that such a
  cut produces.
-/

public section

open Set Topology
open scoped unitInterval OnePoint

namespace TauCeti

/-- The finite part of a ray `ray : Path (p : OnePoint X) ∞` in the one-point compactification of
`X`: the set of points of `X` that the ray hits before it reaches the point at infinity. -/
def finiteRay {X : Type*} [TopologicalSpace X] {p : OnePoint X} (ray : Path p ∞) : Set X :=
  {x | ∃ t : I, (ray t : OnePoint X) = x}

/-- A point of `X` lies on the finite part of a ray iff the ray hits it. -/
@[simp]
theorem mem_finiteRay {X : Type*} [TopologicalSpace X] {p : OnePoint X} (ray : Path p ∞)
    {x : X} : x ∈ finiteRay ray ↔ ∃ t : I, (ray t : OnePoint X) = x := Iff.rfl

/-- A point lies on the finite part of a ray iff the ray hits it at a parameter `t < 1`. -/
theorem mem_finiteRay_iff_exists_lt_one {X : Type*} [TopologicalSpace X] {p : OnePoint X}
    (ray : Path p ∞) {x : X} :
    x ∈ finiteRay ray ↔ ∃ t : I, (t : ℝ) < 1 ∧ (ray t : OnePoint X) = x := by
  rw [mem_finiteRay]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ht⟩
    by_contra h
    have ht1 : t = 1 :=
      le_antisymm unitInterval.le_one' (not_lt.mp (unitInterval.coe_lt_one.not.mp h))
    rw [ht1] at ht
    exact OnePoint.coe_ne_infty x (ht.symm.trans ray.target')
  · rintro ⟨t, -, ht⟩
    exact ⟨t, ht⟩

/-- Ray-slit data for coordinate space `Z`: a cut-open presentation `cut` of a space `X` along a
simple proper ray starting at a boundary point `p`, and the conditions tying the cut and the
boundary to the ray. The doubled fibres of the gluing map are exactly the points of the finite
ray, and the ray meets the original boundary only at its base point. A real-coordinate
presentation is `RaySlitCore X Y ℝ`; `IntervalRaySlitModel` specializes `Z` to `I`.

The cut space `Y` is normal in the intended applications (it is a surface with boundary); then
`cut.exists_retraction` applies when `Z` is a Tietze extension space (for example `Z = ℝ` or
`Z = I`). -/
structure RaySlitCore (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    (Z : Type*) [TopologicalSpace Z] where
  /-- The topological cut-open presentation (quotient gluing, cut boundary, coordinate data). -/
  cut : CutOpenData X Y Z
  /-- The base point of the ray on the original boundary. -/
  p : X
  /-- The base point lies on the original boundary. -/
  hp : p ∈ cut.boundary
  /-- The simple proper ray, compactified at the point at infinity. -/
  ray : Path (p : OnePoint X) ∞
  /-- The ray is simple (injective). -/
  ray_injective : Function.Injective ray
  /-- The cut follows the ray: a point of `X` has two distinct preimages under the gluing map
  exactly when it lies on the finite part of the ray. -/
  cut_doubled_iff : ∀ x : X,
      (∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (cut.q : Y → X) y₁ = x ∧ (cut.q : Y → X) y₂ = x) ↔
        x ∈ finiteRay ray
  /-- The ray meets the original boundary only at its base point: a point of `X` hit by the ray
  lies on the original boundary exactly when it is hit at parameter zero. -/
  ray_mem_boundary_iff : ∀ (t : I) (x : X), (ray t : OnePoint X) = x →
    (x ∈ cut.boundary ↔ t = 0)

namespace RaySlitCore

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (M : RaySlitCore X Y Z)

/-- The ray returns to its base point only at parameter zero. -/
theorem ray_eq_p_iff (t : I) : (M.ray t : OnePoint X) = (M.p : OnePoint X) ↔ t = 0 := by
  constructor
  · intro h
    apply M.ray_injective
    calc M.ray t = (M.p : OnePoint X) := h
      _ = M.ray 0 := M.ray.source'.symm
  · rintro rfl
    exact M.ray.source'

/-- The finite ray meets the original boundary exactly in the base point. -/
theorem finiteRay_inter_boundary : finiteRay M.ray ∩ M.cut.boundary = {M.p} := by
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    obtain ⟨t, ht⟩ := (mem_finiteRay (ray := M.ray)).mp hx
    have ht0 : t = 0 := (M.ray_mem_boundary_iff t x ht).mp hxb
    have ht' : (M.ray 0 : OnePoint X) = (x : OnePoint X) := by
      rw [← ht0]
      exact ht
    exact OnePoint.coe_injective (ht'.symm.trans M.ray.source')
  · rintro rfl
    exact ⟨(mem_finiteRay (ray := M.ray)).mpr ⟨0, M.ray.source'⟩, M.hp⟩

end RaySlitCore

/-- A cut-open presentation of a space `X` along a simple proper ray starting at a boundary point
`p`, with cut space `Y`, cut-open boundary coordinate `theta : C(B, I)` valued in the unit interval
`I = [0, 1]`, and boundary parametrization `gamma : C(I, boundary)` by a loop.

The cut follows the ray: the doubled fibres of the gluing map are the finite ray, the bank values
`0` and `1` of `theta` occur exactly over the finite ray and both occur over each of its points,
and the ray meets the original boundary only at `p`.

This is the coordinate presentation for the cut-open retraction in the surface exhaustion theorem
(Anghel–Stan, Theorem 12): the two banks of the ray are sent to `0` and `1`, the boundary loop
`gamma` starts and ends at the base point `p`, and `gamma` is automatically surjective
(`CutOpenData.gamma_surjective`). -/
structure IntervalRaySlitModel (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    extends RaySlitCore X Y I where
  /-- The boundary parametrization is a loop at the base point: it starts at `p`. -/
  gamma_zero : (cut.gamma 0 : X) = p
  /-- The boundary parametrization is closed: its endpoints agree. -/
  gamma_zero_eq_one : (cut.gamma 0 : X) = (cut.gamma 1 : X)
  /-- The bank coordinates: the cut-open boundary coordinate takes a bank value (`0` or `1`)
  exactly over the finite part of the ray. -/
  theta_bank_iff : ∀ b : cut.B,
      (cut.theta b = 0 ∨ cut.theta b = 1) ↔ (cut.q : Y → X) b ∈ finiteRay ray
  /-- Both bank coordinates occur over every point of the finite ray. -/
  theta_bank_mem : ∀ x ∈ finiteRay ray, ∀ w ∈ ({0, 1} : Set I),
      ∃ b : cut.B, (cut.q : Y → X) b = x ∧ cut.theta b = w

namespace IntervalRaySlitModel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (M : IntervalRaySlitModel X Y)

/-- The boundary loop ends at the base point. -/
theorem gamma_one : (M.cut.gamma 1 : X) = M.p :=
  M.gamma_zero_eq_one.symm.trans M.gamma_zero

end IntervalRaySlitModel

end TauCeti
