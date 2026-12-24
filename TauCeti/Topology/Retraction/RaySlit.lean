/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Analysis.Complex.Tietze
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
boundary only at its base point `p`. These data and the lemmas proved from them are packaged in
the parent structure `RaySlitCore`, which is generic in the coordinate space `Z`. There is no
separate real-coordinate wrapper structure: a real-coordinate ray-slit presentation is a
`RaySlitCore X Y ℝ`.

The geometric construction of the slit topology (local half-disc charts along the ray and the
boundary collar) is deliberately kept out of this file: it is the content that will produce a
`RaySlitCore`/`IntervalRaySlitModel` from a simple proper ray plus boundary chart data. Once such
a presentation is given, `CutOpenData.exists_retraction` applied to its underlying presentation
`M.cut` yields the actual surface retraction onto the boundary, provided the cut space is normal
and the coordinate space `Z` is a Tietze extension space.

## Roadmap

The target is `TauCetiRoadmap/ConformalMappingPartII/README.md` §1.1, "Hyperbolic uniformization
of the cover", specifically the surface exhaustion theorem (Anghel–Stan, *Uniformization of
Riemann surfaces revisited*, Theorem 12, pp. 8–10). Its proof cuts a noncompact surface along a
simple proper ray and uses Tietze extension on the cut-open surface to build the retraction onto
the compact core. This file supplies the ray-slit data that the cut construction produces and that
the slit interface of `TauCeti.Topology.Retraction.SlitTopology` packages:

* `TauCeti.finiteRay`, `TauCeti.mem_finiteRay_iff`: the finite part of the proper ray, the locus
  where the cut gluing map doubles its fibres;
* `TauCeti.RaySlitCore`: the cut-open presentation together with the base point, the simple proper
  ray and the conditions tying the cut to the ray;
* `TauCeti.IntervalRaySlitModel`: the interval-coordinate specialization with the bank conditions
  `theta b = 0 ∨ theta b = 1` exactly over the finite ray;
* `TauCeti.BoundaryParametrization`: the loop parametrization of the original boundary supplied by
  the boundary data of the exhaustion;
* `TauCeti.CutOpenData.gamma_surjective`: the automatic surjectivity of the boundary
  parametrization of any cut-open presentation.

## Main results

* `TauCeti.finiteRay`: the points of `X` hit by a proper ray before it reaches infinity.
* `TauCeti.RaySlitCore`: the data of a ray-slit presentation — a cut-open presentation `cut` of
  `X`, the base point `p` and the simple proper ray, with the conditions tying the cut to the ray.
  The lemmas `doubled_iff`, `ray_eq_p_iff`, `raySet_inter_boundary` and `gamma_surjective` are
  proved once at this level.
* `TauCeti.IntervalRaySlitModel`: the unit-interval-coordinate presentation, with a boundary loop
  `gamma : C(I, boundary)` closed at the base point and the bank coordinates `0` and `1` on the
  two banks of the ray. A real-coordinate presentation is `TauCeti.RaySlitCore X Y ℝ`.
* `TauCeti.BoundaryParametrization`: the boundary loop data alone (continuous surjection
  `gamma : C(I, boundary)` with equal endpoints), which is the input a slit construction must
  supply for the original boundary.
* `TauCeti.CutOpenData.gamma_surjective`: the boundary parametrization of any cut-open
  presentation is automatically surjective.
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
theorem mem_finiteRay {X : Type*} [TopologicalSpace X] {p : OnePoint X} (ray : Path p ∞) {x : X} :
    x ∈ finiteRay ray ↔ ∃ t : I, (ray t : OnePoint X) = x := Iff.rfl

/-- A point lies on the finite part of a ray iff the ray hits it at a parameter `t < 1`. -/
theorem mem_finiteRay_iff {X : Type*} [TopologicalSpace X] {p : OnePoint X} (ray : Path p ∞)
    {x : X} :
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

namespace CutOpenData

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The boundary parametrization of a cut-open presentation is automatically surjective: every
boundary point is hit by the boundary part of the cut space, and `gamma ∘ theta` agrees with the
gluing map there. -/
theorem gamma_surjective (P : CutOpenData X Y Z) : Function.Surjective P.gamma := by
  intro x
  have hx : (x : X) ∈ (P.q : Y → X) '' (P.B ∩ (P.q : Y → X) ⁻¹' P.boundary) := by
    rw [P.image_boundary]
    exact x.property
  obtain ⟨b, hb, hqb⟩ := hx
  refine ⟨P.theta ⟨b, hb.1⟩, ?_⟩
  apply Subtype.ext
  rw [P.compatible_boundary ⟨b, hb.1⟩ hb.2]
  exact hqb

end CutOpenData

/-- A parametrization of a boundary by a loop on the unit interval: a continuous surjection
`gamma : C(I, boundary)` whose endpoints agree. This is the boundary input that a slit construction
must supply; `IntervalRaySlitModel` packages it together with the cut-open presentation and the
simple ray. -/
structure BoundaryParametrization (X : Type*) [TopologicalSpace X] (boundary : Set X) where
  /-- The boundary loop. -/
  gamma : C(I, boundary)
  /-- The loop is closed: both endpoints are the same boundary point. -/
  gamma_zero_eq_one : (gamma 0 : X) = (gamma 1 : X)
  /-- The loop covers the whole boundary. -/
  surjective : Function.Surjective gamma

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

/-- The original boundary of the cut-open presentation. -/
abbrev boundary : Set X := M.cut.boundary

/-- The cut-open boundary coordinate. -/
abbrev theta : C(M.cut.B, Z) := M.cut.theta

/-- The boundary parametrization. -/
abbrev gamma : C(Z, M.boundary) := M.cut.gamma

/-- The finite part of the ray, as a subset of `X`. -/
abbrev raySet : Set X := finiteRay M.ray

/-- The boundary parametrization of a ray-slit model is surjective. -/
theorem gamma_surjective : Function.Surjective M.gamma := M.cut.gamma_surjective

/-- The cut follows the ray: the doubled fibres of the gluing map are exactly the points of the
finite ray. -/
theorem doubled_iff {x : X} :
    (∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (M.cut.q : Y → X) y₁ = x ∧ (M.cut.q : Y → X) y₂ = x) ↔
      x ∈ M.raySet :=
  M.cut_doubled_iff x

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
theorem raySet_inter_boundary : M.raySet ∩ M.boundary = {M.p} := by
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

This is the natural coordinate presentation for L3: the two banks of the ray are sent to `0` and
`1`, the boundary loop `gamma` starts and ends at the base point `p`, and `gamma` is
automatically surjective (`CutOpenData.gamma_surjective`). -/
structure IntervalRaySlitModel (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    extends RaySlitCore X Y I where
  /-- The boundary parametrization is a loop at the base point: it starts at `p`. -/
  gamma_zero : (cut.gamma 0 : X) = p
  /-- The boundary parametrization is closed: its endpoints agree. -/
  gamma_loop : (cut.gamma 0 : X) = (cut.gamma 1 : X)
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
theorem gamma_one : (M.gamma 1 : X) = M.p := M.gamma_loop.symm.trans M.gamma_zero

/-- The boundary parametrization data of an interval ray-slit model. -/
def boundaryParametrization : BoundaryParametrization X M.boundary where
  gamma := M.gamma
  gamma_zero_eq_one := M.gamma_loop
  surjective := M.gamma_surjective

end IntervalRaySlitModel

end TauCeti
