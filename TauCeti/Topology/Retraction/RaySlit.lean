/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Topology.Retraction.CutOpen
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Ray slit presentations and cut-open retractions

This file fixes the minimal topological interface for cutting a space `X` along a simple proper ray
`ray : Path (p : OnePoint X) ∞`. The cut surface and its quotient map are packaged by the existing
`CutOpenData X Y ℝ` structure, with coordinate space `ℝ` so that `TietzeExtension ℝ` applies
directly; `cut.gamma : C(ℝ, boundary)` parametrizes the original boundary and
`cut.theta : C(B, ℝ)` is the cut-open boundary coordinate. A second presentation
`IntervalRaySlitModel` uses the unit interval `I = [0, 1]` as coordinate space; this is the
natural choice for the two banks of the ray (`0` on one bank and `1` on the other) and is
available because `I` is a retract of `ℝ` and therefore satisfies `TietzeExtension`
(`instTietzeExtensionIcc`).

The geometric construction of the slit topology (local half-disc charts along the ray and the
boundary collar) is deliberately kept out of this file: it is the content that will produce
`RaySlitModel` from a simple proper ray plus boundary chart data. Once a `RaySlitModel` is given,
`RaySlitModel.exists_retraction` yields the actual surface retraction onto the boundary.

## Main results

* `TauCeti.RaySlitModel`: a cut-open presentation of `X` along a simple ray with real boundary
  coordinate `theta` and boundary parametrization `gamma`.
* `TauCeti.RaySlitModel.exists_retraction`: the cut-open space retracts onto `boundary` fixing it
  pointwise, when the cut space is normal.
* `TauCeti.IntervalRaySlitModel`: the unit-interval-coordinate presentation, with a boundary loop
  `gamma : C(I, boundary)`; `exists_retraction` again follows from `CutOpenData.exists_retraction`.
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

/-- The closed unit interval `I = [0, 1]` satisfies the Tietze extension property, as a retract
of `ℝ` via the clamp projection `Set.projIcc`. -/
instance instTietzeExtensionIcc : TietzeExtension I :=
  TietzeExtension.of_retract
    (ι := ⟨Subtype.val, continuous_subtypeVal⟩)
    (r := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩)
    (by
      refine ContinuousMap.ext fun x => ?_
      exact Set.projIcc_of_mem zero_le_one x.property)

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

/-- A cut-open presentation of a space `X` along a simple proper ray starting at a boundary point
`p`, with cut space `Y`, real cut-open boundary coordinate `theta : C(B, ℝ)`, and boundary
parametrization `gamma : C(ℝ, boundary)`.

The cut space `Y` is normal in the intended applications (it is a surface with boundary); then
`exists_retraction` applies. -/
structure RaySlitModel (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y] where
  /-- The topological cut-open presentation (quotient gluing, cut boundary, coordinate data). -/
  cut : CutOpenData X Y ℝ
  /-- The base point of the ray on the original boundary. -/
  p : X
  /-- The base point lies on the original boundary. -/
  hp : p ∈ cut.boundary
  /-- The simple proper ray, compactified at the point at infinity. -/
  ray : Path (p : OnePoint X) ∞
  /-- The ray is simple (injective). -/
  ray_injective : Function.Injective ray

namespace RaySlitModel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (M : RaySlitModel X Y)

/-- The original boundary of the cut-open presentation. -/
abbrev boundary : Set X := M.cut.boundary

/-- The cut-open boundary coordinate `theta : C(B, ℝ)`. -/
abbrev theta : C(M.cut.B, ℝ) := M.cut.theta

/-- The boundary parametrization `gamma : C(ℝ, boundary)`. -/
abbrev gamma : C(ℝ, M.boundary) := M.cut.gamma

/-- The underlying cut-open presentation. -/
abbrev cutOpenData : CutOpenData X Y ℝ := M.cut

/-- The boundary parametrization of a ray-slit model is surjective. -/
theorem gamma_surjective : Function.Surjective M.gamma := M.cut.gamma_surjective

/-- The ray meets the boundary only at its starting point. -/
theorem ray_eq_p_iff (t : I) : (M.ray t : OnePoint X) = (M.p : OnePoint X) ↔ t = 0 := by
  constructor
  · intro h
    apply M.ray_injective
    calc M.ray t = (M.p : OnePoint X) := h
      _ = M.ray 0 := M.ray.source'.symm
  · rintro rfl
    exact M.ray.source'

/-- The cut-open space retracts continuously onto the original boundary, fixing the boundary
pointwise, provided the cut space is normal. -/
theorem exists_retraction [NormalSpace Y] :
    ∃ r : C(X, M.boundary), ∀ x : M.boundary, r x = x := by
  exact M.cut.exists_retraction

end RaySlitModel

/-- A cut-open presentation of a space `X` along a simple proper ray starting at a boundary point
`p`, with cut space `Y`, cut-open boundary coordinate `theta : C(B, I)` valued in the unit interval
`I = [0, 1]`, and boundary parametrization `gamma : C(I, boundary)` by a loop.

This is the natural coordinate presentation for L3: the two banks of the ray are sent to `0` and
`1`, the boundary loop `gamma` has `gamma 0 = gamma 1` at the base point `p`, and `gamma` is
automatically surjective (`CutOpenData.gamma_surjective`). -/
structure IntervalRaySlitModel (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    where
  /-- The topological cut-open presentation with unit-interval boundary coordinate. -/
  cut : CutOpenData X Y I
  /-- The base point of the ray on the original boundary. -/
  p : X
  /-- The base point lies on the original boundary. -/
  hp : p ∈ cut.boundary
  /-- The simple proper ray, compactified at the point at infinity. -/
  ray : Path (p : OnePoint X) ∞
  /-- The ray is simple (injective). -/
  ray_injective : Function.Injective ray
  /-- The boundary parametrization is a loop: its endpoints agree. -/
  gamma_loop : (cut.gamma 0 : X) = (cut.gamma 1 : X)

namespace IntervalRaySlitModel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (M : IntervalRaySlitModel X Y)

/-- The original boundary of the cut-open presentation. -/
abbrev boundary : Set X := M.cut.boundary

/-- The cut-open boundary coordinate `theta : C(B, I)`. -/
abbrev theta : C(M.cut.B, I) := M.cut.theta

/-- The boundary parametrization `gamma : C(I, boundary)`. -/
abbrev gamma : C(I, M.boundary) := M.cut.gamma

/-- The underlying cut-open presentation with unit-interval coordinate. -/
abbrev cutOpenData : CutOpenData X Y I := M.cut

/-- The boundary loop hits the base point at both endpoints. -/
theorem gamma_zero_eq_gamma_one : (M.gamma 0 : X) = (M.gamma 1 : X) := M.gamma_loop

/-- The boundary parametrization of an interval ray-slit model is surjective. -/
theorem gamma_surjective : Function.Surjective M.gamma := M.cut.gamma_surjective

/-- The boundary parametrization data of an interval ray-slit model. -/
def boundaryParametrization : BoundaryParametrization X M.boundary where
  gamma := M.gamma
  gamma_zero_eq_one := M.gamma_loop
  surjective := M.gamma_surjective

/-- The ray meets the boundary only at its starting point. -/
theorem ray_eq_p_iff (t : I) : (M.ray t : OnePoint X) = (M.p : OnePoint X) ↔ t = 0 := by
  constructor
  · intro h
    apply M.ray_injective
    calc M.ray t = (M.p : OnePoint X) := h
      _ = M.ray 0 := M.ray.source'.symm
  · rintro rfl
    exact M.ray.source'

/-- The cut-open space retracts continuously onto the original boundary, fixing the boundary
pointwise, provided the cut space is normal. -/
theorem exists_retraction [NormalSpace Y] :
    ∃ r : C(X, M.boundary), ∀ x : M.boundary, r x = x := by
  exact M.cut.exists_retraction

end IntervalRaySlitModel

end TauCeti
