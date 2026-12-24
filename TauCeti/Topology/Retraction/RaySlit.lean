/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Path
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
public import TauCeti.Topology.Retraction.CutOpen

/-!
# Ray-slit presentations

This file fixes the minimal topological interface for cutting a space `X` along a simple proper ray
`ray : Path (p : OnePoint X) ∞`. The cut surface and its quotient map are packaged by the existing
`CutOpenData X Y Z` structure. For a real cut-open boundary coordinate `Z = ℝ`, `TietzeExtension ℝ`
applies directly (`cut.theta : C(B, ℝ)`); the interval-coordinate presentation
`IntervalRaySlitModel` below uses `Z = I = [0, 1]`, the coordinate space of the cut-open boundary
coordinate `theta`. There `theta` takes a value in `{0, 1}` exactly over the finite ray, with both
values occurring over every point of it; `I` is a Tietze extension space through Mathlib's
`unitInterval.instTietzeExtension` (`Mathlib.Analysis.Complex.Tietze`).

The cut is tied to the ray: the fibres of the gluing map `cut.q` with at least two points are
exactly the points of the finite ray, and the ray meets the original boundary only at its base
point `p`. A real-coordinate ray-slit presentation is `RaySlitCore X Y ℝ`;
`IntervalRaySlitModel` specializes the coordinate space to `I` and adds the endpoint conditions
for `gamma` and `theta`.

The boundary parametrization `gamma` of any cut-open presentation is automatically surjective
(`TauCeti.CutOpenData.gamma_surjective`, in `TauCeti.Topology.Retraction.CutOpen`).

Given a ray-slit presentation `M`, `CutOpenData.exists_retraction` applied to `M.cut` yields a
retraction of `X` onto the original boundary, provided the cut space is normal and the coordinate
space `Z` is a Tietze extension space. For `IntervalRaySlitModel` this is packaged as
`IntervalRaySlitModel.exists_retraction`. The explicit model `cylinderSlitModel` below realizes the
interface: it cuts the closed cylinder `S¹ × [1, ∞)` along the ray `{0} × [1, ∞)` from its
boundary circle to infinity; its cut space `I × [1, ∞)` is normal, so the retraction theorem
applies to it.

## Main results

* `Path.finiteRay`: the image in `X` of a proper ray, i.e. the points of `X` hit by the ray.
* `Path.mem_finiteRay`, `Path.mem_finiteRay_iff_exists_lt_one`: membership in the finite ray,
  and the characterization by a parameter `t < 1`.
* `TauCeti.RaySlitCore`: the data of a ray-slit presentation — a cut-open presentation `cut` of
  `X`, the base point `p` and the simple proper ray, with the conditions tying the cut to the ray.
  The lemmas `ray_eq_p_iff` and `finiteRay_inter_boundary` are proved at this level.
* `TauCeti.IntervalRaySlitModel`: the unit-interval-coordinate presentation, with a boundary loop
  `gamma : C(I, boundary)` closed at the base point and a cut-open boundary coordinate `theta`
  that takes a value in `{0, 1}` exactly over the finite ray, with both values occurring over
  every point of it.
* `TauCeti.IntervalRaySlitModel.exists_retraction`: an interval ray-slit model with normal cut
  space retracts `X` onto the original boundary (the Tietze-extension step of the exhaustion
  theorem).
* `TauCeti.IntervalRaySlitModel.gamma_surjective`: the boundary parametrization of an interval
  ray-slit model is surjective.
* `TauCeti.SlitCylinder`, `TauCeti.SlitCylinderCut`: the closed cylinder `S¹ × [1, ∞)` and its
  cut space `I × [1, ∞)` used by the explicit model.
* `TauCeti.cylinderSlitModel`: the closed cylinder `S¹ × [1, ∞)` cut along the proper ray
  `{0} × [1, ∞)` from the boundary circle `S¹ × {1}` to infinity, an explicit
  `IntervalRaySlitModel` realizing the interface.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6, Theorem 12 (the surface exhaustion theorem). Their proof cuts a
  noncompact surface along a proper ray and applies Tietze extension on the cut-open surface to
  construct a retraction onto the compact core; this file supplies the ray-slit data that such a
  cut produces.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace Path

/-- The finite part of a ray `ray : Path (p : OnePoint X) ∞` in the one-point compactification of
`X`: the image of the ray in `X`, i.e. the set of points of `X` that the ray hits (necessarily at
parameters `t < 1`, see `Path.mem_finiteRay_iff_exists_lt_one`). -/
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

end Path

namespace TauCeti

/-- Ray-slit data for coordinate space `Z`: a cut-open presentation `cut` of a space `X` along a
simple proper ray starting at a boundary point `p`, and the conditions tying the cut and the
boundary to the ray. The fibres of the gluing map with at least two points are exactly the points
of the finite ray, and the ray meets the original boundary only at its base point. A real-coordinate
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
  p_mem_boundary : p ∈ cut.boundary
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

namespace RaySlitCore

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (M : RaySlitCore X Y Z)

/-- The ray returns to its base point only at parameter zero. -/
@[simp]
theorem ray_eq_p_iff (t : I) : (M.ray t : OnePoint X) = (M.p : OnePoint X) ↔ t = 0 := by
  exact M.ray_injective.eq_iff' M.ray.source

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
    exact ⟨(Path.mem_finiteRay (ray := M.ray)).mpr ⟨0, M.ray.source'⟩, M.p_mem_boundary⟩

end RaySlitCore

/-- A cut-open presentation of a space `X` along a simple proper ray starting at a boundary point
`p`, with cut space `Y`, cut-open boundary coordinate `theta : C(B, I)` valued in the unit interval
`I = [0, 1]`, and boundary parametrization `gamma : C(I, boundary)` by a loop.

The cut follows the ray: the fibres of the gluing map with at least two points are exactly the
points of the finite ray, the bank values `0` and `1` of `theta` occur exactly over the finite ray
and both occur over each of its points, and the ray meets the original boundary only at `p`.

This is the coordinate presentation for the cut-open retraction in the surface exhaustion theorem
(Anghel–Stan, Theorem 12): the boundary loop `gamma` starts and ends at the base point `p`, and
`gamma` is automatically surjective (`CutOpenData.gamma_surjective`). No consistent assignment of
`0` and `1` to the two banks is assumed, and a doubled fibre may have more than two points. -/
structure IntervalRaySlitModel (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    extends RaySlitCore X Y I where
  /-- The boundary parametrization is a loop at the base point: it starts at `p`. -/
  gamma_zero : (cut.gamma 0 : X) = p
  /-- The boundary parametrization is closed: its endpoints agree. -/
  gamma_zero_eq_one : (cut.gamma 0 : X) = (cut.gamma 1 : X)
  /-- The bank coordinates: the cut-open boundary coordinate takes a bank value (`0` or `1`)
  exactly over the finite part of the ray. -/
  theta_bank_iff : ∀ b : cut.B,
      (cut.theta b = 0 ∨ cut.theta b = 1) ↔ (cut.q : Y → X) b ∈ ray.finiteRay
  /-- Both bank coordinates occur over every point of the finite ray. -/
  exists_theta_eq_of_mem_finiteRay : ∀ x ∈ ray.finiteRay, ∀ w ∈ ({0, 1} : Set I),
      ∃ b : cut.B, (cut.q : Y → X) b = x ∧ cut.theta b = w

namespace IntervalRaySlitModel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (M : IntervalRaySlitModel X Y)

/-- The boundary loop ends at the base point. -/
@[simp]
theorem gamma_one : (M.cut.gamma 1 : X) = M.p :=
  M.gamma_zero_eq_one.symm.trans M.gamma_zero

/-- The retraction step of the surface exhaustion theorem for an interval ray-slit model: when the
cut space `Y` is normal, `X` retracts continuously onto its original boundary, fixing it
pointwise. -/
theorem exists_retraction (M : IntervalRaySlitModel X Y) [NormalSpace Y] :
    ∃ r : C(X, M.cut.boundary), ∀ x : M.cut.boundary, r x = x :=
  M.cut.exists_retraction

/-- The boundary parametrization of an interval ray-slit model is surjective onto the original
boundary. -/
theorem gamma_surjective (M : IntervalRaySlitModel X Y) : Function.Surjective M.cut.gamma :=
  M.cut.gamma_surjective

end IntervalRaySlitModel

attribute [simp] IntervalRaySlitModel.gamma_zero

/-- The closed cylinder `S¹ × [1, ∞)`, with boundary circle `S¹ × {1}`. -/
abbrev SlitCylinder := UnitAddCircle × Set.Ici (1 : ℝ)

/-- The finite part `[1, ∞)` of the ray, as a point of the ray's second coordinate. -/
private noncomputable def cylinderRadius (t : I) : Set.Ici (1 : ℝ) :=
  if h : (t : ℝ) < 1 then
    ⟨1 / (1 - (t : ℝ)), by
      have ht : 0 < 1 - (t : ℝ) := sub_pos.mpr h
      have htle : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
      exact (one_le_div ht).mpr htle⟩
  else ⟨1, by simp⟩

/-- The ray `t ↦ (0, 1 / (1 - t))` in `S¹ × [1, ∞)`, compactified at `∞`. -/
private noncomputable def cylinderRayFun (t : I) : OnePoint SlitCylinder :=
  if (t : ℝ) < 1 then ((0, cylinderRadius t) : SlitCylinder) else ∞

private theorem cylinderRayFun_of_lt {t : I} (h : (t : ℝ) < 1) :
    cylinderRayFun t = ((0, cylinderRadius t) : SlitCylinder) := by
  simp [cylinderRayFun, h]

private theorem cylinderRayFun_one : cylinderRayFun 1 = ∞ := by
  simp [cylinderRayFun]

private theorem cylinderRadius_of_lt {t : I} (h : (t : ℝ) < 1) :
    (cylinderRadius t : ℝ) = 1 / (1 - (t : ℝ)) := by
  simp [cylinderRadius, h]

private theorem cylinder_eq_one_of_not_lt {t : I} (h : ¬ (t : ℝ) < 1) : t = 1 := by
  apply Subtype.ext
  have hle : (t : ℝ) ≤ 1 := t.property.2
  have hge : (1 : ℝ) ≤ t := le_of_not_gt h
  exact le_antisymm hle (by simpa using hge)

private theorem cylinderRay_point_coe (t : I) :
    cylinderRayFun t = ((0, cylinderRadius t) : SlitCylinder) ∨ cylinderRayFun t = ∞ := by
  by_cases h : (t : ℝ) < 1
  · left; exact cylinderRayFun_of_lt h
  · right
    rw [cylinder_eq_one_of_not_lt h, cylinderRayFun_one]

/-- The compactified ray tends to infinity at parameter `1`. -/
private theorem cylinderRayFun_tendsto_infty : Tendsto cylinderRayFun (𝓝 (1 : I)) (𝓝 ∞) := by
  change map cylinderRayFun (𝓝 (1 : I)) ≤ 𝓝 ∞
  rw [OnePoint.le_nhds_infty]
  intro s _ hsc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ s, (x.2 : ℝ) ≤ M := by
    have hcont : Continuous (fun x : SlitCylinder => (x.2 : ℝ)) :=
      continuous_subtypeVal.comp continuous_snd
    have hcomp : IsCompact ((fun x : SlitCylinder => (x.2 : ℝ)) '' s) := hsc.image hcont
    have hb := hcomp.isBounded
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hb
    obtain ⟨r, hr⟩ := hb
    refine ⟨r, fun x hx => ?_⟩
    have hxr := hr ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxr
    exact (le_abs_self _).trans hxr
  let N : ℝ := max M 0 + 1
  have hNpos : 0 < N := lt_of_le_of_lt (le_max_right M 0) (lt_add_one _)
  have hMN : M < N := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  let U : Set I := {t | 1 - 1 / N < (t : ℝ)}
  have hUopen : IsOpen U := isOpen_Ioi.preimage continuous_subtypeVal
  have h1U : (1 : I) ∈ U := by
    change 1 - 1 / N < (1 : ℝ)
    have : 0 < 1 / N := by positivity
    linarith
  change ∀ᶠ t in 𝓝 (1 : I), cylinderRayFun t ∈ (OnePoint.some '' sᶜ ∪ {∞})
  refine Filter.Eventually.mono (hUopen.mem_nhds h1U) ?_
  intro t ht
  by_cases hlt : (t : ℝ) < 1
  · left
    rw [cylinderRayFun_of_lt hlt]
    refine ⟨(0, cylinderRadius t), ?_, rfl⟩
    intro hmem
    have hbound := hM (0, cylinderRadius t) hmem
    have hrad : (cylinderRadius t : ℝ) = 1 / (1 - (t : ℝ)) := cylinderRadius_of_lt hlt
    have hden : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt
    have htlt : 1 - (t : ℝ) < 1 / N := by
      have : 1 - 1 / N < (t : ℝ) := ht
      linarith
    have hNmul : N * (1 - (t : ℝ)) < 1 := by
      calc N * (1 - (t : ℝ)) < N * (1 / N) := by
            exact mul_lt_mul_of_pos_left htlt hNpos
        _ = 1 := mul_one_div_cancel hNpos.ne'
    have hgt : N < 1 / (1 - (t : ℝ)) := by
      rw [lt_div_iff₀ hden]
      exact hNmul
    rw [hrad] at hbound
    linarith
  · right
    rw [cylinder_eq_one_of_not_lt hlt, cylinderRayFun_one]
    simp

/-- The compactified ray is continuous on the unit interval. -/
private theorem cylinderRayFun_continuous : Continuous cylinderRayFun := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases h₀ : (t₀ : ℝ) < 1
  · have hU : {t : I | (t : ℝ) < 1} ∈ 𝓝 t₀ :=
      (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds h₀
    have hrad : ContinuousAt cylinderRadius t₀ := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have hEq : (fun t : I => (cylinderRadius t : ℝ)) =ᶠ[𝓝 t₀] fun t => 1 / (1 - (t : ℝ)) := by
        filter_upwards [hU] with t ht
        exact cylinderRadius_of_lt ht
      have hden : ContinuousAt (fun t : I => (1 : ℝ) - (t : ℝ)) t₀ :=
        continuousAt_const.sub continuous_subtypeVal.continuousAt
      have hne : (1 : ℝ) - (t₀ : ℝ) ≠ 0 := by linarith
      have hbase : ContinuousAt (fun t : I => (1 : ℝ) / (1 - (t : ℝ))) t₀ :=
        continuousAt_const.div hden hne
      rw [cylinderRadius_of_lt h₀]
      exact Filter.Tendsto.congr' hEq.symm hbase
    have hcont : ContinuousAt (fun t : I => ((0, cylinderRadius t) : SlitCylinder)) t₀ :=
      ContinuousAt.prodMk (continuousAt_const (y := (0 : UnitAddCircle))) hrad
    have hcoe : ContinuousAt
        (fun t : I => (↑((0, cylinderRadius t) : SlitCylinder) : OnePoint SlitCylinder)) t₀ :=
      OnePoint.continuous_coe.continuousAt.comp hcont
    refine hcoe.congr ?_
    filter_upwards [hU] with t ht
    exact (cylinderRayFun_of_lt ht).symm
  · have ht1 : t₀ = 1 := cylinder_eq_one_of_not_lt h₀
    rw [ht1]
    change Tendsto cylinderRayFun (𝓝 (1 : I)) (𝓝 (cylinderRayFun 1))
    rw [cylinderRayFun_one]
    exact cylinderRayFun_tendsto_infty

/-- The base point of the cylinder ray on its boundary circle. -/
private def cylinderBase : SlitCylinder := (0, ⟨1, by simp⟩)

/-- The compactified ray as a path from the base point to infinity. -/
private noncomputable def cylinderRay :
    Path ((↑cylinderBase : OnePoint SlitCylinder)) (∞ : OnePoint SlitCylinder) where
  toFun := cylinderRayFun
  continuous_toFun := cylinderRayFun_continuous
  source' := by
    rw [cylinderRayFun_of_lt (by norm_num : ((0 : I) : ℝ) < 1)]
    rw [OnePoint.coe_injective.eq_iff]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [cylinderBase, cylinderRadius_of_lt (by norm_num : ((0 : I) : ℝ) < 1)]
  target' := cylinderRayFun_one

/-- The finite part of the cylinder ray is the ray `{0} × [1, ∞)`. -/
private theorem cylinder_finiteRay : cylinderRay.finiteRay = {x : SlitCylinder | x.1 = 0} := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    change cylinderRayFun t = (↑x : OnePoint SlitCylinder) at ht
    rcases cylinderRay_point_coe t with h | h
    · rw [h] at ht
      have hx := OnePoint.coe_injective ht
      rw [← hx]
      rfl
    · rw [h] at ht
      exact absurd ht.symm (OnePoint.coe_ne_infty x)
  · intro hx
    have hxr : 1 ≤ (x.2 : ℝ) := x.2.property
    have hxpos : 0 < (x.2 : ℝ) := lt_of_lt_of_le zero_lt_one hxr
    let t₀ : I := ⟨1 - 1 / (x.2 : ℝ), by
      have h1 : 1 / (x.2 : ℝ) ≤ 1 := (div_le_one hxpos).mpr hxr
      linarith,
      by
      have : 0 < 1 / (x.2 : ℝ) := by positivity
      linarith⟩
    refine ⟨t₀, ?_⟩
    change cylinderRayFun t₀ = (↑x : OnePoint SlitCylinder)
    have hlt : (t₀ : ℝ) < 1 := by
      have : 0 < 1 / (x.2 : ℝ) := by positivity
      change 1 - 1 / (x.2 : ℝ) < 1
      linarith
    rw [cylinderRayFun_of_lt hlt]
    rw [OnePoint.coe_injective.eq_iff]
    apply Prod.ext
    · exact hx.symm
    · apply Subtype.ext
      simp only [cylinderRadius_of_lt hlt]
      change 1 / (1 - (1 - 1 / (x.2 : ℝ))) = (x.2 : ℝ)
      field_simp
      ring

/-- The cut space of the cylinder slit: the unit interval times the radial halfline. -/
abbrev SlitCylinderCut := I × Set.Ici (1 : ℝ)

/-- A point of the circle is zero exactly at the two endpoints of the unit interval. -/
private theorem cylinder_ofUnitInterval_eq_zero_iff (t : I) :
    AddCircle.ofUnitInterval (1 : ℝ) t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [← AddCircle.ofUnitInterval_zero (p := 1), AddCircle.ofUnitInterval_eq_ofUnitInterval_iff]
  simp

/-- The boundary circle `S¹ × {1}` of the cylinder. -/
private def cylinderBoundary : Set SlitCylinder := {x | (x.2 : ℝ) = 1}

/-- The cut boundary of the cylinder slit: the boundary circle together with the two banks of
the ray `{0} × [1, ∞)`. -/
private def cylinderB : Set SlitCylinderCut :=
  {b | (b.2 : ℝ) = 1} ∪ {b | b.1 = 0} ∪ {b | b.1 = 1}

/-- The gluing map of the cylinder slit: wrap the unit interval around the circle and keep the
radius. -/
private noncomputable def cylinderQ : C(SlitCylinderCut, SlitCylinder) where
  toFun p := (AddCircle.ofUnitInterval (1 : ℝ) p.1, p.2)
  continuous_toFun :=
    Continuous.prodMk ((AddCircle.ofUnitInterval (1 : ℝ)).continuous.comp continuous_fst)
      continuous_snd

/-- The cut-open boundary coordinate of the cylinder slit: the unit-interval coordinate. -/
private noncomputable def cylinderTheta : C(cylinderB, I) where
  toFun b := b.val.1
  continuous_toFun := continuous_fst.comp continuous_subtypeVal

/-- The boundary parametrization of the cylinder slit: the boundary circle. -/
private noncomputable def cylinderGamma : C(I, cylinderBoundary) where
  toFun t := ⟨(AddCircle.ofUnitInterval (1 : ℝ) t, (⟨1, by simp⟩ : Set.Ici (1 : ℝ))),
    by simp [cylinderBoundary]⟩
  continuous_toFun :=
    Continuous.subtype_mk (p := fun x : SlitCylinder => x ∈ cylinderBoundary)
      (f := fun t : I => ((AddCircle.ofUnitInterval (1 : ℝ) t,
        (⟨1, by simp⟩ : Set.Ici (1 : ℝ)))))
      (Continuous.prodMk (AddCircle.ofUnitInterval (1 : ℝ)).continuous continuous_const)
      (fun t => by simp [cylinderBoundary])

private theorem cylinderB_isClosed : IsClosed cylinderB := by
  have h1 : IsClosed {b : SlitCylinderCut | (b.2 : ℝ) = 1} :=
    isClosed_eq (continuous_subtypeVal.comp continuous_snd) continuous_const
  have h2 : IsClosed {b : SlitCylinderCut | b.1 = 0} :=
    isClosed_eq continuous_fst continuous_const
  have h3 : IsClosed {b : SlitCylinderCut | b.1 = 1} :=
    isClosed_eq continuous_fst continuous_const
  exact (h1.union h2).union h3

private theorem cylinderQ_isQuotientMap :
    IsQuotientMap (cylinderQ : SlitCylinderCut → SlitCylinder) := by
  have hcont : Continuous (cylinderQ : SlitCylinderCut → SlitCylinder) := cylinderQ.continuous
  have hclosed : IsClosedMap (cylinderQ : SlitCylinderCut → SlitCylinder) :=
    ((AddCircle.ofUnitInterval (1 : ℝ)).continuous.isProperMap.prodMap
      isProperMap_id).isClosedMap
  have hsurj : Function.Surjective (cylinderQ : SlitCylinderCut → SlitCylinder) := by
    intro x
    obtain ⟨t, ht⟩ := AddCircle.surjective_ofUnitInterval (p := 1) x.1
    refine ⟨(t, x.2), ?_⟩
    apply Prod.ext
    · exact ht
    · rfl
  exact hclosed.isQuotientMap hcont hsurj

private theorem cylinderQ_preimage_image_B_subset :
    (cylinderQ : SlitCylinderCut → SlitCylinder) ⁻¹'
        ((cylinderQ : SlitCylinderCut → SlitCylinder) '' cylinderB) ⊆ cylinderB := by
  intro y hy
  simp only [Set.mem_preimage, Set.mem_image] at hy
  obtain ⟨b, hb, hqb⟩ := hy
  have hf : AddCircle.ofUnitInterval (1 : ℝ) b.1 = AddCircle.ofUnitInterval (1 : ℝ) y.1 :=
    congrArg (fun x : SlitCylinder => x.1) hqb
  have hr : b.2 = y.2 := congrArg (fun x : SlitCylinder => x.2) hqb
  simp only [cylinderB, Set.mem_union, Set.mem_ofPred_eq] at hb ⊢
  rcases hb with (hrb | hb0) | hb1
  · left; left
    have hrv : (b.2 : ℝ) = (y.2 : ℝ) :=
      congrArg (fun z : Set.Ici (1 : ℝ) => (z : ℝ)) hr
    rw [← hrv]
    exact hrb
  · rcases (cylinder_ofUnitInterval_eq_zero_iff y.1).mp (by
        rw [← hf, hb0]
        exact AddCircle.ofUnitInterval_zero) with h0 | h1
    · left; right; exact h0
    · right; exact h1
  · rcases (cylinder_ofUnitInterval_eq_zero_iff y.1).mp (by
        rw [← hf, hb1]
        exact AddCircle.ofUnitInterval_one) with h0 | h1
    · left; right; exact h0
    · right; exact h1

private theorem cylinderQ_injOn_compl_B :
    Set.InjOn (cylinderQ : SlitCylinderCut → SlitCylinder) cylinderBᶜ := by
  intro y₁ hy₁ y₂ _ hq
  have hf : AddCircle.ofUnitInterval (1 : ℝ) y₁.1 = AddCircle.ofUnitInterval (1 : ℝ) y₂.1 := by
    have := congrArg (fun x : SlitCylinder => x.1) hq
    simpa [cylinderQ] using this
  have hr : y₁.2 = y₂.2 := by
    have := congrArg (fun x : SlitCylinder => x.2) hq
    simpa [cylinderQ] using this
  have h₁0 : y₁.1 ≠ 0 := by
    intro h0
    apply hy₁
    simp [cylinderB, h0]
  have h₁1 : y₁.1 ≠ 1 := by
    intro h1
    apply hy₁
    simp [cylinderB, h1]
  rcases (AddCircle.ofUnitInterval_eq_ofUnitInterval_iff (p := 1)).mp hf with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Prod.ext h hr
  · exact absurd h h₁0
  · exact absurd h h₁1

private theorem cylinderQ_image_boundary :
    (cylinderQ : SlitCylinderCut → SlitCylinder) ''
        (cylinderB ∩ (cylinderQ : SlitCylinderCut → SlitCylinder) ⁻¹' cylinderBoundary) =
      cylinderBoundary := by
  ext x
  constructor
  · rintro ⟨b, ⟨_, hbnd⟩, rfl⟩
    exact hbnd
  · intro hx
    have hx1 : (x.2 : ℝ) = 1 := by simpa [cylinderBoundary] using hx
    obtain ⟨t, ht⟩ := AddCircle.surjective_ofUnitInterval (p := 1) x.1
    refine ⟨(t, x.2), ⟨?_, ?_⟩, ?_⟩
    · simp [cylinderB, hx1]
    · simp [cylinderQ, cylinderBoundary, hx1]
    · apply Prod.ext
      · exact ht
      · rfl

private theorem cylinderQ_compatible_boundary :
    ∀ (b : cylinderB), cylinderQ (b : SlitCylinderCut) ∈ cylinderBoundary →
      (↑(cylinderGamma (cylinderTheta b)) : SlitCylinder) = cylinderQ b := by
  intro b hb
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    have hb' : ((b : SlitCylinderCut).2 : ℝ) = 1 := by
      simpa [cylinderQ, cylinderBoundary] using hb
    exact hb'.symm

private theorem cylinderQ_factorsThrough :
    Function.FactorsThrough (fun b : cylinderB => cylinderGamma (cylinderTheta b))
      (fun b : cylinderB => cylinderQ b) := by
  intro b₁ b₂ hq
  apply Subtype.ext
  apply Prod.ext
  · have hf : AddCircle.ofUnitInterval (1 : ℝ) b₁.val.1 =
        AddCircle.ofUnitInterval (1 : ℝ) b₂.val.1 := by
      have := congrArg (fun x : SlitCylinder => x.1) hq
      simpa [cylinderQ] using this
    exact hf
  · apply Subtype.ext
    rfl

/-- The ray of the cylinder slit is injective. -/
private theorem cylinderRay_injective : Function.Injective cylinderRayFun := by
  intro t₁ t₂ h
  have hinfty : ∀ t : I, cylinderRayFun t = ∞ → t = 1 := by
    intro t ht
    by_contra hne
    have hlt : (t : ℝ) < 1 :=
      lt_of_le_of_ne t.property.2 (by intro h'; exact hne (Subtype.ext h'))
    rw [cylinderRayFun_of_lt hlt] at ht
    exact OnePoint.coe_ne_infty _ ht
  by_cases h₁ : t₁ = 1
  · rw [h₁, cylinderRayFun_one] at h
    rw [h₁, hinfty t₂ h.symm]
  · by_cases h₂ : t₂ = 1
    · rw [h₂, cylinderRayFun_one] at h
      rw [hinfty t₁ h, h₂]
    · have ht₁ : (t₁ : ℝ) < 1 :=
        lt_of_le_of_ne t₁.property.2 (by intro h'; exact h₁ (Subtype.ext h'))
      have ht₂ : (t₂ : ℝ) < 1 :=
        lt_of_le_of_ne t₂.property.2 (by intro h'; exact h₂ (Subtype.ext h'))
      rw [cylinderRayFun_of_lt ht₁, cylinderRayFun_of_lt ht₂,
        OnePoint.coe_injective.eq_iff] at h
      have hr : (cylinderRadius t₁ : ℝ) = (cylinderRadius t₂ : ℝ) :=
        congrArg (fun z : Set.Ici (1 : ℝ) => (z : ℝ)) (congrArg Prod.snd h)
      rw [cylinderRadius_of_lt ht₁, cylinderRadius_of_lt ht₂] at hr
      have hsub : (1 - (t₁ : ℝ))⁻¹ = (1 - (t₂ : ℝ))⁻¹ := by
        simpa [one_div] using hr
      have hEq : 1 - (t₁ : ℝ) = 1 - (t₂ : ℝ) := inv_injective hsub
      apply Subtype.ext
      linarith

private theorem cylinder_doubled_iff (x : SlitCylinder) :
    (∃ y₁ y₂ : SlitCylinderCut, y₁ ≠ y₂ ∧ cylinderQ y₁ = x ∧ cylinderQ y₂ = x) ↔
      x ∈ cylinderRay.finiteRay := by
  rw [cylinder_finiteRay]
  constructor
  · rintro ⟨y₁, y₂, hne, hq1, hq2⟩
    by_contra hx
    have hq1' : AddCircle.ofUnitInterval (1 : ℝ) y₁.1 = x.1 := by
      have := congrArg (fun z : SlitCylinder => z.1) hq1
      simpa [cylinderQ] using this
    have hq2' : AddCircle.ofUnitInterval (1 : ℝ) y₂.1 = x.1 := by
      have := congrArg (fun z : SlitCylinder => z.1) hq2
      simpa [cylinderQ] using this
    have hf : AddCircle.ofUnitInterval (1 : ℝ) y₁.1 = AddCircle.ofUnitInterval (1 : ℝ) y₂.1 :=
      hq1'.trans hq2'.symm
    have h₂ : y₁.2 = y₂.2 := by
      have := congrArg (fun z : SlitCylinder => z.2) (hq1.trans hq2.symm)
      simpa [cylinderQ] using this
    rcases (AddCircle.ofUnitInterval_eq_ofUnitInterval_iff (p := 1)).mp hf with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hne (Prod.ext h h₂)
    · apply hx
      change x.1 = 0
      rw [← hq1', h]
      exact AddCircle.ofUnitInterval_zero
    · apply hx
      change x.1 = 0
      rw [← hq1', h]
      exact AddCircle.ofUnitInterval_one
  · intro hx
    have hx1 : x.1 = 0 := hx
    refine ⟨(0, x.2), (1, x.2), ?_, ?_, ?_⟩
    · intro h
      have h' : (0 : ℝ) = 1 := congrArg (fun y : SlitCylinderCut => (y.1 : ℝ)) h
      norm_num at h'
    · apply Prod.ext
      · have : AddCircle.ofUnitInterval (1 : ℝ) (0 : I) = 0 := AddCircle.ofUnitInterval_zero
        rw [show cylinderQ (0, x.2) = ((AddCircle.ofUnitInterval (1 : ℝ) (0 : I)), x.2) from rfl]
        rw [this, hx1]
      · rfl
    · apply Prod.ext
      · have : AddCircle.ofUnitInterval (1 : ℝ) (1 : I) = 0 := AddCircle.ofUnitInterval_one
        rw [show cylinderQ (1, x.2) = ((AddCircle.ofUnitInterval (1 : ℝ) (1 : I)), x.2) from rfl]
        rw [this, hx1]
      · rfl

private theorem cylinder_ray_mem_boundary_iff (t : I) (x : SlitCylinder)
    (h : (cylinderRay t : OnePoint SlitCylinder) = (↑x : OnePoint SlitCylinder)) :
    (x ∈ cylinderBoundary ↔ t = 0) := by
  change cylinderRayFun t = (↑x : OnePoint SlitCylinder) at h
  have ht1 : t ≠ 1 := by
    intro ht
    rw [ht, cylinderRayFun_one] at h
    exact OnePoint.coe_ne_infty x h.symm
  have hlt : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.property.2 (by intro h'; exact ht1 (Subtype.ext h'))
  rw [cylinderRayFun_of_lt hlt, OnePoint.coe_injective.eq_iff] at h
  have hx : x = (0, cylinderRadius t) := h.symm
  rw [hx]
  simp only [cylinderBoundary, Set.mem_ofPred_eq]
  constructor
  · intro hb
    rw [cylinderRadius_of_lt hlt] at hb
    have h1 : 1 - (t : ℝ) = 1 := by
      field_simp at hb
      linarith
    apply Subtype.ext
    change (t : ℝ) = 0
    linarith
  · rintro rfl
    rw [cylinderRadius_of_lt (by norm_num : ((0 : I) : ℝ) < 1)]
    norm_num

private theorem cylinderGamma_zero :
    ((cylinderGamma 0 : cylinderBoundary) : SlitCylinder) = cylinderBase := by
  apply Prod.ext
  · change AddCircle.ofUnitInterval (1 : ℝ) (0 : I) = (0 : UnitAddCircle)
    exact AddCircle.ofUnitInterval_zero
  · apply Subtype.ext
    rfl

private theorem cylinderGamma_one :
    ((cylinderGamma 1 : cylinderBoundary) : SlitCylinder) = cylinderBase := by
  apply Prod.ext
  · change AddCircle.ofUnitInterval (1 : ℝ) (1 : I) = (0 : UnitAddCircle)
    exact AddCircle.ofUnitInterval_one
  · apply Subtype.ext
    rfl

private theorem cylinderBase_mem_boundary : cylinderBase ∈ cylinderBoundary := by
  change (cylinderBase.2 : ℝ) = 1
  rfl

private theorem cylinder_theta_bank_iff (b : cylinderB) :
    (cylinderTheta b = 0 ∨ cylinderTheta b = 1) ↔
      cylinderQ (b : SlitCylinderCut) ∈ cylinderRay.finiteRay := by
  rw [cylinder_finiteRay]
  change (b.val.1 = 0 ∨ b.val.1 = 1) ↔ (cylinderQ (b : SlitCylinderCut)).1 = 0
  rw [show (cylinderQ (b : SlitCylinderCut)).1 =
      AddCircle.ofUnitInterval (1 : ℝ) b.val.1 from rfl, cylinder_ofUnitInterval_eq_zero_iff]

private theorem cylinder_exists_theta_eq_of_mem_finiteRay (x : SlitCylinder)
    (hx : x ∈ cylinderRay.finiteRay) (w : I) (hw : w ∈ ({0, 1} : Set I)) :
    ∃ b : cylinderB, cylinderQ (b : SlitCylinderCut) = x ∧ cylinderTheta b = w := by
  rw [cylinder_finiteRay] at hx
  have hx1 : x.1 = 0 := hx
  have hw' : w = 0 ∨ w = 1 := by simpa using hw
  rcases hw' with rfl | rfl
  · refine ⟨⟨(0, x.2), by simp [cylinderB]⟩, ?_, ?_⟩
    · apply Prod.ext
      · change AddCircle.ofUnitInterval (1 : ℝ) (0 : I) = x.1
        rw [hx1]
        exact AddCircle.ofUnitInterval_zero
      · rfl
    · rfl
  · refine ⟨⟨(1, x.2), by simp [cylinderB]⟩, ?_, ?_⟩
    · apply Prod.ext
      · change AddCircle.ofUnitInterval (1 : ℝ) (1 : I) = x.1
        rw [hx1]
        exact AddCircle.ofUnitInterval_one
      · rfl
    · rfl

/-- The slit topology of the closed cylinder cut along `{0} × [1, ∞)`. -/
private noncomputable def cylinderCutGluing : CutGluing SlitCylinder SlitCylinderCut where
  q := cylinderQ
  isQuotientMap_q := cylinderQ_isQuotientMap
  B := cylinderB
  isClosed_B := cylinderB_isClosed
  preimage_image_B_subset := cylinderQ_preimage_image_B_subset
  injOn_compl_B := cylinderQ_injOn_compl_B

/-- The cut-open presentation of the closed cylinder cut along `{0} × [1, ∞)`, with boundary
coordinate the unit-interval coordinate. -/
private noncomputable def cylinderCutOpenData : CutOpenData SlitCylinder SlitCylinderCut I where
  toCutGluing := cylinderCutGluing
  boundary := cylinderBoundary
  gamma := cylinderGamma
  theta := cylinderTheta
  image_boundary := cylinderQ_image_boundary
  compatible_boundary := cylinderQ_compatible_boundary
  factorsThrough_q := cylinderQ_factorsThrough

/-- The ray-slit presentation of the closed cylinder cut along `{0} × [1, ∞)`. -/
private noncomputable def cylinderRaySlitCore : RaySlitCore SlitCylinder SlitCylinderCut I where
  cut := cylinderCutOpenData
  p := cylinderBase
  p_mem_boundary := cylinderBase_mem_boundary
  ray := cylinderRay
  ray_injective := cylinderRay_injective
  cut_doubled_iff := cylinder_doubled_iff
  ray_mem_boundary_iff := cylinder_ray_mem_boundary_iff

/-- **An explicit interval ray-slit model.** The closed cylinder `S¹ × [1, ∞)` cut along the proper
ray `{0} × [1, ∞)` from the boundary circle `S¹ × {1}` to infinity, with the unit-interval
coordinate wrapping once around the circle. -/
noncomputable def cylinderSlitModel : IntervalRaySlitModel SlitCylinder SlitCylinderCut where
  toRaySlitCore := cylinderRaySlitCore
  gamma_zero := cylinderGamma_zero
  gamma_zero_eq_one := cylinderGamma_zero.trans cylinderGamma_one.symm
  theta_bank_iff := cylinder_theta_bank_iff
  exists_theta_eq_of_mem_finiteRay := cylinder_exists_theta_eq_of_mem_finiteRay

end TauCeti
