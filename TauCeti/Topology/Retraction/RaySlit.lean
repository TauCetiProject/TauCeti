/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Path
public import TauCeti.Topology.Compactification.OnePoint.Nhds
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
public import TauCeti.Topology.Retraction.CutOpen

/-!
# Ray-slit presentations

This file records the ray-slit interface for cutting a space `X` along a simple proper ray
`ray : Path (p : OnePoint X) ∞`. It states the data a cut along a proper ray must carry and
realizes that data for one explicit model, the closed cylinder. The cut surface and its quotient
map are packaged by the existing `CutOpenData X Y Z` structure. For a real cut-open boundary
coordinate `Z = ℝ`, `TietzeExtension ℝ` applies directly (`cut.theta : C(B, ℝ)`); the
interval-coordinate presentation `IntervalRaySlitModel` below uses `Z = I = [0, 1]`, the
coordinate space of the cut-open boundary coordinate `theta`. There `theta` takes a value in
`{0, 1}` exactly over the finite ray, with both values occurring over every point of it; `I` is a
Tietze extension space through Mathlib's `unitInterval.instTietzeExtension`
(`Mathlib.Analysis.Complex.Tietze`).

The cut is tied to the ray: the fibres of the gluing map `cut.q` with at least two points are
exactly the points of the finite ray, the cut boundary is exactly the preimage of the original
boundary together with the finite ray, and the ray meets the original boundary only at its base
point `p`. A real-coordinate ray-slit presentation is `RaySlitCore X Y ℝ`;
`IntervalRaySlitModel` specializes the coordinate space to `I` and adds the bank conditions for
`theta`. The base point `p` lies on the original boundary, and the boundary loop `gamma` starts
and ends at `p`; both are derived from the ray fields rather than assumed.

The boundary parametrization `gamma` of any cut-open presentation is automatically surjective
(`TauCeti.CutOpenData.gamma_surjective`, in `TauCeti.Topology.Retraction.CutOpen`).

Given a ray-slit presentation `M`, `CutOpenData.exists_retraction` applied to `M.cut` yields a
retraction of `X` onto the original boundary, provided the cut space is normal and the coordinate
space `Z` is a Tietze extension space. The explicit model `cylinderSlitModel` below realizes the
interface: it cuts the closed cylinder `S¹ × [1, ∞)` along the ray `{0} × [1, ∞)` from its
boundary circle to infinity; its cut space `I × [1, ∞)` is normal, so the retraction theorem
applies to it.

Constructing a `RaySlitCore` from an arbitrary surface with boundary circle and a proper embedded
ray is a separate topological task and is not done here: this file states the interface that such
a construction must satisfy and that its consumer, the retraction step of the surface exhaustion
theorem, uses, and it checks the interface on the closed cylinder. The closed cylinder is the
simplest noncompact surface with compact boundary and a proper ray, so `cylinderSlitModel` is the
template for the local model of a ray neighbourhood in the general construction.

## Main results

* `Path.finiteRay`: the image in `X` of a proper ray, i.e. the points of `X` hit by the ray.
* `Path.mem_finiteRay`, `Path.mem_finiteRay_iff_exists_lt_one`: membership in the finite ray,
  and the characterization by a parameter `t < 1`.
* `TauCeti.RaySlitCore`: the data of a ray-slit presentation — a cut-open presentation `cut` of
  `X`, the base point `p` and the simple proper ray, with the conditions tying the cut to the ray.
  The lemmas `ray_eq_p_iff`, `p_mem_boundary`, `B_eq`, `image_B_eq` and
  `finiteRay_inter_boundary` are proved at this level.
* `TauCeti.IntervalRaySlitModel`: the unit-interval-coordinate presentation, with a boundary loop
  `gamma : C(I, boundary)` closed at the base point and a cut-open boundary coordinate `theta`
  that takes a value in `{0, 1}` exactly over the finite ray, with both values occurring over
  every point of it. The base point conditions `gamma_zero`, `gamma_one` and
  `gamma_zero_eq_gamma_one` are derived from the ray and bank fields.
* `TauCeti.ClosedCylinder`, `TauCeti.SlitCylinder`: the closed cylinder `S¹ × [1, ∞)` and its
  cut space `I × [1, ∞)` used by the explicit model.
* `TauCeti.cylinderSlitModel`: the closed cylinder `S¹ × [1, ∞)` cut along the proper ray
  `{0} × [1, ∞)` from the boundary circle `S¹ × {1}` to infinity, an explicit
  `IntervalRaySlitModel` realizing the interface. Its gluing map, boundary, cut boundary, base
  point, finite ray, coordinate `theta` and boundary loop `gamma` are characterized by public
  lemmas (`cylinderSlitModel_cut_q_apply`, `cylinderSlitModel_mem_boundary_iff`,
  `cylinderSlitModel_mem_B_iff`, `cylinderSlitModel_p`, `cylinderSlitModel_finiteRay`,
  `cylinderSlitModel_theta_apply`, `cylinderSlitModel_gamma_apply`).

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6, Theorem 12 (the surface exhaustion theorem). Their proof cuts a
  noncompact surface along a proper ray and applies Tietze extension on the cut-open surface to
  construct a retraction onto the compact core; the ray-slit interface stated here is the data
  such a cut should satisfy. Only the closed cylinder instance is realized in this file; the
  general cut-space construction from a surface and a proper ray is not part of it.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

/-- A unit-interval parameter different from `1` is below `1`. -/
private theorem coe_lt_one_of_ne_one {t : I} (h : t ≠ 1) : (t : ℝ) < 1 := by
  rw [unitInterval.coe_lt_one, unitInterval.lt_one_iff_ne_one]
  exact h

/-- A unit-interval parameter not below `1` equals `1`. -/
private theorem eq_one_of_not_coe_lt_one {t : I} (h : ¬ (t : ℝ) < 1) : t = 1 :=
  unitInterval.le_one'.antisymm (not_lt.mp (unitInterval.coe_lt_one.not.mp h))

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
    have ht1 : t = 1 := eq_one_of_not_coe_lt_one h
    rw [ht1] at ht
    exact OnePoint.coe_ne_infty x (ht.symm.trans ray.target')
  · rintro ⟨t, -, ht⟩
    exact ⟨t, ht⟩

end Path

namespace TauCeti

/-- Ray-slit data for coordinate space `Z`: a cut-open presentation `cut` of a space `X` along a
simple proper ray starting at a boundary point `p`, and the conditions tying the cut and the
boundary to the ray. The fibres of the gluing map with at least two points are exactly the points
of the finite ray, the cut boundary is exactly the preimage of the original boundary together with
the finite ray, and the ray meets the original boundary only at its base point. A real-coordinate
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

namespace RaySlitCore

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (M : RaySlitCore X Y Z)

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
  · obtain ⟨b, hbB, hqb⟩ := by
      rw [← M.cut.image_boundary] at hb
      exact hb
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
    exact ⟨(Path.mem_finiteRay (ray := M.ray)).mpr ⟨0, M.ray.source'⟩, M.p_mem_boundary⟩

end RaySlitCore

/-- A cut-open presentation of a space `X` along a simple proper ray starting at a boundary point
`p`, with cut space `Y`, cut-open boundary coordinate `theta : C(B, I)` valued in the unit interval
`I = [0, 1]`, and boundary parametrization `gamma : C(I, boundary)` by a loop.

The cut follows the ray: the fibres of the gluing map with at least two points are exactly the
points of the finite ray, the bank values `0` and `1` of `theta` occur exactly over the finite ray
and both occur over each of its points, and the ray meets the original boundary only at `p`.

This is the coordinate presentation for the cut-open retraction in the surface exhaustion theorem
(Anghel–Stan, Theorem 12): the boundary loop `gamma` starts and ends at the base point `p`
(`gamma_zero` and `gamma_one`, derived from the ray and bank fields), and `gamma` is automatically
surjective (`CutOpenData.gamma_surjective`). No consistent assignment of `0` and `1` to the two
banks is assumed, and a doubled fibre may have more than two points. -/
structure IntervalRaySlitModel (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    extends RaySlitCore X Y I where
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

/-- Every bank parameter is attained over the base point, so `gamma` takes the value `p` there. -/
private theorem gamma_eq_p_of_mem (w : I) (hw : w ∈ ({0, 1} : Set I)) :
    (M.cut.gamma w : X) = M.p := by
  obtain ⟨b, hbq, hbθ⟩ := M.exists_theta_eq_of_mem_finiteRay M.p
    ((Path.mem_finiteRay (ray := M.ray)).mpr ⟨0, M.ray.source'⟩) w hw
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

/-- The boundary parametrization is a loop at the base point: its endpoints agree. -/
theorem gamma_zero_eq_gamma_one : (M.cut.gamma 0 : X) = (M.cut.gamma 1 : X) :=
  M.gamma_zero.trans M.gamma_one.symm

end IntervalRaySlitModel

/-- The closed cylinder `S¹ × [1, ∞)`, with boundary circle `S¹ × {1}`. -/
abbrev ClosedCylinder := UnitAddCircle × Set.Ici (1 : ℝ)

/-- The cut space of the closed cylinder cut along the ray `{0} × [1, ∞)`: the unit interval times
the radial halfline. -/
abbrev SlitCylinder := I × Set.Ici (1 : ℝ)

/-- The base point of the cylinder ray on its boundary circle. -/
private def cylinderBase : ClosedCylinder := (0, ⟨1, by simp⟩)

/-- The radial coordinate `1 / (1 - t)` of the cylinder ray at parameter `t < 1`, with junk value
`1` at `t = 1`. -/
private noncomputable def cylinderRadius (t : I) : Set.Ici (1 : ℝ) :=
  if h : (t : ℝ) < 1 then
    ⟨1 / (1 - (t : ℝ)), by
      have ht : 0 < 1 - (t : ℝ) := sub_pos.mpr h
      have htle : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
      exact (one_le_div ht).mpr htle⟩
  else ⟨1, by simp⟩

/-- The ray `t ↦ (0, 1 / (1 - t))` in `S¹ × [1, ∞)`, compactified at `∞`. -/
private noncomputable def cylinderRayFun (t : I) : OnePoint ClosedCylinder :=
  if (t : ℝ) < 1 then ((0, cylinderRadius t) : ClosedCylinder) else ∞

private theorem cylinderRayFun_of_lt {t : I} (h : (t : ℝ) < 1) :
    cylinderRayFun t = ((0, cylinderRadius t) : ClosedCylinder) := by
  simp [cylinderRayFun, h]

private theorem cylinderRayFun_one : cylinderRayFun 1 = ∞ := by
  simp [cylinderRayFun]

private theorem cylinderRadius_of_lt {t : I} (h : (t : ℝ) < 1) :
    (cylinderRadius t : ℝ) = 1 / (1 - (t : ℝ)) := by
  simp [cylinderRadius, h]

private theorem cylinderRayFun_eq_infty_iff {t : I} : cylinderRayFun t = ∞ ↔ t = 1 := by
  constructor
  · intro h
    by_contra hne
    rw [cylinderRayFun_of_lt (coe_lt_one_of_ne_one hne)] at h
    exact OnePoint.coe_ne_infty _ h
  · rintro rfl
    exact cylinderRayFun_one

private theorem cylinderRay_point_coe (t : I) :
    cylinderRayFun t = ((0, cylinderRadius t) : ClosedCylinder) ∨ cylinderRayFun t = ∞ := by
  by_cases h : (t : ℝ) < 1
  · left; exact cylinderRayFun_of_lt h
  · right
    rw [eq_one_of_not_coe_lt_one h, cylinderRayFun_one]

/-- The radial coordinate of the cylinder ray exceeds `N` once `t > 1 - 1 / N`. -/
private theorem lt_cylinderRadius_of_one_sub_lt {t : I} {N : ℝ} (hN : 0 < N)
    (hlt : (t : ℝ) < 1) (ht : 1 - 1 / N < (t : ℝ)) : N < (cylinderRadius t : ℝ) := by
  rw [cylinderRadius_of_lt hlt]
  have hden : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt
  rw [lt_div_iff₀ hden]
  have h1 : 1 - (t : ℝ) < 1 / N := by linarith
  calc N * (1 - (t : ℝ)) < N * (1 / N) := mul_lt_mul_of_pos_left h1 hN
    _ = 1 := mul_one_div_cancel hN.ne'

/-- The compactified ray tends to infinity at parameter `1`. -/
private theorem cylinderRayFun_tendsto_infty :
    Tendsto cylinderRayFun (𝓝 (1 : I)) (𝓝 ∞) := by
  refine tendsto_nhds_infty_of_forall_eventually_lt_dist cylinderBase fun R => ?_
  let N : ℝ := max (R + 1) 1 + 1
  have hNpos : 0 < N := by
    have h1 : (1 : ℝ) ≤ max (R + 1) 1 := le_max_right _ _
    dsimp only [N]
    linarith
  have hRN : R + 1 < N := by
    dsimp only [N]
    exact lt_of_le_of_lt (le_max_left (R + 1) 1) (lt_add_one _)
  let U : Set I := {t | 1 - 1 / N < (t : ℝ)}
  have hUopen : IsOpen U := isOpen_Ioi.preimage continuous_subtypeVal
  have h1U : (1 : I) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Icc.coe_one]
    have : 0 < 1 / N := by positivity
    linarith
  refine Filter.Eventually.mono (hUopen.mem_nhds h1U) ?_
  intro t ht x hx
  have hlt : (t : ℝ) < 1 := by
    by_contra hnot
    have ht1 : t = 1 := eq_one_of_not_coe_lt_one hnot
    rw [ht1, cylinderRayFun_one] at hx
    exact OnePoint.coe_ne_infty x hx.symm
  rw [cylinderRayFun_of_lt hlt, OnePoint.coe_injective.eq_iff] at hx
  have hrad : N < (cylinderRadius t : ℝ) := lt_cylinderRadius_of_one_sub_lt hNpos hlt ht
  have hR : R < (cylinderRadius t : ℝ) - 1 := by linarith
  rw [← hx]
  simp only [cylinderBase, Prod.dist_eq]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.coe_mk]
  exact lt_of_lt_of_le hR (le_abs_self _)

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
    have hcont : ContinuousAt (fun t : I => ((0, cylinderRadius t) : ClosedCylinder)) t₀ :=
      ContinuousAt.prodMk (continuousAt_const (y := (0 : UnitAddCircle))) hrad
    have hcoe : ContinuousAt
        (fun t : I => (↑((0, cylinderRadius t) : ClosedCylinder) : OnePoint ClosedCylinder)) t₀ :=
      OnePoint.continuous_coe.continuousAt.comp hcont
    refine hcoe.congr ?_
    filter_upwards [hU] with t ht
    exact (cylinderRayFun_of_lt ht).symm
  · have ht1 : t₀ = 1 := eq_one_of_not_coe_lt_one h₀
    rw [ht1, ContinuousAt, cylinderRayFun_one]
    exact cylinderRayFun_tendsto_infty

/-- The compactified ray as a path from the base point to infinity. -/
private noncomputable def cylinderRay :
    Path ((↑cylinderBase : OnePoint ClosedCylinder)) (∞ : OnePoint ClosedCylinder) where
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

/-- The bundled ray evaluates to `cylinderRayFun`. -/
private theorem cylinderRay_apply (t : I) : cylinderRay t = cylinderRayFun t := rfl

/-- The finite part of the cylinder ray is the ray `{0} × [1, ∞)`. -/
private theorem cylinder_finiteRay :
    cylinderRay.finiteRay = {x : ClosedCylinder | x.1 = 0} := by
  ext x
  rw [Path.mem_finiteRay]
  constructor
  · rintro ⟨t, ht⟩
    rw [cylinderRay_apply] at ht
    rcases cylinderRay_point_coe t with h | h
    · rw [h, OnePoint.coe_injective.eq_iff] at ht
      rw [← ht]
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
    rw [cylinderRay_apply]
    have hlt : (t₀ : ℝ) < 1 := by
      have : 0 < 1 / (x.2 : ℝ) := by positivity
      dsimp only [t₀]
      linarith
    rw [cylinderRayFun_of_lt hlt, OnePoint.coe_injective.eq_iff]
    apply Prod.ext
    · exact hx.symm
    · apply Subtype.ext
      rw [cylinderRadius_of_lt hlt]
      dsimp only [t₀]
      field_simp
      ring

/-- The boundary circle `S¹ × {1}` of the cylinder. -/
private def cylinderBoundary : Set ClosedCylinder := {x | (x.2 : ℝ) = 1}

@[simp]
private theorem mem_cylinderBoundary (x : ClosedCylinder) :
    x ∈ cylinderBoundary ↔ (x.2 : ℝ) = 1 := Iff.rfl

/-- The cut boundary of the cylinder slit: the boundary circle together with the two banks of the
ray `{0} × [1, ∞)`. -/
private def cylinderB : Set SlitCylinder :=
  {b | (b.2 : ℝ) = 1} ∪ {b | b.1 = 0} ∪ {b | b.1 = 1}

@[simp]
private theorem mem_cylinderB (b : SlitCylinder) :
    b ∈ cylinderB ↔ (b.2 : ℝ) = 1 ∨ b.1 = 0 ∨ b.1 = 1 := by
  simp only [cylinderB, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- The gluing map of the cylinder slit: wrap the unit interval around the circle and keep the
radius. -/
private noncomputable def cylinderQ : C(SlitCylinder, ClosedCylinder) :=
  (AddCircle.ofUnitInterval (1 : ℝ)).prodMap (ContinuousMap.id (Set.Ici (1 : ℝ)))

@[simp]
private theorem cylinderQ_apply (b : SlitCylinder) :
    cylinderQ b = (AddCircle.ofUnitInterval (1 : ℝ) b.1, b.2) := rfl

private theorem cylinderQ_eq_iff (b : SlitCylinder) (x : ClosedCylinder) :
    cylinderQ b = x ↔ AddCircle.ofUnitInterval (1 : ℝ) b.1 = x.1 ∧ b.2 = x.2 := by
  rw [cylinderQ_apply]
  exact Prod.ext_iff

private theorem cylinderQ_eq_iff_apply (b₁ b₂ : SlitCylinder) :
    cylinderQ b₁ = cylinderQ b₂ ↔
      AddCircle.ofUnitInterval (1 : ℝ) b₁.1 = AddCircle.ofUnitInterval (1 : ℝ) b₂.1 ∧
        b₁.2 = b₂.2 := by
  rw [cylinderQ_eq_iff b₁ (cylinderQ b₂), cylinderQ_apply]

@[simp]
private theorem cylinderQ_zero (r : Set.Ici (1 : ℝ)) : cylinderQ (0, r) = (0, r) := by
  rw [cylinderQ_eq_iff]
  exact ⟨AddCircle.ofUnitInterval_zero, rfl⟩

@[simp]
private theorem cylinderQ_one (r : Set.Ici (1 : ℝ)) : cylinderQ (1, r) = (0, r) := by
  rw [cylinderQ_eq_iff]
  exact ⟨AddCircle.ofUnitInterval_one, rfl⟩

/-- The cut-open boundary coordinate of the cylinder slit: the unit-interval coordinate. -/
private noncomputable def cylinderTheta : C(cylinderB, I) :=
  ContinuousMap.fst.restrict cylinderB

@[simp]
private theorem cylinderTheta_apply (b : cylinderB) :
    cylinderTheta b = (b : SlitCylinder).1 := rfl

/-- The boundary parametrization of the cylinder slit: the boundary circle. -/
private noncomputable def cylinderGamma : C(I, cylinderBoundary) where
  toFun t := ⟨(AddCircle.ofUnitInterval (1 : ℝ) t, (⟨1, by simp⟩ : Set.Ici (1 : ℝ))),
    (mem_cylinderBoundary _).mpr rfl⟩
  continuous_toFun :=
    Continuous.subtype_mk (p := fun x : ClosedCylinder => x ∈ cylinderBoundary)
      (f := fun t : I => ((AddCircle.ofUnitInterval (1 : ℝ) t,
        (⟨1, by simp⟩ : Set.Ici (1 : ℝ)))))
      (Continuous.prodMk (AddCircle.ofUnitInterval (1 : ℝ)).continuous continuous_const)
      (fun _ => (mem_cylinderBoundary _).mpr rfl)

@[simp]
private theorem coe_cylinderGamma_apply (t : I) :
    ((cylinderGamma t : cylinderBoundary) : ClosedCylinder) =
      (AddCircle.ofUnitInterval (1 : ℝ) t, (⟨1, by simp⟩ : Set.Ici (1 : ℝ))) := rfl

private theorem cylinderB_isClosed : IsClosed cylinderB := by
  have h1 : IsClosed {b : SlitCylinder | (b.2 : ℝ) = 1} :=
    isClosed_eq (continuous_subtypeVal.comp continuous_snd) continuous_const
  have h2 : IsClosed {b : SlitCylinder | b.1 = 0} :=
    isClosed_eq continuous_fst continuous_const
  have h3 : IsClosed {b : SlitCylinder | b.1 = 1} :=
    isClosed_eq continuous_fst continuous_const
  exact (h1.union h2).union h3

private theorem cylinderB_subset :
    cylinderB ⊆ (cylinderQ : SlitCylinder → ClosedCylinder) ⁻¹'
      (cylinderBoundary ∪ cylinderRay.finiteRay) := by
  intro b hb
  rw [Set.mem_preimage, Set.mem_union]
  rw [mem_cylinderB] at hb
  rcases hb with hb1 | (hb0 | hb1')
  · left
    rw [mem_cylinderBoundary, cylinderQ_apply]
    exact hb1
  · right
    rw [cylinder_finiteRay, Set.mem_ofPred_eq, cylinderQ_apply, hb0,
      AddCircle.ofUnitInterval_zero]
  · right
    rw [cylinder_finiteRay, Set.mem_ofPred_eq, cylinderQ_apply, hb1',
      AddCircle.ofUnitInterval_one]

private theorem cylinderQ_isQuotientMap :
    IsQuotientMap (cylinderQ : SlitCylinder → ClosedCylinder) := by
  have hcont : Continuous (cylinderQ : SlitCylinder → ClosedCylinder) := cylinderQ.continuous
  have hclosed : IsClosedMap (cylinderQ : SlitCylinder → ClosedCylinder) :=
    ((AddCircle.ofUnitInterval (1 : ℝ)).continuous.isProperMap.prodMap
      isProperMap_id).isClosedMap
  have hsurj : Function.Surjective (cylinderQ : SlitCylinder → ClosedCylinder) :=
    (AddCircle.surjective_ofUnitInterval (p := 1)).prodMap Function.surjective_id
  exact hclosed.isQuotientMap hcont hsurj

private theorem cylinderQ_preimage_image_B_subset :
    (cylinderQ : SlitCylinder → ClosedCylinder) ⁻¹'
        ((cylinderQ : SlitCylinder → ClosedCylinder) '' cylinderB) ⊆ cylinderB := by
  intro y hy
  simp only [Set.mem_preimage, Set.mem_image] at hy
  obtain ⟨b, hb, hqb⟩ := hy
  obtain ⟨hf, hr⟩ := (cylinderQ_eq_iff_apply b y).mp hqb
  rw [mem_cylinderB] at hb ⊢
  rcases hb with hrb | (hb0 | hb1)
  · left
    have hrv : (b.2 : ℝ) = (y.2 : ℝ) :=
      congrArg (fun z : Set.Ici (1 : ℝ) => (z : ℝ)) hr
    rw [← hrv]
    exact hrb
  · right
    rcases (AddCircle.ofUnitInterval_eq_zero_iff (p := 1)).mp (by
        rw [← hf, hb0]
        exact AddCircle.ofUnitInterval_zero) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1
  · right
    rcases (AddCircle.ofUnitInterval_eq_zero_iff (p := 1)).mp (by
        rw [← hf, hb1]
        exact AddCircle.ofUnitInterval_one) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1

private theorem cylinderQ_injOn_compl_B :
    Set.InjOn (cylinderQ : SlitCylinder → ClosedCylinder) cylinderBᶜ := by
  intro y₁ hy₁ y₂ _ hq
  obtain ⟨hf, hr⟩ := (cylinderQ_eq_iff_apply y₁ y₂).mp hq
  have h₁0 : y₁.1 ≠ 0 := by
    intro h0
    apply hy₁
    rw [mem_cylinderB]
    exact Or.inr (Or.inl h0)
  have h₁1 : y₁.1 ≠ 1 := by
    intro h1
    apply hy₁
    rw [mem_cylinderB]
    exact Or.inr (Or.inr h1)
  rcases (AddCircle.ofUnitInterval_eq_ofUnitInterval_iff (p := 1)).mp hf with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Prod.ext h hr
  · exact absurd h h₁0
  · exact absurd h h₁1

private theorem cylinderQ_image_boundary :
    (cylinderQ : SlitCylinder → ClosedCylinder) ''
        (cylinderB ∩ (cylinderQ : SlitCylinder → ClosedCylinder) ⁻¹' cylinderBoundary) =
      cylinderBoundary := by
  ext x
  constructor
  · rintro ⟨b, ⟨_, hbnd⟩, rfl⟩
    exact hbnd
  · intro hx
    rw [mem_cylinderBoundary] at hx
    obtain ⟨t, ht⟩ := AddCircle.surjective_ofUnitInterval (p := 1) x.1
    refine ⟨(t, x.2), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_cylinderB]
      exact Or.inl hx
    · rw [Set.mem_preimage, mem_cylinderBoundary, cylinderQ_apply]
      exact hx
    · rw [cylinderQ_eq_iff]
      exact ⟨ht, rfl⟩

private theorem cylinderQ_compatible_boundary :
    ∀ (b : cylinderB), cylinderQ (b : SlitCylinder) ∈ cylinderBoundary →
      (↑(cylinderGamma (cylinderTheta b)) : ClosedCylinder) = cylinderQ b := by
  intro b hb
  apply Prod.ext
  · rw [coe_cylinderGamma_apply, cylinderTheta_apply, cylinderQ_apply]
  · apply Subtype.ext
    have hb' : ((b : SlitCylinder).2 : ℝ) = 1 := by
      simpa [mem_cylinderBoundary, cylinderQ_apply] using hb
    rw [coe_cylinderGamma_apply, cylinderQ_apply]
    exact hb'.symm

private theorem cylinderQ_factorsThrough :
    Function.FactorsThrough (fun b : cylinderB => cylinderGamma (cylinderTheta b))
      (fun b : cylinderB => cylinderQ b) := by
  intro b₁ b₂ hq
  apply Subtype.ext
  apply Prod.ext
  · rw [coe_cylinderGamma_apply, coe_cylinderGamma_apply, cylinderTheta_apply,
      cylinderTheta_apply]
    exact ((cylinderQ_eq_iff_apply (b₁ : SlitCylinder) (b₂ : SlitCylinder)).mp hq).1
  · rw [coe_cylinderGamma_apply, coe_cylinderGamma_apply]

/-- The ray of the cylinder slit is injective. -/
private theorem cylinderRay_injective : Function.Injective cylinderRayFun := by
  intro t₁ t₂ h
  by_cases h₁ : t₁ = 1
  · have h₂ : t₂ = 1 := cylinderRayFun_eq_infty_iff.mp (by
      rw [h₁, cylinderRayFun_one] at h
      exact h.symm)
    exact h₁.trans h₂.symm
  · by_cases h₂ : t₂ = 1
    · have h₁' : t₁ = 1 := cylinderRayFun_eq_infty_iff.mp (by
        rw [h₂, cylinderRayFun_one] at h
        exact h)
      exact absurd h₁' h₁
    · have ht₁ : (t₁ : ℝ) < 1 := coe_lt_one_of_ne_one h₁
      have ht₂ : (t₂ : ℝ) < 1 := coe_lt_one_of_ne_one h₂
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

private theorem cylinder_doubled_iff (x : ClosedCylinder) :
    (∃ y₁ y₂ : SlitCylinder, y₁ ≠ y₂ ∧ cylinderQ y₁ = x ∧ cylinderQ y₂ = x) ↔
      x ∈ cylinderRay.finiteRay := by
  rw [cylinder_finiteRay, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y₁, y₂, hne, hq1, hq2⟩
    by_contra hx
    obtain ⟨hq1', hr1⟩ := (cylinderQ_eq_iff y₁ x).mp hq1
    obtain ⟨hq2', hr2⟩ := (cylinderQ_eq_iff y₂ x).mp hq2
    have hf : AddCircle.ofUnitInterval (1 : ℝ) y₁.1 =
        AddCircle.ofUnitInterval (1 : ℝ) y₂.1 := hq1'.trans hq2'.symm
    rcases (AddCircle.ofUnitInterval_eq_ofUnitInterval_iff (p := 1)).mp hf with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hne (Prod.ext h (hr1.trans hr2.symm))
    · apply hx
      rw [← hq1', h]
      exact AddCircle.ofUnitInterval_zero
    · apply hx
      rw [← hq1', h]
      exact AddCircle.ofUnitInterval_one
  · intro hx
    have hxpair : x = (0, x.2) := Prod.ext hx rfl
    rw [hxpair]
    refine ⟨(0, x.2), (1, x.2), ?_, ?_, ?_⟩
    · intro h
      have h' : ((0 : I) : ℝ) = ((1 : I) : ℝ) :=
        congrArg (fun y : SlitCylinder => (y.1 : ℝ)) h
      norm_num at h'
    · exact cylinderQ_zero x.2
    · exact cylinderQ_one x.2

private theorem cylinder_ray_mem_boundary_iff (t : I) (x : ClosedCylinder)
    (h : (cylinderRay t : OnePoint ClosedCylinder) = (↑x : OnePoint ClosedCylinder)) :
    (x ∈ cylinderBoundary ↔ t = 0) := by
  rw [cylinderRay_apply] at h
  have ht1 : t ≠ 1 := by
    intro ht
    rw [ht, cylinderRayFun_one] at h
    exact OnePoint.coe_ne_infty x h.symm
  have hlt : (t : ℝ) < 1 := coe_lt_one_of_ne_one ht1
  rw [cylinderRayFun_of_lt hlt, OnePoint.coe_injective.eq_iff] at h
  have hx : x = (0, cylinderRadius t) := h.symm
  rw [hx, mem_cylinderBoundary, cylinderRadius_of_lt hlt]
  constructor
  · intro hb
    have h1 : 1 - (t : ℝ) = 1 := by
      field_simp at hb
      linarith
    apply Subtype.ext
    rw [Icc.coe_zero]
    linarith
  · rintro rfl
    rw [Icc.coe_zero]
    norm_num

private theorem cylinder_theta_bank_iff (b : cylinderB) :
    (cylinderTheta b = 0 ∨ cylinderTheta b = 1) ↔
      cylinderQ (b : SlitCylinder) ∈ cylinderRay.finiteRay := by
  rw [cylinder_finiteRay, Set.mem_ofPred_eq]
  simp only [cylinderTheta_apply, cylinderQ_apply, AddCircle.ofUnitInterval_eq_zero_iff]

private theorem cylinder_exists_theta_eq_of_mem_finiteRay (x : ClosedCylinder)
    (hx : x ∈ cylinderRay.finiteRay) (w : I) (hw : w ∈ ({0, 1} : Set I)) :
    ∃ b : cylinderB, cylinderQ (b : SlitCylinder) = x ∧ cylinderTheta b = w := by
  rw [cylinder_finiteRay, Set.mem_ofPred_eq] at hx
  have hxpair : x = (0, x.2) := Prod.ext hx rfl
  have hw' : w = 0 ∨ w = 1 := by simpa using hw
  rcases hw' with rfl | rfl
  · refine ⟨⟨(0, x.2), ?_⟩, ?_, ?_⟩
    · rw [mem_cylinderB]
      exact Or.inr (Or.inl rfl)
    · rw [hxpair]
      exact cylinderQ_zero x.2
    · rw [cylinderTheta_apply]
  · refine ⟨⟨(1, x.2), ?_⟩, ?_, ?_⟩
    · rw [mem_cylinderB]
      exact Or.inr (Or.inr rfl)
    · rw [hxpair]
      exact cylinderQ_one x.2
    · rw [cylinderTheta_apply]

/-- The slit topology of the closed cylinder cut along `{0} × [1, ∞)`. -/
private noncomputable def cylinderCutGluing :
    CutGluing ClosedCylinder SlitCylinder where
  q := cylinderQ
  isQuotientMap_q := cylinderQ_isQuotientMap
  B := cylinderB
  isClosed_B := cylinderB_isClosed
  preimage_image_B_subset := cylinderQ_preimage_image_B_subset
  injOn_compl_B := cylinderQ_injOn_compl_B

/-- The cut-open presentation of the closed cylinder cut along `{0} × [1, ∞)`, with boundary
coordinate the unit-interval coordinate. -/
private noncomputable def cylinderCutOpenData : CutOpenData ClosedCylinder SlitCylinder I where
  toCutGluing := cylinderCutGluing
  boundary := cylinderBoundary
  gamma := cylinderGamma
  theta := cylinderTheta
  image_boundary := cylinderQ_image_boundary
  compatible_boundary := cylinderQ_compatible_boundary
  factorsThrough_q := cylinderQ_factorsThrough

/-- The ray-slit presentation of the closed cylinder cut along `{0} × [1, ∞)`. -/
private noncomputable def cylinderRaySlitCore :
    RaySlitCore ClosedCylinder SlitCylinder I where
  cut := cylinderCutOpenData
  p := cylinderBase
  ray := cylinderRay
  ray_injective := cylinderRay_injective
  cut_doubled_iff := cylinder_doubled_iff
  ray_mem_boundary_iff := cylinder_ray_mem_boundary_iff
  B_subset := cylinderB_subset

/-- **An explicit interval ray-slit model.** The closed cylinder `S¹ × [1, ∞)` cut along the proper
ray `{0} × [1, ∞)` from the boundary circle `S¹ × {1}` to infinity, with the unit-interval
coordinate wrapping once around the circle. -/
noncomputable def cylinderSlitModel :
    IntervalRaySlitModel ClosedCylinder SlitCylinder where
  toRaySlitCore := cylinderRaySlitCore
  theta_bank_iff := cylinder_theta_bank_iff
  exists_theta_eq_of_mem_finiteRay := cylinder_exists_theta_eq_of_mem_finiteRay

/-- The gluing map of `cylinderSlitModel` wraps the interval coordinate around the circle and keeps
the radius. -/
@[simp]
theorem cylinderSlitModel_cut_q_apply (b : SlitCylinder) :
    (cylinderSlitModel.cut.q : SlitCylinder → ClosedCylinder) b =
      (AddCircle.ofUnitInterval (1 : ℝ) b.1, b.2) :=
  cylinderQ_apply b

/-- The boundary of `cylinderSlitModel` is the circle `S¹ × {1}`. -/
@[simp]
theorem cylinderSlitModel_mem_boundary_iff (x : ClosedCylinder) :
    x ∈ cylinderSlitModel.cut.boundary ↔ (x.2 : ℝ) = 1 :=
  mem_cylinderBoundary x

/-- The cut boundary of `cylinderSlitModel` consists of the boundary circle and the two banks of
the ray. -/
@[simp]
theorem cylinderSlitModel_mem_B_iff (b : SlitCylinder) :
    b ∈ cylinderSlitModel.cut.B ↔ (b.2 : ℝ) = 1 ∨ b.1 = 0 ∨ b.1 = 1 :=
  mem_cylinderB b

/-- The base point of `cylinderSlitModel` is `(0, 1)`. -/
private theorem cylinderSlitModel_p_eq :
    cylinderSlitModel.p = (0, ⟨1, by simp⟩) := rfl

@[simp]
theorem cylinderSlitModel_p : cylinderSlitModel.p = (0, ⟨1, by simp⟩) :=
  cylinderSlitModel_p_eq

/-- The finite part of the ray of `cylinderSlitModel` is `{0} × [1, ∞)`. -/
@[simp]
theorem cylinderSlitModel_finiteRay :
    cylinderSlitModel.ray.finiteRay = {x : ClosedCylinder | x.1 = 0} :=
  cylinder_finiteRay

/-- The cut-open boundary coordinate of `cylinderSlitModel` is the unit-interval coordinate. -/
@[simp]
theorem cylinderSlitModel_theta_apply (b : cylinderSlitModel.cut.B) :
    cylinderSlitModel.cut.theta b = ((b : SlitCylinder).1 : I) :=
  cylinderTheta_apply b

/-- The boundary loop of `cylinderSlitModel` is the boundary circle, with unit-interval
coordinate wrapped around it. -/
@[simp]
theorem cylinderSlitModel_gamma_apply (t : I) :
    ((cylinderSlitModel.cut.gamma t : cylinderSlitModel.cut.boundary) : ClosedCylinder) =
      (AddCircle.ofUnitInterval (1 : ℝ) t, (⟨1, by simp⟩ : Set.Ici (1 : ℝ))) :=
  coe_cylinderGamma_apply t

end TauCeti
