/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.BoxCoordinates
public import TauCeti.Analysis.SpecialFunctions.Ramp
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Radial functions on a local box

A clipped radial function is one near the center of the box and zero outside
the box. A sufficiently small radius keeps nearby translates inside the box.
-/

public section

open TauCeti MeasureTheory Set Filter MulAction
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι X : Type*} [Group G] [TopologicalSpace G]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] [MulAction G X]
  {D : G ≃ₜ* G} (C : SplitCoordinates D E ι) (L : LocalBox G X) {r : ℝ}

/-- For `r > 0`, this function is one inside the box where the coordinate norm
of the lift is at most `r`. It decreases linearly to zero at norm `2 * r` and
vanishes beyond that radius and outside the box. -/
noncomputable def bump (r : ℝ) : X → ℝ :=
  L.domain.indicator fun x ↦ 1 - ramp r r ‖C.coord (L.lift x)‖

theorem bump_def (r : ℝ) : C.bump L r =
    L.domain.indicator fun x ↦ 1 - ramp r r ‖C.coord (L.lift x)‖ := (rfl)

theorem bump_mem_Icc (r : ℝ) (x : X) : C.bump L r x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ L.domain
  · rw [bump, indicator_of_mem hx]
    exact ⟨sub_nonneg.mpr (ramp_le_one ..), sub_le_self _ (ramp_nonneg ..)⟩
  · simp [bump, hx]

theorem bump_pos_subset (r : ℝ) : {x | 0 < C.bump L r x} ⊆ L.domain := by
  intro x hx
  by_contra hn
  -- Expand the defining inequality for the support of the bump.
  rw [Set.mem_ofPred_eq] at hx
  simp [bump, hn] at hx

theorem measurable_bump [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] (r : ℝ) : Measurable (C.bump L r) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  have h := (C.continuous_coord.measurable.comp L.measurable_lift).norm
  exact (measurable_const.sub ((continuous_ramp r r).measurable.comp h)).indicator
    L.isCompact_domain.isClosed.measurableSet

/-- A translation of the center with coordinate norm below `r` lies on the plateau. -/
theorem bump_smul_center_eq_one {g : G} (hg : g ∈ L.K) (hr : 0 < r)
    (h : ‖C.coord g‖ < r) : C.bump L r (g • L.center) = 1 := by
  have hmem : g • L.center ∈ L.domain := L.mem_domain.mpr ⟨g, hg, rfl⟩
  rw [bump, indicator_of_mem hmem, L.lift_smul hg, ramp_eq_zero hr.le h.le, sub_zero]

/-- On the box the function is Lipschitz in the coordinates with constant `1 / r`. -/
theorem bump_sub_le (hr : 0 < r) {x y : X} (hx : x ∈ L.domain) (hy : y ∈ L.domain) :
    |C.bump L r y - C.bump L r x| ≤
      ‖C.coord (L.lift y) - C.coord (L.lift x)‖ / r := by
  rw [bump, indicator_of_mem hy, indicator_of_mem hx]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  have h := (lipschitzWith_ramp r r).dist_le_mul ‖C.coord (L.lift y)‖ ‖C.coord (L.lift x)‖
  rw [Real.dist_eq, Real.dist_eq] at h
  refine h.trans ?_
  rw [NNReal.coe_inv, coe_nnNorm, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

/-- If the center belongs to the support and the orbit map is open, the plateau
has positive measure for a box that contains a neighborhood of the identity. -/
theorem measure_bump_one_ne_zero [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hz : L.center ∈ μ.support) (hk : L.K ∈ 𝓝 1)
    (ho : IsOpenMap (fun g : G ↦ g • L.center)) (hr : 0 < r) :
    μ {x | C.bump L r x = 1} ≠ 0 := by
  apply ((Measure.mem_support_iff_forall _).mp hz _ _).ne'
  have h : {g | ‖C.coord g‖ < r} ∈ 𝓝 (1 : G) :=
    (C.continuous_coord.norm.tendsto 1).eventually_lt_const (by simpa)
  have hm := ho.image_mem_nhds (inter_mem hk h)
  rw [one_smul] at hm
  apply Filter.mem_of_superset hm
  rintro _ ⟨g, ⟨hg, hgr⟩, rfl⟩
  exact C.bump_smul_center_eq_one L hg hr hgr

variable [IsTopologicalGroup G]

/-- A sufficiently small bump admits translations in both directions inside the box. -/
theorem exists_bump_radius (hk : L.K ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ U ∈ 𝓝 (1 : G), ∀ w ∈ U, ∀ x : X,
      0 < C.bump L r x → w • x ∈ L.domain ∧ w⁻¹ • x ∈ L.domain := by
  have h : {p : G × G | p.1 * p.2 ∈ L.K} ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨U, hu, W, hw, hmul⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨δ, hδ, hball⟩ := C.exists_coord_ball hw
  have hi : {w : G | w⁻¹ ∈ U} ∈ 𝓝 1 :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa)
  refine ⟨δ / 2, by positivity, U ∩ {w | w⁻¹ ∈ U}, inter_mem hu hi, ?_⟩
  intro w hwu x hx
  have hdom := C.bump_pos_subset L (δ / 2) hx
  rw [bump, indicator_of_mem hdom, sub_pos] at hx
  have hlt := lt_of_not_ge (mt (ramp_eq_one_iff (half_pos hδ)).mpr hx.ne)
  have hwx : L.lift x ∈ W := hball _ (by rwa [add_halves] at hlt)
  have hmem (g : G) (hg : g ∈ U) : g • x ∈ L.domain :=
    L.mem_domain.mpr ⟨g * L.lift x, hmul (a := (g, L.lift x)) ⟨hg, hwx⟩,
      by simp only [mul_smul, (L.lift_spec hdom).2]⟩
  exact ⟨hmem w hwu.1, hmem w⁻¹ hwu.2⟩

end TauCeti.SplitCoordinates
