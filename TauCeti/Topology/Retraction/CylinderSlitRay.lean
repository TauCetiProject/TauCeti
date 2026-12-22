/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CylinderSlit

/-!
# The simple proper ray of the cylinder slit model

The infinite cylinder `SlitCylinder = S¹ × [0, ∞)` is cut along the proper ray
`ray t = (0, t / (1 - t))` for `t < 1`, with `ray 1 = ∞` in the one-point compactification. This
file constructs that injective path `Path (basePoint : OnePoint SlitCylinder) ∞` and assembles
the complete global `IntervalRaySlitModel SlitCylinder SlitStrip` for the cylinder.

## Main results

* `TauCeti.slitRayPath`: the simple proper ray `Path (basePoint : OnePoint SlitCylinder) ∞`.
* `TauCeti.cylinderIntervalRaySlitModel`: the complete global interval ray-slit model of the
  infinite cylinder cut along that ray.
-/

public section

noncomputable section

open Filter Set Topology
open scoped OnePoint unitInterval

namespace TauCeti

/-- The base point `(0, 0)` of the proper ray on the boundary circle of the cylinder. -/
@[expose]
def slitCylinderBasePoint : SlitCylinder := ((0 : AddCircle (2 * Real.pi)), ⟨0, le_rfl⟩)

@[simp]
lemma slitCylinderBasePoint_eq :
    slitCylinderBasePoint = ((0 : AddCircle (2 * Real.pi)), ⟨0, le_rfl⟩) := rfl

/-- The radial coordinate `t / (1 - t)` along the ray, with value `0` at `t = 1`. -/
private def slitRayHeight (t : I) : ℝ := (t : ℝ) / (1 - (t : ℝ))

private lemma slitRayHeight_nonneg (t : I) : 0 ≤ slitRayHeight t := by
  by_cases ht : (t : ℝ) = 1
  · simp [slitRayHeight, ht]
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
    exact div_nonneg t.property.1 (sub_pos.mpr hlt).le

private lemma I_eq_one_of_val_eq_one {u : I} (hu : (u : ℝ) = 1) : u = 1 := by
  apply Subtype.ext
  simpa using hu

/-- The finite part of the ray in the cylinder: angle `0` and height `t / (1 - t)`. -/
private def slitRayRadial (t : I) : SlitCylinder :=
  ((0 : AddCircle (2 * Real.pi)), ⟨slitRayHeight t, slitRayHeight_nonneg t⟩)

/-- The ray `t ↦ (0, t / (1 - t))` for `t < 1`, extended by `∞` at `t = 1`. -/
private def slitRayPoint (t : I) : OnePoint SlitCylinder :=
  if _ : (t : ℝ) = 1 then ∞ else ↑(slitRayRadial t)

private lemma slitRayPoint_one : slitRayPoint 1 = ∞ := by
  rw [slitRayPoint, dite_eq_left (by norm_num : ((1 : I) : ℝ) = 1)]

private lemma continuousAt_slitRayPoint_of_lt {t : I} (ht : (t : ℝ) < 1) :
    ContinuousAt slitRayPoint t := by
  have hden : (1 : ℝ) - (t : ℝ) ≠ 0 := by linarith
  have hrat : ContinuousAt (fun u : I => (u : ℝ) / (1 - (u : ℝ))) t :=
    (continuous_subtypeVal.continuousAt).div
      ((continuous_const.sub continuous_subtypeVal).continuousAt) hden
  have hsecond : ContinuousAt (fun u : I =>
      (⟨slitRayHeight u, slitRayHeight_nonneg u⟩ : SlitHalfLine)) t := by
    have hind : IsInducing ((↑) : SlitHalfLine → ℝ) :=
      IsInducing.subtypeVal (t := {s : ℝ | 0 ≤ s})
    refine (hind.continuousAt_iff (f := fun u : I =>
      (⟨slitRayHeight u, slitRayHeight_nonneg u⟩ : SlitHalfLine))).mpr ?_
    simpa [slitRayHeight, Function.comp_def] using hrat
  have hrad : ContinuousAt slitRayRadial t :=
    ContinuousAt.prodMk continuousAt_const hsecond
  have hcont : ContinuousAt (fun u : I => (↑(slitRayRadial u) : OnePoint SlitCylinder)) t :=
    OnePoint.continuous_coe.continuousAt.comp hrad
  have hevent : slitRayPoint =ᶠ[𝓝 t] fun u : I => (↑(slitRayRadial u) : OnePoint SlitCylinder) := by
    have hU : {u : I | (u : ℝ) < 1} ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds ht
    filter_upwards [hU] with u hu
    rw [slitRayPoint, dite_eq_right (ne_of_lt hu)]
  exact hcont.congr hevent.symm

private lemma continuousAt_slitRayPoint_one : ContinuousAt slitRayPoint (1 : I) := by
  have hval : slitRayPoint 1 = ∞ := slitRayPoint_one
  rw [ContinuousAt, hval]
  change map slitRayPoint (𝓝 (1 : I)) ≤ 𝓝 (∞ : OnePoint SlitCylinder)
  rw [OnePoint.le_nhds_infty]
  intro K _hKclosed hKcompact
  rw [Filter.mem_map]
  obtain ⟨M, hM⟩ := hKcompact.bddAbove_image
    (f := fun z : SlitCylinder => (z.2 : ℝ))
    (continuous_subtypeVal.comp continuous_snd).continuousOn
  let B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  let t0 : I := ⟨(B + 1) / (B + 2), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith⟩
  have ht0 : (t0 : ℝ) < 1 := by
    change (B + 1) / (B + 2) < 1
    rw [div_lt_one (by positivity)]
    linarith
  let U0 : Set I := {t : I | (t0 : ℝ) < (t : ℝ)}
  have hU0open : IsOpen U0 := isOpen_Ioi.preimage continuous_subtypeVal
  have h1mem : (1 : I) ∈ U0 := ht0
  have hsub : U0 ⊆ slitRayPoint ⁻¹' ((↑) '' Kᶜ ∪ {∞}) := by
    intro t ht
    change slitRayPoint t ∈ (↑) '' Kᶜ ∪ {∞}
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    by_cases hteq : (t : ℝ) = 1
    · have htI : t = 1 := I_eq_one_of_val_eq_one hteq
      rw [htI, slitRayPoint_one]
      exact Or.inr rfl
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 hteq
      have hs_gt : B < slitRayHeight t := by
        have hden : 0 < 1 - (t : ℝ) := sub_pos.mpr htlt
        rw [slitRayHeight, lt_div_iff₀ hden]
        have hstep : (B + 1) / (B + 2) < (t : ℝ) := ht
        have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < B + 2)).mp hstep
        linarith [hB, htlt, hmul]
      rw [slitRayPoint, dite_eq_right hteq]
      refine Or.inl ⟨slitRayRadial t, ?_, rfl⟩
      intro hmemK
      have hle : (slitRayRadial t).2.val ≤ M := hM ⟨slitRayRadial t, hmemK, rfl⟩
      have hgt : B < (slitRayRadial t).2.val := hs_gt
      linarith [le_max_left M 0]
  exact Filter.mem_of_superset (hU0open.mem_nhds h1mem) hsub

private lemma continuous_slitRayPoint : Continuous slitRayPoint := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) < 1
  · exact continuousAt_slitRayPoint_of_lt ht
  · have ht_eq : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    rw [ht_eq]
    exact continuousAt_slitRayPoint_one

/-- The simple proper ray `t ↦ (0, t / (1 - t))` of the infinite cylinder, with `ray 1 = ∞` in
the one-point compactification. -/
def slitRayPath : Path (slitCylinderBasePoint : OnePoint SlitCylinder) ∞ where
  toFun := slitRayPoint
  continuous_toFun := continuous_slitRayPoint
  source' := by
    rw [slitRayPoint, dite_eq_right (by norm_num : ((0 : I) : ℝ) ≠ 1)]
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [slitRayRadial, slitRayHeight, slitCylinderBasePoint]
  target' := slitRayPoint_one

private lemma slitRayPath_eq_infty_iff (u : I) : slitRayPath u = ∞ ↔ (u : ℝ) = 1 := by
  constructor
  · intro h
    by_contra hu
    change slitRayPoint u = ∞ at h
    rw [slitRayPoint, dite_eq_right hu] at h
    exact OnePoint.coe_ne_infty (slitRayRadial u) h
  · intro hu
    have huI : u = 1 := I_eq_one_of_val_eq_one hu
    rw [huI]
    change slitRayPoint 1 = ∞
    exact slitRayPoint_one

/-- The cylinder ray is injective. -/
theorem slitRayPath_injective : Function.Injective slitRayPath := by
  intro s t hst
  by_cases hs : (s : ℝ) = 1
  · have h1 : slitRayPath s = ∞ := (slitRayPath_eq_infty_iff s).mpr hs
    have ht : (t : ℝ) = 1 := (slitRayPath_eq_infty_iff t).mp (hst ▸ h1)
    exact (I_eq_one_of_val_eq_one hs).trans (I_eq_one_of_val_eq_one ht).symm
  · have h2 : slitRayPath s ≠ ∞ := fun h => hs ((slitRayPath_eq_infty_iff s).mp h)
    have ht : (t : ℝ) ≠ 1 := fun h => h2 (hst.symm ▸ (slitRayPath_eq_infty_iff t).mpr h)
    have hst' : (slitRayRadial s : OnePoint SlitCylinder) =
        (slitRayRadial t : OnePoint SlitCylinder) := by
      have h := hst
      change slitRayPoint s = slitRayPoint t at h
      rw [slitRayPoint, slitRayPoint, dite_eq_right hs, dite_eq_right ht] at h
      exact h
    have hrad : slitRayRadial s = slitRayRadial t := OnePoint.coe_injective hst'
    have hheight : slitRayHeight s = slitRayHeight t := by
      have h := congrArg (fun z : SlitCylinder => (z.2 : ℝ)) hrad
      simpa [slitRayRadial] using h
    have hlt_s : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs
    have hlt_t : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
    have hqs : (1 : ℝ) - (s : ℝ) ≠ 0 := by linarith
    have hqt : (1 : ℝ) - (t : ℝ) ≠ 0 := by linarith
    have hcross : (s : ℝ) * (1 - (t : ℝ)) = (t : ℝ) * (1 - (s : ℝ)) := by
      simp only [slitRayHeight] at hheight
      field_simp [hqs, hqt] at hheight
      ring_nf at hheight ⊢
      exact hheight
    have hstR : (s : ℝ) = (t : ℝ) := by
      have h := hcross
      ring_nf at h
      linarith [h]
    exact Subtype.ext hstR

/-- The boundary loop of the cylinder has equal endpoints: both are `(0, 0)`. -/
theorem cylinderSlitGamma_loop : (cylinderSlitGamma 0 : SlitCylinder) = cylinderSlitGamma 1 := by
  rw [cylinderSlitGamma_coe, cylinderSlitGamma_coe, slitCircleMap_zero, slitCircleMap_one]

/-- **Complete global interval ray-slit model of the infinite cylinder** cut along the proper ray
`t ↦ (0, t / (1 - t))`. -/
@[expose]
def cylinderIntervalRaySlitModel : IntervalRaySlitModel SlitCylinder SlitStrip :=
  cylinderSlitGluing.toIntervalRaySlitModel cylinderSlitBoundaryData slitCylinderBasePoint
    (by change slitCylinderBasePoint.2.val = 0; rfl)
    cylinderSlitGamma_loop slitRayPath slitRayPath_injective

end TauCeti
