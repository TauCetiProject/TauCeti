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
the complete global `IntervalRaySlitData SlitCylinder SlitStrip` for the cylinder.

## Main results

* `TauCeti.slitRayPath`: the simple proper ray `Path (basePoint : OnePoint SlitCylinder) ∞`.
* `TauCeti.cylinderIntervalRaySlitModel`: the complete global interval ray-slit model of the
  infinite cylinder cut along that ray.
* `TauCeti.cylinderSlit_exists_retraction_via_intervalRaySlitData`: the cylinder retraction
  obtained by applying `CutOpenData.exists_retraction` to that model's cut-open presentation.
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
  have hevent : slitRayPoint =ᶠ[𝓝 t] fun u : I =>
      (↑(slitRayRadial u) : OnePoint SlitCylinder) := by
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
  rw [cylinderSlitGamma_coe, cylinderSlitGamma_coe, AddCircle.ofUnitInterval_zero,
    AddCircle.ofUnitInterval_one]

/-- The finite part of the cylinder ray is the ray `{0} × [0, ∞)`. -/
theorem finiteRay_slitRayPath : slitRayPath.finiteRay = {z : SlitCylinder | z.1 = 0} := by
  ext z
  rw [Path.mem_finiteRay_iff_exists_lt_one]
  constructor
  · rintro ⟨t, ht, htz⟩
    have hne : (t : ℝ) ≠ 1 := ne_of_lt ht
    change slitRayPoint t = (↑z : OnePoint SlitCylinder) at htz
    rw [slitRayPoint, dite_eq_right hne] at htz
    have hz : slitRayRadial t = z := OnePoint.coe_injective htz
    rw [← hz]
    rfl
  · intro hz0
    have hz0' : z.1 = 0 := hz0
    let s : ℝ := (z.2 : ℝ)
    have hs0 : 0 ≤ s := z.2.property
    have hden : 0 < 1 + s := by linarith
    let t : I := ⟨s / (1 + s), by
      constructor
      · exact div_nonneg hs0 hden.le
      · rw [div_le_one hden]
        linarith⟩
    have ht1 : (t : ℝ) < 1 := by
      change s / (1 + s) < 1
      rw [div_lt_one hden]
      linarith
    refine ⟨t, ht1, ?_⟩
    have hne : (t : ℝ) ≠ 1 := ne_of_lt ht1
    change slitRayPoint t = (↑z : OnePoint SlitCylinder)
    rw [slitRayPoint, dite_eq_right hne]
    congr 1
    apply Prod.ext
    · exact hz0'.symm
    · apply Subtype.ext
      have hmain : (s / (1 + s)) / (1 - s / (1 + s)) = s := by
        have hden2 : (1 : ℝ) - s / (1 + s) ≠ 0 := by
          have h' : (1 : ℝ) - s / (1 + s) = 1 / (1 + s) := by
            field_simp [hden.ne']
            ring
          rw [h']
          positivity
        field_simp [hden2, hden.ne']
        ring
      change slitRayHeight t = s
      simpa [slitRayHeight, t] using hmain

/-- A point of the cylinder has two distinct preimages under the cylinder gluing map exactly when
it lies on the finite part of the cylinder ray. -/
theorem cylinderSlitMap_doubled_iff (z : SlitCylinder) :
    (∃ y₁ y₂ : SlitStrip, y₁ ≠ y₂ ∧ cylinderSlitMap y₁ = z ∧ cylinderSlitMap y₂ = z) ↔
      z ∈ slitRayPath.finiteRay := by
  rw [finiteRay_slitRayPath]
  constructor
  · rintro ⟨y₁, y₂, hne, h1, h2⟩
    by_contra hz1
    have hz1' : z.1 ≠ 0 := hz1
    have hq1 : AddCircle.ofUnitInterval (2 * Real.pi) y₁.1 = z.1 := by
      simpa [cylinderSlitMap_apply] using congrArg Prod.fst h1
    have hq2 : AddCircle.ofUnitInterval (2 * Real.pi) y₂.1 = z.1 := by
      simpa [cylinderSlitMap_apply] using congrArg Prod.fst h2
    have hz₁zero : AddCircle.ofUnitInterval (2 * Real.pi) y₁.1 ≠ 0 := by rw [hq1]; exact hz1'
    have hz₂zero : AddCircle.ofUnitInterval (2 * Real.pi) y₂.1 ≠ 0 := by rw [hq2]; exact hz1'
    have ht : y₁.1 = y₂.1 :=
      (AddCircle.ofUnitInterval_injOn_nonzero (p := 2 * Real.pi)) hz₁zero hz₂zero
        (hq1.trans hq2.symm)
    have hs : y₁.2 = y₂.2 := by
      simpa [cylinderSlitMap_apply] using congrArg Prod.snd (h1.trans h2.symm)
    exact hne (Prod.ext ht hs)
  · intro hz0
    refine ⟨(0, z.2), (1, z.2), ?_, ?_, ?_⟩
    · intro h
      have h' : ((0 : I) : ℝ) = ((1 : I) : ℝ) :=
        congrArg (fun t : I => (t : ℝ)) (congrArg Prod.fst h)
      norm_num at h'
    · apply Prod.ext
      · change AddCircle.ofUnitInterval (2 * Real.pi) 0 = z.1
        rw [AddCircle.ofUnitInterval_zero]
        exact hz0.symm
      · rfl
    · apply Prod.ext
      · change AddCircle.ofUnitInterval (2 * Real.pi) 1 = z.1
        rw [AddCircle.ofUnitInterval_one]
        exact hz0.symm
      · rfl

/-- The finite part of the cylinder ray meets the original boundary only at the base point. -/
theorem slitRayPath_mem_boundary_iff {t : I} {x : SlitCylinder}
    (hx : (slitRayPath t : OnePoint SlitCylinder) = (↑x : OnePoint SlitCylinder)) :
    (x ∈ cylinderOrigBoundary ↔ t = 0) := by
  have ht1 : (t : ℝ) < 1 := Path.lt_one_of_apply_eq_coe slitRayPath hx
  have hne : (t : ℝ) ≠ 1 := ne_of_lt ht1
  have hx' : slitRayRadial t = x := by
    change slitRayPoint t = (↑x : OnePoint SlitCylinder) at hx
    rw [slitRayPoint, dite_eq_right hne] at hx
    exact OnePoint.coe_injective hx
  subst hx'
  change slitRayHeight t = 0 ↔ t = 0
  constructor
  · intro hzero
    dsimp [slitRayHeight] at hzero
    have hden : (1 : ℝ) - (t : ℝ) ≠ 0 := by linarith
    field_simp [hden] at hzero
    exact Subtype.ext (by simpa using hzero)
  · intro ht
    rw [ht]
    simp [slitRayHeight]

/-- The cut boundary of the cylinder is contained over the original boundary and the finite ray. -/
theorem cylinderSlitBoundary_subset :
    cylinderSlitGluing.B ⊆ (cylinderSlitGluing.q : SlitStrip → SlitCylinder) ⁻¹'
      (cylinderSlitBoundaryData.boundary ∪ slitRayPath.finiteRay) := by
  intro y hy
  change y ∈ cylinderSlitBoundary at hy
  have hy' : y.1 = 0 ∨ y.1 = 1 ∨ y.2.val = 0 := by
    simpa [cylinderSlitBoundary] using hy
  rw [cylinderSlitBoundaryData_boundary, finiteRay_slitRayPath]
  change cylinderSlitMap y ∈ {z : SlitCylinder | z.2.val = 0} ∪ {z : SlitCylinder | z.1 = 0}
  rcases hy' with h0 | h1 | h2
  · right
    simp [cylinderSlitMap_apply, h0]
  · right
    simp [cylinderSlitMap_apply, h1]
  · left
    simp [cylinderSlitMap_apply, h2]

/-- On the cylinder cut boundary, the interval coordinate is a bank value exactly over the finite
part of the ray. -/
theorem cylinderSlitTheta_bank_iff (b : cylinderSlitGluing.B) :
    (cylinderSlitTheta b = 0 ∨ cylinderSlitTheta b = 1) ↔
      ((cylinderSlitGluing.q : SlitStrip → SlitCylinder) b) ∈ slitRayPath.finiteRay := by
  rw [finiteRay_slitRayPath]
  change (b.val.1 = 0 ∨ b.val.1 = 1) ↔ (AddCircle.ofUnitInterval (2 * Real.pi) b.val.1 = 0)
  exact (AddCircle.ofUnitInterval_eq_zero_iff (p := 2 * Real.pi)).symm

/-- Over every point of the finite part of the cylinder ray, both bank coordinates occur. -/
theorem exists_cylinderSlitTheta_eq_of_mem_finiteRay (x : SlitCylinder)
    (hx : x ∈ slitRayPath.finiteRay) (w : I) (hw : w ∈ ({0, 1} : Set I)) :
    ∃ b : cylinderSlitGluing.B,
      ((cylinderSlitGluing.q : SlitStrip → SlitCylinder) b) = x ∧ cylinderSlitTheta b = w := by
  rw [finiteRay_slitRayPath] at hx
  have hw' : w = 0 ∨ w = 1 := by simpa using hw
  rcases hw' with rfl | rfl
  · refine ⟨⟨(0, x.2), ?_⟩, ?_, ?_⟩
    · change (0 : I) = 0 ∨ (0 : I) = 1 ∨ x.2.val = 0
      left
      rfl
    · apply Prod.ext
      · change AddCircle.ofUnitInterval (2 * Real.pi) 0 = x.1
        rw [AddCircle.ofUnitInterval_zero]
        exact hx.symm
      · rfl
    · rfl
  · refine ⟨⟨(1, x.2), ?_⟩, ?_, ?_⟩
    · change (1 : I) = 0 ∨ (1 : I) = 1 ∨ x.2.val = 0
      right
      left
      rfl
    · apply Prod.ext
      · change AddCircle.ofUnitInterval (2 * Real.pi) 1 = x.1
        rw [AddCircle.ofUnitInterval_one]
        exact hx.symm
      · rfl
    · rfl

/-- **Complete global interval ray-slit model of the infinite cylinder** cut along the proper ray
`t ↦ (0, t / (1 - t))`. -/
@[expose]
def cylinderIntervalRaySlitModel : IntervalRaySlitData SlitCylinder SlitStrip :=
  cylinderSlitGluing.toIntervalRaySlitData cylinderSlitBoundaryData slitCylinderBasePoint
    slitRayPath slitRayPath_injective
    cylinderSlitMap_doubled_iff
    (fun _ _ hx => slitRayPath_mem_boundary_iff hx)
    cylinderSlitBoundary_subset
    cylinderSlitTheta_bank_iff
    exists_cylinderSlitTheta_eq_of_mem_finiteRay

/-- The cylinder retracts onto its boundary circle, by applying
`CutOpenData.exists_retraction` to the cut-open presentation of the assembled
`IntervalRaySlitData`. -/
theorem cylinderSlit_exists_retraction_via_intervalRaySlitData :
    ∃ r : C(SlitCylinder, cylinderOrigBoundary), ∀ x : cylinderOrigBoundary, r x = x :=
  cylinderIntervalRaySlitModel.cut.exists_retraction

end TauCeti
