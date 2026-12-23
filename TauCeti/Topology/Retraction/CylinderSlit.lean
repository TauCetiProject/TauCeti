/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Retraction.SlitTopology

/-!
# Global slit model: the infinite cylinder cut along a proper ray

This file carries out the global gluing of the local slit models for the simplest noncompact
surface with compact boundary: the infinite cylinder `S¹ × [0, ∞)` with boundary `S¹ × {0}`,
cut along the proper ray `{0} × [0, ∞)` starting at the boundary point `(0, 0)`.

* `TauCeti.SlitCylinder` is the cylinder `AddCircle (2π) × [0, ∞)`.
* `TauCeti.SlitStrip` is the cut-open cylinder `[0, 1] × [0, ∞)`.
* `TauCeti.cylinderSlitMap : SlitStrip → SlitCylinder` wraps the angle coordinate onto the
  circle; it is a closed quotient map, identifying the two bank edges `t = 0` and `t = 1` onto
  the ray `{0} × [0, ∞)` and mapping the bottom edge `s = 0` onto the boundary circle.
* `TauCeti.cylinderSlitGluing : CutGluing SlitCylinder SlitStrip` packages the gluing map, the
  closed cut boundary `B` (the two banks together with the bottom edge), the fibre-separation
  condition and injectivity off `B`.
* `TauCeti.cylinderSlitBoundaryData : BoundaryCoordinateData cylinderSlitGluing I` supplies the
  boundary loop `t ↦ (exp (2π i t), 0)` and the cut-open coordinate `theta(t, s) = t`, with the
  two banks mapped to `0` and `1`.
* `TauCeti.cylinderCutOpenData : CutOpenData SlitCylinder SlitStrip I` is the assembled global
  cut-open presentation.

The boundary loop is `gamma t = (↑(2π t), 0)` in `AddCircle (2π)`; the two banks map to `0` and
`1` where `gamma` takes the same value `(0, 0)`, so `factorsThrough_q` follows from equality of
the glued points. This model is the prototype for the general global slit gluing on a noncompact
surface with compact boundary: the intention is that a general cut surface looks, near the ray,
like the local models `TauCeti.planeSlitGluing` (interior points of the ray) and
`TauCeti.halfPlaneSlitGluing` (the boundary endpoint), glued along the ray by the strip
coordinates `(t, s)`. Neither that local identification nor the transport of this strip model
along a proper embedded ray in a general surface is carried out here; both remain for the general
case.

## Main results

* `TauCeti.slitCircleMap_eq_zero_iff`, `TauCeti.slitCircleMap_injOn_nonzero`: the wrapping map
  vanishes exactly at the endpoints of `I` and is injective away from them.
* `TauCeti.cylinderSlitGluing`: global slit gluing of the infinite cylinder along its proper ray.
* `TauCeti.cylinderSlitBoundaryData`: compatible boundary loop and cut-open coordinate data.
* `TauCeti.cylinderCutOpenData`: the assembled `CutOpenData` presentation.
* `TauCeti.cylinderSlit_exists_retraction`: the infinite cylinder retracts onto its boundary
  circle.
-/

public section

noncomputable section

open Set Topology
open scoped OnePoint unitInterval

namespace TauCeti

/-- The closed half-line `[0, ∞)` used as the radial factor of the cylinder model. -/
abbrev SlitHalfLine : Type := {s : ℝ // 0 ≤ s}

/-- The infinite cylinder `S¹ × [0, ∞)` with compact boundary `S¹ × {0}`: the surface model cut
along a proper ray. -/
abbrev SlitCylinder : Type := AddCircle (2 * Real.pi) × SlitHalfLine

/-- The cut-open cylinder: the closed strip `[0, 1] × [0, ∞)`. -/
abbrev SlitStrip : Type := I × SlitHalfLine

/-- The angle coordinate `t ↦ 2π t` wrapped onto the circle `AddCircle (2π)`. -/
@[expose]
def slitCircleMap : C(I, AddCircle (2 * Real.pi)) where
  toFun t := ((2 * Real.pi * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi))
  continuous_toFun := by
    have h : Continuous fun t : I => (2 * Real.pi * (t : ℝ) : ℝ) := by fun_prop
    exact (AddCircle.continuous_mk' (p := 2 * Real.pi)).comp h

@[simp]
lemma slitCircleMap_apply (t : I) :
    slitCircleMap t = ((2 * Real.pi * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := rfl

lemma slitCircleMap_zero : slitCircleMap 0 = 0 := by
  change ((2 * Real.pi * (0 : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0
  simp

lemma slitCircleMap_one : slitCircleMap 1 = 0 := by
  change ((2 * Real.pi * (1 : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0
  rw [mul_one]
  exact AddCircle.coe_period (2 * Real.pi)

/-- The angle wrapping map `I → AddCircle (2π)` is surjective. -/
theorem slitCircleMap_surjective : Function.Surjective slitCircleMap := by
  have hp : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
  intro z
  have hmem : z ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc 0 (0 + 2 * Real.pi) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ z
  obtain ⟨u, hu, rfl⟩ := hmem
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 2 * Real.pi := by simpa using hu.2
  let t : I := ⟨u / (2 * Real.pi), by
    constructor
    · exact div_nonneg hu0 hp.le
    · exact (div_le_one hp).mpr hu1⟩
  refine ⟨t, ?_⟩
  change ((2 * Real.pi * (u / (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) =
    ((u : ℝ) : AddCircle (2 * Real.pi))
  rw [mul_div_cancel₀ _ hp.ne']

/-- The wrapping map `slitCircleMap : I → AddCircle (2π)` vanishes exactly at the two endpoints
of the interval. -/
theorem slitCircleMap_eq_zero_iff {t : I} :
    slitCircleMap t = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  constructor
  · intro h
    by_cases hlt : (t : ℝ) < 1
    · left
      have hp : 0 < 2 * Real.pi := by positivity
      have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
      have hmem : 2 * Real.pi * (t : ℝ) ∈ Ico 0 (2 * Real.pi) := by
        constructor
        · exact mul_nonneg hp.le t.property.1
        · simpa using mul_lt_mul_of_pos_left hlt hp
      have hzero : 2 * Real.pi * (t : ℝ) = 0 := by
        apply (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp
        simpa [slitCircleMap] using h
      exact (mul_eq_zero.mp hzero).resolve_left hp.ne'
    · right
      exact le_antisymm t.property.2 (le_of_not_gt hlt)
  · rintro (h | h)
    · have ht : t = 0 := Subtype.ext h
      rw [ht]
      exact slitCircleMap_zero
    · have ht : t = 1 := Subtype.ext h
      rw [ht]
      exact slitCircleMap_one

/-- The wrapping map is injective off its zero fibre: if two points of `I` have the same nonzero
image in the circle, they are equal. -/
theorem slitCircleMap_injOn_nonzero :
    Set.InjOn slitCircleMap {t : I | slitCircleMap t ≠ 0} := by
  intro s hs t ht hst
  have hp : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
  have hs1 : (s : ℝ) ≠ 1 := fun h => hs (slitCircleMap_eq_zero_iff.mpr (Or.inr h))
  have ht1 : (t : ℝ) ≠ 1 := fun h => ht (slitCircleMap_eq_zero_iff.mpr (Or.inr h))
  have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs1
  have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
  have hmem_s : 2 * Real.pi * (s : ℝ) ∈ Ico 0 (0 + 2 * Real.pi) := by
    constructor
    · exact mul_nonneg hp.le s.property.1
    · simpa using mul_lt_mul_of_pos_left hslt hp
  have hmem_t : 2 * Real.pi * (t : ℝ) ∈ Ico 0 (0 + 2 * Real.pi) := by
    constructor
    · exact mul_nonneg hp.le t.property.1
    · simpa using mul_lt_mul_of_pos_left htlt hp
  have hcoeq : ((2 * Real.pi * (s : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
    simpa [slitCircleMap] using hst
  have heq : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (t : ℝ) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem_s hmem_t).mp hcoeq
  exact Subtype.ext (mul_left_cancel₀ hp.ne' heq)

/-- The wrapping map from the interval to the circle is a closed quotient map, since `I` is
compact and the circle is Hausdorff. -/
theorem slitCircleMap_isQuotientMap : IsQuotientMap slitCircleMap := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hproper : IsProperMap (slitCircleMap : I → AddCircle (2 * Real.pi)) :=
    slitCircleMap.continuous.isProperMap
  exact hproper.isClosedMap.isQuotientMap slitCircleMap.continuous slitCircleMap_surjective

/-- The gluing map of the cut-open cylinder back to the cylinder: `(t, s) ↦ (2π t, s)`. -/
@[expose]
def cylinderSlitMap : C(SlitStrip, SlitCylinder) where
  toFun y := (slitCircleMap y.1, y.2)
  continuous_toFun :=
    (slitCircleMap.continuous.comp continuous_fst).prodMk continuous_snd

@[simp]
lemma cylinderSlitMap_apply (y : SlitStrip) :
    cylinderSlitMap y = (slitCircleMap y.1, y.2) := rfl

/-- The cut boundary of the strip model: the two banks `t = 0`, `t = 1` and the bottom boundary
`s = 0`. -/
@[expose]
def cylinderSlitBoundary : Set SlitStrip := {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2.val = 0}

/-- The original boundary of the cylinder model: `S¹ × {0}`. -/
@[expose]
def cylinderOrigBoundary : Set SlitCylinder := {z | z.2.val = 0}

/-- The boundary loop of the cylinder model: `t ↦ (2π t, 0)`. -/
@[expose]
def cylinderSlitGamma : C(I, cylinderOrigBoundary) where
  toFun t := ⟨(slitCircleMap t, ⟨0, le_rfl⟩), rfl⟩
  continuous_toFun := by
    have h : Continuous fun t : I => (slitCircleMap t, (⟨0, le_rfl⟩ : SlitHalfLine)) :=
      slitCircleMap.continuous.prodMk continuous_const
    exact h.subtype_mk fun t => rfl

@[simp]
lemma cylinderSlitGamma_coe (t : I) :
    (cylinderSlitGamma t : SlitCylinder) = (slitCircleMap t, ⟨0, le_rfl⟩) := rfl

/-- **Global slit gluing of the infinite cylinder along its proper ray.** The quotient map
`(t, s) ↦ (2π t, s)` identifies the two bank edges of the strip with the ray `{0} × [0, ∞)`,
the cut boundary `B` is closed, no fibre meets both `B` and its complement, and the map is
injective off `B`. -/
@[expose]
def cylinderSlitGluing : CutGluing SlitCylinder SlitStrip where
  q := cylinderSlitMap
  isQuotientMap_q := by
    have hproper : IsProperMap (cylinderSlitMap : SlitStrip → SlitCylinder) := by
      have hcircle : IsProperMap (slitCircleMap : I → AddCircle (2 * Real.pi)) :=
        slitCircleMap.continuous.isProperMap
      have hprod : IsProperMap (Prod.map (slitCircleMap : I → AddCircle (2 * Real.pi))
          (id : SlitHalfLine → SlitHalfLine)) := hcircle.prodMap isProperMap_id
      exact hprod
    have hsurj : Function.Surjective (cylinderSlitMap : SlitStrip → SlitCylinder) := by
      intro z
      obtain ⟨t, ht⟩ := slitCircleMap_surjective z.1
      exact ⟨(t, z.2), by simp [ht]⟩
    exact hproper.isClosedMap.isQuotientMap cylinderSlitMap.continuous hsurj
  B := cylinderSlitBoundary
  isClosed_B := by
    have h0 : IsClosed {y : SlitStrip | y.1 = 0} :=
      isClosed_singleton.preimage (continuous_fst : Continuous fun y : SlitStrip => y.1)
    have h1 : IsClosed {y : SlitStrip | y.1 = 1} :=
      isClosed_singleton.preimage (continuous_fst : Continuous fun y : SlitStrip => y.1)
    have h2 : IsClosed {y : SlitStrip | y.2.val = 0} := by
      have hcont : Continuous fun y : SlitStrip => y.2.val :=
        continuous_subtypeVal.comp continuous_snd
      have hset : {y : SlitStrip | y.2.val = 0} =
          (fun y : SlitStrip => y.2.val) ⁻¹' {0} := by
        ext y
        simp
      rw [hset]
      exact isClosed_singleton.preimage hcont
    have hB : cylinderSlitBoundary =
        {y : SlitStrip | y.1 = 0} ∪ {y : SlitStrip | y.1 = 1} ∪ {y : SlitStrip | y.2.val = 0} := by
      ext y
      simp [cylinderSlitBoundary, or_assoc]
    rw [hB]
    exact (h0.union h1).union h2
  preimage_image_B_subset := by
    have hqB : (cylinderSlitMap : SlitStrip → SlitCylinder) '' cylinderSlitBoundary =
        {z : SlitCylinder | z.2.val = 0 ∨ z.1 = 0} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hy0 | hy1 | hy2
        · right
          simp [cylinderSlitMap, hy0]
        · right
          simp [cylinderSlitMap, hy1]
        · left
          simp [cylinderSlitMap, hy2]
      · intro hz
        rcases hz with hz2 | hz1
        · obtain ⟨t, ht⟩ := slitCircleMap_surjective z.1
          refine ⟨(t, ⟨0, le_rfl⟩), Or.inr (Or.inr rfl), ?_⟩
          exact Prod.ext ht (Subtype.ext hz2).symm
        · refine ⟨(0, z.2), Or.inl rfl, ?_⟩
          exact Prod.ext (by simpa [cylinderSlitMap, slitCircleMap_zero] using hz1.symm) rfl
    intro y hy
    rw [hqB] at hy
    rcases hy with hy2 | hy1
    · exact Or.inr (Or.inr hy2)
    · have hy1' : slitCircleMap y.1 = 0 := by simpa [cylinderSlitMap] using hy1
      rcases slitCircleMap_eq_zero_iff.mp hy1' with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
  injOn_compl_B := by
    have hB_false : ∀ y : SlitStrip, y ∉ cylinderSlitBoundary →
        y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ y.2.val ≠ 0 := by
      intro y hy
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact hy (Or.inl h)
      · intro h; exact hy (Or.inr (Or.inl h))
      · intro h; exact hy (Or.inr (Or.inr h))
    have hval_bounds : ∀ y : SlitStrip, y ∉ cylinderSlitBoundary →
        0 < (y.1 : ℝ) ∧ (y.1 : ℝ) < 1 := by
      intro y hy
      obtain ⟨hy0, hy1, -⟩ := hB_false y hy
      constructor
      · exact lt_of_le_of_ne y.1.property.1 (fun h => hy0 (Subtype.ext h.symm))
      · exact lt_of_le_of_ne y.1.property.2 (fun h => hy1 (Subtype.ext h))
    intro y₁ hy₁ y₂ hy₂ hq
    have hfst : slitCircleMap y₁.1 = slitCircleMap y₂.1 :=
      congrArg (fun z : SlitCylinder => z.1) hq
    have hsnd : y₁.2 = y₂.2 := congrArg (fun z : SlitCylinder => z.2) hq
    have hb₁ := hval_bounds y₁ hy₁
    have hb₂ := hval_bounds y₂ hy₂
    have hp : 0 < 2 * Real.pi := by positivity
    have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
    have hmem₁ : 2 * Real.pi * (y₁.1 : ℝ) ∈ Ico 0 (0 + 2 * Real.pi) := by
      constructor
      · exact mul_nonneg hp.le y₁.1.property.1
      · have hlt' : 2 * Real.pi * (y₁.1 : ℝ) < 2 * Real.pi * 1 :=
          mul_lt_mul_of_pos_left hb₁.2 hp
        simpa using hlt'
    have hmem₂ : 2 * Real.pi * (y₂.1 : ℝ) ∈ Ico 0 (0 + 2 * Real.pi) := by
      constructor
      · exact mul_nonneg hp.le y₂.1.property.1
      · have hlt' : 2 * Real.pi * (y₂.1 : ℝ) < 2 * Real.pi * 1 :=
          mul_lt_mul_of_pos_left hb₂.2 hp
        simpa using hlt'
    have hcoeeq : ((2 * Real.pi * (y₁.1 : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
        ((2 * Real.pi * (y₂.1 : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by
      simpa [slitCircleMap] using hfst
    have hteq : 2 * Real.pi * (y₁.1 : ℝ) = 2 * Real.pi * (y₂.1 : ℝ) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem₁ hmem₂).mp hcoeeq
    have ht : y₁.1 = y₂.1 := Subtype.ext (by nlinarith)
    exact Prod.ext ht hsnd

/-- The cut-open boundary coordinate of the strip model: `theta(t, s) = t`. -/
@[expose]
def cylinderSlitTheta : C(cylinderSlitGluing.B, I) where
  toFun b := b.val.1
  continuous_toFun := continuous_fst.comp continuous_subtypeVal

@[simp]
lemma cylinderSlitTheta_apply (b : cylinderSlitGluing.B) : cylinderSlitTheta b = b.val.1 := rfl

/-- The global boundary coordinate data of the cylinder slit model: boundary `S¹ × {0}`, the
loop `t ↦ (2π t, 0)`, and cut-open coordinate `(t, s) ↦ t`. -/
@[expose]
def cylinderSlitBoundaryData : BoundaryCoordinateData cylinderSlitGluing I where
  boundary := cylinderOrigBoundary
  gamma := cylinderSlitGamma
  theta := cylinderSlitTheta
  image_boundary := by
    ext z
    constructor
    · rintro ⟨b, ⟨-, hb⟩, rfl⟩
      exact hb
    · intro hz
      have hz2 : z.2.val = 0 := hz
      obtain ⟨t, ht⟩ := slitCircleMap_surjective z.1
      refine ⟨(t, ⟨0, le_rfl⟩), ⟨Or.inr (Or.inr rfl), ?_⟩, ?_⟩
      · change (cylinderSlitMap (t, ⟨0, le_rfl⟩)).2.val = 0
        rfl
      · exact Prod.ext ht (Subtype.ext hz2).symm
  compatible_boundary := by
    intro b hb
    have hb2 : b.val.2.val = 0 := hb
    change (cylinderSlitGamma (b.val.1) : SlitCylinder) = cylinderSlitMap b.val
    rw [cylinderSlitGamma_coe]
    simp only [cylinderSlitMap_apply]
    rw [show b.val.2 = (⟨0, le_rfl⟩ : SlitHalfLine) from Subtype.ext hb2]
  factorsThrough_q := by
    intro b₁ b₂ hq
    simp only [cylinderSlitTheta_apply]
    apply Subtype.ext
    rw [cylinderSlitGamma_coe, cylinderSlitGamma_coe]
    have hfst : slitCircleMap b₁.val.1 = slitCircleMap b₂.val.1 :=
      congrArg (fun z : SlitCylinder => z.1) hq
    rw [hfst]

lemma cylinderSlitGluing_B : cylinderSlitGluing.B = cylinderSlitBoundary := rfl

@[simp]
lemma cylinderSlitBoundaryData_boundary :
    cylinderSlitBoundaryData.boundary = cylinderOrigBoundary := rfl

@[simp]
lemma cylinderSlitBoundaryData_gamma : cylinderSlitBoundaryData.gamma = cylinderSlitGamma := rfl

/-- The assembled global cut-open presentation of the infinite cylinder cut along its proper
ray. -/
def cylinderCutOpenData : CutOpenData SlitCylinder SlitStrip I :=
  cylinderSlitGluing.toCutOpenData cylinderSlitBoundaryData

/-- The infinite cylinder retracts onto its boundary circle, fixing it pointwise. The retraction is
constructed on the cut-open strip and descends along the gluing map: it is a retraction of the
cylinder, not of the strip. -/
theorem cylinderSlit_exists_retraction :
    ∃ r : C(SlitCylinder, cylinderOrigBoundary), ∀ x : cylinderOrigBoundary, r x = x :=
  cylinderSlitGluing.exists_retraction cylinderSlitBoundaryData

end TauCeti
