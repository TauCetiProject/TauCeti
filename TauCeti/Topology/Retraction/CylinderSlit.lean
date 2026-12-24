/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
public import TauCeti.Topology.Retraction.SlitTopology

/-!
# Global slit model: the infinite cylinder cut along a proper ray

This file carries out the global gluing of the local slit models for the simplest noncompact
surface with compact boundary: the infinite cylinder `S¹ × [0, ∞)` with boundary `S¹ × {0}`,
cut along the proper ray `{0} × [0, ∞)` starting at the boundary point `(0, 0)`.

* `TauCeti.SlitCylinder` is the cylinder `AddCircle (2π) × [0, ∞)`.
* `TauCeti.SlitStrip` is the cut-open cylinder `[0, 1] × [0, ∞)`.
* `TauCeti.cylinderSlitMap : SlitStrip → SlitCylinder` wraps the angle coordinate onto the
  circle via `AddCircle.ofUnitInterval (2 * Real.pi)`; it is a closed quotient map, identifying
  the two bank edges `t = 0` and `t = 1` onto the ray `{0} × [0, ∞)` and mapping the bottom edge
  `s = 0` onto the boundary circle.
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

/-- The period `2π` of the circle factor is positive. -/
instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The closed half-line `[0, ∞)` used as the radial factor of the cylinder model. -/
abbrev SlitHalfLine : Type := {s : ℝ // 0 ≤ s}

/-- The infinite cylinder `S¹ × [0, ∞)` with compact boundary `S¹ × {0}`: the surface model cut
along a proper ray. -/
abbrev SlitCylinder : Type := AddCircle (2 * Real.pi) × SlitHalfLine

/-- The cut-open cylinder: the closed strip `[0, 1] × [0, ∞)`. -/
abbrev SlitStrip : Type := I × SlitHalfLine

/-- The gluing map of the cut-open cylinder back to the cylinder: `(t, s) ↦ (2π t, s)`. -/
@[expose]
def cylinderSlitMap : C(SlitStrip, SlitCylinder) where
  toFun y := (AddCircle.ofUnitInterval (2 * Real.pi) y.1, y.2)
  continuous_toFun :=
    ((AddCircle.ofUnitInterval (2 * Real.pi)).continuous.comp continuous_fst).prodMk continuous_snd

@[simp]
lemma cylinderSlitMap_apply (y : SlitStrip) :
    cylinderSlitMap y = (AddCircle.ofUnitInterval (2 * Real.pi) y.1, y.2) := rfl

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
  toFun t := ⟨(AddCircle.ofUnitInterval (2 * Real.pi) t, ⟨0, le_rfl⟩), rfl⟩
  continuous_toFun := by
    have h : Continuous fun t : I =>
        (AddCircle.ofUnitInterval (2 * Real.pi) t, (⟨0, le_rfl⟩ : SlitHalfLine)) :=
      (AddCircle.ofUnitInterval (2 * Real.pi)).continuous.prodMk continuous_const
    exact h.subtype_mk fun t => rfl

@[simp]
lemma cylinderSlitGamma_coe (t : I) :
    (cylinderSlitGamma t : SlitCylinder) =
      (AddCircle.ofUnitInterval (2 * Real.pi) t, ⟨0, le_rfl⟩) := rfl

/-- **Global slit gluing of the infinite cylinder along its proper ray.** The quotient map
`(t, s) ↦ (2π t, s)` identifies the two bank edges of the strip with the ray `{0} × [0, ∞)`,
the cut boundary `B` is closed, no fibre meets both `B` and its complement, and the map is
injective off `B`. -/
@[expose]
def cylinderSlitGluing : CutGluing SlitCylinder SlitStrip where
  q := cylinderSlitMap
  isQuotientMap_q := by
    have hproper : IsProperMap (cylinderSlitMap : SlitStrip → SlitCylinder) := by
      have hcircle : IsProperMap
          (AddCircle.ofUnitInterval (2 * Real.pi) : I → AddCircle (2 * Real.pi)) :=
        (AddCircle.ofUnitInterval (2 * Real.pi)).continuous.isProperMap
      have hprod : IsProperMap (Prod.map
          (AddCircle.ofUnitInterval (2 * Real.pi) : I → AddCircle (2 * Real.pi))
          (id : SlitHalfLine → SlitHalfLine)) := hcircle.prodMap isProperMap_id
      exact hprod
    have hsurj : Function.Surjective (cylinderSlitMap : SlitStrip → SlitCylinder) := by
      intro z
      obtain ⟨t, ht⟩ := AddCircle.surjective_ofUnitInterval (p := 2 * Real.pi) z.1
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
          change AddCircle.ofUnitInterval (2 * Real.pi) y.1 = 0
          rw [hy0, AddCircle.ofUnitInterval_zero]
        · right
          change AddCircle.ofUnitInterval (2 * Real.pi) y.1 = 0
          rw [hy1, AddCircle.ofUnitInterval_one]
        · left
          exact hy2
      · intro hz
        rcases hz with hz2 | hz1
        · obtain ⟨t, ht⟩ := AddCircle.surjective_ofUnitInterval (p := 2 * Real.pi) z.1
          refine ⟨(t, ⟨0, le_rfl⟩), Or.inr (Or.inr rfl), ?_⟩
          exact Prod.ext ht (Subtype.ext hz2).symm
        · refine ⟨(0, z.2), Or.inl rfl, ?_⟩
          apply Prod.ext
          · change AddCircle.ofUnitInterval (2 * Real.pi) (0 : I) = z.1
            rw [AddCircle.ofUnitInterval_zero]
            exact hz1.symm
          · rfl
    intro y hy
    rw [hqB] at hy
    rcases hy with hy2 | hy1
    · exact Or.inr (Or.inr hy2)
    · have hy1' : AddCircle.ofUnitInterval (2 * Real.pi) y.1 = 0 := by
        simpa [cylinderSlitMap] using hy1
      rcases (AddCircle.ofUnitInterval_eq_zero_iff (p := 2 * Real.pi)).mp hy1' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  injOn_compl_B := by
    have hB_false : ∀ y : SlitStrip, y ∉ cylinderSlitBoundary →
        y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ y.2.val ≠ 0 := by
      intro y hy
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact hy (Or.inl h)
      · intro h; exact hy (Or.inr (Or.inl h))
      · intro h; exact hy (Or.inr (Or.inr h))
    intro y₁ hy₁ y₂ hy₂ hq
    have hfst : AddCircle.ofUnitInterval (2 * Real.pi) y₁.1 =
        AddCircle.ofUnitInterval (2 * Real.pi) y₂.1 :=
      congrArg (fun z : SlitCylinder => z.1) hq
    have hsnd : y₁.2 = y₂.2 := congrArg (fun z : SlitCylinder => z.2) hq
    have hz₁ : AddCircle.ofUnitInterval (2 * Real.pi) y₁.1 ≠ 0 := by
      intro h
      rcases (AddCircle.ofUnitInterval_eq_zero_iff (p := 2 * Real.pi)).mp h with h0 | h1
      · exact (hB_false y₁ hy₁).1 h0
      · exact (hB_false y₁ hy₁).2.1 h1
    have hz₂ : AddCircle.ofUnitInterval (2 * Real.pi) y₂.1 ≠ 0 := by
      intro h
      rcases (AddCircle.ofUnitInterval_eq_zero_iff (p := 2 * Real.pi)).mp h with h0 | h1
      · exact (hB_false y₂ hy₂).1 h0
      · exact (hB_false y₂ hy₂).2.1 h1
    exact Prod.ext (AddCircle.ofUnitInterval_injOn_nonzero hz₁ hz₂ hfst) hsnd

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
      obtain ⟨t, ht⟩ := AddCircle.surjective_ofUnitInterval (p := 2 * Real.pi) z.1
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
    have hfst : AddCircle.ofUnitInterval (2 * Real.pi) b₁.val.1 =
        AddCircle.ofUnitInterval (2 * Real.pi) b₂.val.1 :=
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
  (cylinderSlitGluing.toCutOpenData cylinderSlitBoundaryData).exists_retraction

end TauCeti
