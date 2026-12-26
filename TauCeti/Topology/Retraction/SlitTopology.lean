/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions.SumProd
public import TauCeti.Topology.Retraction.RaySlit

/-!
# Slit topology: gluing data, boundary coordinates, and local half-disc models

The cut-open retraction interface `TauCeti.CutOpenData` mixes two kinds of data:

* the **slit topology** — a quotient map `q : Y → X` gluing the two banks of a cut, with cut
  boundary `B ⊆ Y` such that no fibre meets both `B` and its complement and `q` is injective off
  `B`;
* the **boundary coordinates** — a boundary parametrization `gamma : C(Z, boundary)` and a
  compatible cut-open coordinate `theta : C(B, Z)`.

This file separates these two layers. `TauCeti.CutGluing` records the slit-topology part,
`TauCeti.BoundaryCoordinateData` the boundary-coordinate part, and
`TauCeti.CutGluing.toCutOpenData` reassembles `TauCeti.CutOpenData`, hence
`TauCeti.IntervalRaySlitData`/`TauCeti.RaySlitData` once the base point, simple proper ray and
the geometric slit conditions tying the cut and boundary to the ray are supplied.

It also constructs the two **local slit models** needed to glue a global slit topology along a
proper embedded ray:

* `TauCeti.planeSlitGluing`: the local model at an interior point of the ray — the plane cut
  along a line, modelled by the disjoint union of the two closed half-planes over the two banks,
  with the quotient map given by inclusion;
* `TauCeti.halfPlaneSlitGluing`: the local model at the boundary endpoint of the ray — the closed
  half-plane cut along its inward normal ray, modelled by the disjoint union of the two closed
  half-planes.

In both models the quotient map glues the duplicated bank onto the cut locus, the cut boundary
`B` is closed, no fibre meets both `B` and its complement, and `q` is injective off `B`. The
global gluing of these local models along a proper embedded ray is the remaining L3 construction.

## Main results

* `TauCeti.CutGluing`, `TauCeti.BoundaryCoordinateData`: the two layers of a cut-open
  presentation.
* `TauCeti.CutGluing.toCutOpenData`: reassembly into `TauCeti.CutOpenData`.
* `TauCeti.CutGluing.toIntervalRaySlitData`, `TauCeti.CutGluing.toRaySlitData`: the ray-slit
  data from gluing data, boundary coordinates, a simple proper ray and the slit conditions.
* `TauCeti.isQuotientMap_sumElim_subtypeVal`: gluing two closed pieces by inclusion is a quotient
  map.
* `TauCeti.planeSlitGluing` and `TauCeti.halfPlaneSlitGluing`: the local interior and boundary
  slit models.
-/

public section

open Set Topology
open scoped OnePoint unitInterval

universe u v w

namespace TauCeti

/-- The slit-topology part of a cut-open presentation: a quotient map `q : Y → X` gluing the two
banks of a cut, with cut boundary `B ⊆ Y` such that no fibre of `q` meets both `B` and its
complement and `q` is injective off `B`. -/
structure CutGluing (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The gluing map from the cut space back to the original space. -/
  q : C(Y, X)
  /-- The gluing map is a quotient map. -/
  isQuotientMap_q : IsQuotientMap (q : Y → X)
  /-- The boundary of the cut space. -/
  B : Set Y
  /-- The boundary of the cut space is closed. -/
  isClosed_B : IsClosed B
  /-- Every point in `q '' B` has all of its preimages in `B`. -/
  preimage_image_B_subset : (q : Y → X) ⁻¹' ((q : Y → X) '' B) ⊆ B
  /-- The gluing map is injective away from the boundary of the cut space. -/
  injOn_compl_B : Set.InjOn (q : Y → X) Bᶜ

/-- The boundary-coordinate part of a cut-open presentation for a fixed gluing `G`: the
parametrization `gamma` of the original boundary, the cut-open boundary coordinate `theta` on
`G.B`, and their compatibility with the gluing map and with the fibres of `q` on `G.B`. -/
structure BoundaryCoordinateData {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (G : CutGluing X Y) (Z : Type w) [TopologicalSpace Z] where
  /-- The original boundary, the target of the retraction. -/
  boundary : Set X
  /-- A parametrization of the original boundary by the coordinate space. -/
  gamma : C(Z, boundary)
  /-- The cut-open boundary coordinate. -/
  theta : C(G.B, Z)
  /-- Every point of the original boundary is hit by the boundary part of the cut space. -/
  image_boundary : (G.q : Y → X) '' (G.B ∩ (G.q : Y → X) ⁻¹' boundary) = boundary
  /-- Over the original boundary, the boundary parameter agrees with the gluing map. -/
  compatible_boundary : ∀ b : G.B, (G.q : Y → X) b ∈ boundary →
    (gamma (theta b) : X) = (G.q : Y → X) b
  /-- The parametrized boundary map is constant on the fibres of the gluing map inside `B`. -/
  factorsThrough_q :
    Function.FactorsThrough (fun b : G.B => gamma (theta b)) (fun b : G.B => (G.q : Y → X) b)

/-- A parametrization of a boundary by a loop on the unit interval: a continuous surjection
`gamma : C(I, boundary)` whose endpoints agree. This is the boundary input that a slit construction
must supply. -/
structure BoundaryParametrization (X : Type*) [TopologicalSpace X] (boundary : Set X) where
  /-- The boundary loop. -/
  gamma : C(I, boundary)
  /-- The loop is closed: both endpoints are the same boundary point. -/
  gamma_zero_eq_one : (gamma 0 : X) = (gamma 1 : X)
  /-- The loop covers the whole boundary. -/
  surjective : Function.Surjective gamma

namespace CutGluing

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Reassemble a `TauCeti.CutOpenData` from its slit-topology part `G` and its boundary-coordinate
part `C`. -/
@[expose]
def toCutOpenData (G : CutGluing X Y) (C : BoundaryCoordinateData G Z) : CutOpenData X Y Z where
  q := G.q
  isQuotientMap_q := G.isQuotientMap_q
  B := G.B
  isClosed_B := G.isClosed_B
  boundary := C.boundary
  preimage_image_B_subset := G.preimage_image_B_subset
  injOn_compl_B := G.injOn_compl_B
  gamma := C.gamma
  theta := C.theta
  image_boundary := C.image_boundary
  compatible_boundary := C.compatible_boundary
  factorsThrough_q := C.factorsThrough_q

/-- The retraction of `X` onto `boundary` from slit gluing data and boundary coordinates, when the
cut space is normal and the coordinate space is a Tietze extension space. -/
theorem exists_retraction (G : CutGluing X Y) (C : BoundaryCoordinateData G Z)
    [NormalSpace Y] [TietzeExtension.{v, w} Z] :
    ∃ r : C(X, C.boundary), ∀ x : C.boundary, r x = x :=
  (G.toCutOpenData C).exists_retraction

/-- Assemble an `IntervalRaySlitData` from cut gluing data, boundary coordinate data in `I`, the
base point, a simple proper ray and the geometric slit conditions tying the cut and boundary to
the ray. -/
@[expose]
def toIntervalRaySlitData (G : CutGluing X Y) (C : BoundaryCoordinateData G I) (p : X)
    (ray : Path (p : OnePoint X) ∞) (ray_injective : Function.Injective ray)
    (cut_doubled_iff : ∀ x : X,
      (∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (G.q : Y → X) y₁ = x ∧ (G.q : Y → X) y₂ = x) ↔
        x ∈ ray.finiteRay)
    (ray_mem_boundary_iff : ∀ (t : I) (x : X), (ray t : OnePoint X) = x →
      (x ∈ C.boundary ↔ t = 0))
    (B_subset : G.B ⊆ (G.q : Y → X) ⁻¹' (C.boundary ∪ ray.finiteRay))
    (theta_bank_iff : ∀ b : G.B, (C.theta b = 0 ∨ C.theta b = 1) ↔
      ((G.q : Y → X) b) ∈ ray.finiteRay)
    (exists_theta_eq_of_mem_finiteRay : ∀ x ∈ ray.finiteRay, ∀ w ∈ ({0, 1} : Set I),
      ∃ b : G.B, ((G.q : Y → X) b) = x ∧ C.theta b = w) :
    IntervalRaySlitData X Y where
  cut := G.toCutOpenData C
  p := p
  ray := ray
  ray_injective := ray_injective
  cut_doubled_iff := cut_doubled_iff
  ray_mem_boundary_iff := ray_mem_boundary_iff
  B_subset := B_subset
  theta_bank_iff := theta_bank_iff
  exists_theta_eq_of_mem_finiteRay := exists_theta_eq_of_mem_finiteRay

/-- Assemble a `RaySlitData` with real boundary coordinate from cut gluing data, real boundary
coordinate data, the base point, a simple proper ray and the geometric slit conditions. -/
@[expose]
def toRaySlitData (G : CutGluing X Y) (C : BoundaryCoordinateData G ℝ) (p : X)
    (ray : Path (p : OnePoint X) ∞) (ray_injective : Function.Injective ray)
    (cut_doubled_iff : ∀ x : X,
      (∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (G.q : Y → X) y₁ = x ∧ (G.q : Y → X) y₂ = x) ↔
        x ∈ ray.finiteRay)
    (ray_mem_boundary_iff : ∀ (t : I) (x : X), (ray t : OnePoint X) = x →
      (x ∈ C.boundary ↔ t = 0))
    (B_subset : G.B ⊆ (G.q : Y → X) ⁻¹' (C.boundary ∪ ray.finiteRay)) :
    RaySlitData X Y ℝ where
  cut := G.toCutOpenData C
  p := p
  ray := ray
  ray_injective := ray_injective
  cut_doubled_iff := cut_doubled_iff
  ray_mem_boundary_iff := ray_mem_boundary_iff
  B_subset := B_subset

end CutGluing

/-- **Gluing two closed pieces by inclusion is a quotient map.** If `A` and `B` are closed subsets
of `X` covering `X`, then `Sum.elim Subtype.val Subtype.val : A ⊕ B → X` is a quotient map. -/
theorem isQuotientMap_sumElim_subtypeVal {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x : X, x ∈ A ∨ x ∈ B) :
    IsQuotientMap (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) := by
  have hcont : Continuous (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) :=
    continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩
  have hsurj : Function.Surjective (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) := by
    intro x
    rcases hcover x with hx | hx
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  have hclosed : IsClosedMap (Sum.elim (Subtype.val : A → X) (Subtype.val : B → X)) :=
    hA.isClosedMap_subtypeVal.sumElim hB.isClosedMap_subtypeVal
  exact hclosed.isQuotientMap hcont hsurj

section LocalModels

/-- The closed upper half-plane used in the local plane slit model. -/
abbrev SlitUpperHalfPlane : Set (ℝ × ℝ) := {p | 0 ≤ p.2}

/-- The closed lower half-plane used in the local plane slit model. -/
abbrev SlitLowerHalfPlane : Set (ℝ × ℝ) := {p | p.2 ≤ 0}

/-- The gluing map of the local interior slit model, given by inclusion on both half-planes. -/
@[expose]
def planeSlitMap : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ :=
  Sum.elim (Subtype.val : ↥SlitUpperHalfPlane → ℝ × ℝ)
    (Subtype.val : ↥SlitLowerHalfPlane → ℝ × ℝ)

/-- The `y`-coordinate of the local interior slit model, used to define its cut boundary. -/
@[expose]
def planeSlitBankCoord : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ :=
  Sum.elim (fun p : ↥SlitUpperHalfPlane => p.val.2)
    (fun p : ↥SlitLowerHalfPlane => p.val.2)

/-- The cut boundary of the local interior slit model: the two copies of the `x`-axis. -/
@[expose]
def planeSlitBoundary : Set (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) :=
  planeSlitBankCoord ⁻¹' {0}

/-- **Local slit model at an interior point of the ray.** The plane `ℝ × ℝ` cut along the
`x`-axis is modelled by the disjoint union of its two closed half-planes, one on each bank; the
gluing map is given by inclusion on both copies. The cut boundary `B` consists of the two copies
of the `x`-axis. -/
@[expose]
def planeSlitGluing : CutGluing (ℝ × ℝ) (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) where
  q := ⟨planeSlitMap,
    continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩⟩
  isQuotientMap_q := by
    refine isQuotientMap_sumElim_subtypeVal ?_ ?_ ?_
    · exact isClosed_le continuous_const continuous_snd
    · exact isClosed_le continuous_snd continuous_const
    · intro p
      by_cases hp : 0 ≤ p.2
      · exact Or.inl hp
      · exact Or.inr (le_of_lt (not_le.mp hp))
  B := planeSlitBoundary
  isClosed_B := by
    have hcont : Continuous planeSlitBankCoord :=
      continuous_sumElim.mpr ⟨continuous_snd.comp continuous_subtypeVal,
        continuous_snd.comp continuous_subtypeVal⟩
    exact isClosed_singleton.preimage hcont
  preimage_image_B_subset := by
    have hBimage : planeSlitMap '' planeSlitBoundary = {z : ℝ × ℝ | z.2 = 0} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        cases y with
        | inl p => simpa [planeSlitMap, planeSlitBoundary, planeSlitBankCoord] using hy
        | inr p => simpa [planeSlitMap, planeSlitBoundary, planeSlitBankCoord] using hy
      · intro hz
        have hz0 : z.2 = 0 := hz
        refine ⟨Sum.inl ⟨z, le_of_eq hz0.symm⟩, ?_, rfl⟩
        simp [planeSlitBoundary, planeSlitBankCoord, hz0]
    intro y hy
    change y ∈ planeSlitMap ⁻¹' (planeSlitMap '' planeSlitBoundary) at hy
    rw [hBimage] at hy
    cases y with
    | inl p => simpa [planeSlitMap, planeSlitBoundary, planeSlitBankCoord] using hy
    | inr p => simpa [planeSlitMap, planeSlitBoundary, planeSlitBankCoord] using hy
  injOn_compl_B := by
    have hB_inl (p : ↥SlitUpperHalfPlane) :
        (Sum.inl p : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) ∈ planeSlitBoundary ↔
          p.val.2 = 0 := by
      simp [planeSlitBoundary, planeSlitBankCoord]
    have hB_inr (p : ↥SlitLowerHalfPlane) :
        (Sum.inr p : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) ∈ planeSlitBoundary ↔
          p.val.2 = 0 := by
      simp [planeSlitBoundary, planeSlitBankCoord]
    intro y₁ hy₁ y₂ hy₂ hq
    cases y₁ with
    | inl p₁ =>
        cases y₂ with
        | inl p₂ =>
            have hval : p₁.val = p₂.val := hq
            exact congrArg Sum.inl (Subtype.ext hval)
        | inr p₂ =>
            have hval : p₁.val = p₂.val := hq
            have hzero : p₁.val.2 = 0 :=
              le_antisymm (hval ▸ p₂.property) p₁.property
            exact absurd ((hB_inl p₁).mpr hzero) hy₁
    | inr p₁ =>
        cases y₂ with
        | inl p₂ =>
            have hval : p₁.val = p₂.val := hq
            have hzero : p₁.val.2 = 0 :=
              le_antisymm p₁.property (hval ▸ p₂.property)
            exact absurd ((hB_inr p₁).mpr hzero) hy₁
        | inr p₂ =>
            have hval : p₁.val = p₂.val := hq
            exact congrArg Sum.inr (Subtype.ext hval)

@[simp]
lemma planeSlitGluing_q_inl (p : ↥SlitUpperHalfPlane) :
    planeSlitGluing.q (Sum.inl p) = p.val := rfl

@[simp]
lemma planeSlitGluing_q_inr (p : ↥SlitLowerHalfPlane) :
    planeSlitGluing.q (Sum.inr p) = p.val := rfl

@[simp]
lemma planeSlitGluing_mem_B_inl (p : ↥SlitUpperHalfPlane) :
    (Sum.inl p : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) ∈ planeSlitGluing.B ↔
      p.val.2 = 0 := Iff.rfl

@[simp]
lemma planeSlitGluing_mem_B_inr (p : ↥SlitLowerHalfPlane) :
    (Sum.inr p : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) ∈ planeSlitGluing.B ↔
      p.val.2 = 0 := Iff.rfl

/-- The closed half-plane used as ambient space for the local boundary slit model. -/
abbrev SlitHalfPlane : Set (ℝ × ℝ) := {p | 0 ≤ p.2}

/-- The closed left half-plane inside the boundary slit model. -/
abbrev SlitLeftHalfPlane : Set ↥SlitHalfPlane := {p | p.val.1 ≤ 0}

/-- The closed right half-plane inside the boundary slit model. -/
abbrev SlitRightHalfPlane : Set ↥SlitHalfPlane := {p | 0 ≤ p.val.1}

private def halfPlaneSlitMap :
    (↥SlitLeftHalfPlane ⊕ ↥SlitRightHalfPlane) → ↥SlitHalfPlane :=
  Sum.elim (Subtype.val : ↥SlitLeftHalfPlane → ↥SlitHalfPlane)
    (Subtype.val : ↥SlitRightHalfPlane → ↥SlitHalfPlane)

private def halfPlaneSlitRayCoord : (↥SlitLeftHalfPlane ⊕ ↥SlitRightHalfPlane) → ℝ :=
  Sum.elim (fun p : ↥SlitLeftHalfPlane => p.val.val.1)
    (fun p : ↥SlitRightHalfPlane => p.val.val.1)

private def halfPlaneSlitBoundary : Set (↥SlitLeftHalfPlane ⊕ ↥SlitRightHalfPlane) :=
  halfPlaneSlitRayCoord ⁻¹' {0}

/-- **Local slit model at the boundary endpoint of the ray.** The closed half-plane
`{y ≥ 0} ⊂ ℝ²` cut along the positive `y`-axis from the boundary point `0` to infinity is modelled
by the disjoint union of its closed left and right half-planes; the gluing map is inclusion on
both copies. The cut boundary `B` consists of the two copies of the positive `y`-axis. -/
def halfPlaneSlitGluing :
    CutGluing ↥SlitHalfPlane (↥SlitLeftHalfPlane ⊕ ↥SlitRightHalfPlane) where
  q := ⟨halfPlaneSlitMap,
    continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩⟩
  isQuotientMap_q := by
    refine isQuotientMap_sumElim_subtypeVal ?_ ?_ ?_
    · exact isClosed_le (continuous_fst.comp continuous_subtypeVal) continuous_const
    · exact isClosed_le continuous_const (continuous_fst.comp continuous_subtypeVal)
    · intro p
      by_cases hp : p.val.1 ≤ 0
      · exact Or.inl hp
      · exact Or.inr (le_of_lt (not_le.mp hp))
  B := halfPlaneSlitBoundary
  isClosed_B := by
    have hcont : Continuous halfPlaneSlitRayCoord := by
      refine continuous_sumElim.mpr ⟨?_, ?_⟩
      · exact continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
      · exact continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact isClosed_singleton.preimage hcont
  preimage_image_B_subset := by
    have hBimage : halfPlaneSlitMap '' halfPlaneSlitBoundary =
        {z : ↥SlitHalfPlane | z.val.1 = 0} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        cases y with
        | inl p =>
            simpa [halfPlaneSlitMap, halfPlaneSlitBoundary, halfPlaneSlitRayCoord] using hy
        | inr p =>
            simpa [halfPlaneSlitMap, halfPlaneSlitBoundary, halfPlaneSlitRayCoord] using hy
      · intro hz
        have hz0 : z.val.1 = 0 := hz
        refine ⟨Sum.inl ⟨z, le_of_eq hz0⟩, ?_, rfl⟩
        simp [halfPlaneSlitBoundary, halfPlaneSlitRayCoord, hz0]
    intro y hy
    change y ∈ halfPlaneSlitMap ⁻¹' (halfPlaneSlitMap '' halfPlaneSlitBoundary) at hy
    rw [hBimage] at hy
    cases y with
    | inl p =>
        simpa [halfPlaneSlitMap, halfPlaneSlitBoundary, halfPlaneSlitRayCoord] using hy
    | inr p =>
        simpa [halfPlaneSlitMap, halfPlaneSlitBoundary, halfPlaneSlitRayCoord] using hy
  injOn_compl_B := by
    have hB_inl (p : ↥SlitLeftHalfPlane) :
        (Sum.inl p : ↥SlitLeftHalfPlane ⊕ ↥SlitRightHalfPlane) ∈ halfPlaneSlitBoundary ↔
          p.val.val.1 = 0 := by
      simp [halfPlaneSlitBoundary, halfPlaneSlitRayCoord]
    have hB_inr (p : ↥SlitRightHalfPlane) :
        (Sum.inr p : ↥SlitLeftHalfPlane ⊕ ↥SlitRightHalfPlane) ∈ halfPlaneSlitBoundary ↔
          p.val.val.1 = 0 := by
      simp [halfPlaneSlitBoundary, halfPlaneSlitRayCoord]
    intro y₁ hy₁ y₂ hy₂ hq
    cases y₁ with
    | inl p₁ =>
        cases y₂ with
        | inl p₂ =>
            have hval : p₁.val = p₂.val := hq
            exact congrArg Sum.inl (Subtype.ext hval)
        | inr p₂ =>
            have hval : p₁.val = p₂.val := hq
            have hne₁ : p₁.val.val.1 ≠ 0 := fun hzero => hy₁ ((hB_inl p₁).mpr hzero)
            have hne₂ : p₂.val.val.1 ≠ 0 := fun hzero => hy₂ ((hB_inr p₂).mpr hzero)
            have hlt₁ : p₁.val.val.1 < 0 := lt_of_le_of_ne p₁.property hne₁
            have hgt₂ : 0 < p₂.val.val.1 := lt_of_le_of_ne p₂.property (Ne.symm hne₂)
            have hsame : p₁.val.val.1 = p₂.val.val.1 := congrArg (fun z : ↥SlitHalfPlane =>
              z.val.1) hval
            linarith
    | inr p₁ =>
        cases y₂ with
        | inl p₂ =>
            have hval : p₁.val = p₂.val := hq
            have hne₁ : p₁.val.val.1 ≠ 0 := fun hzero => hy₁ ((hB_inr p₁).mpr hzero)
            have hne₂ : p₂.val.val.1 ≠ 0 := fun hzero => hy₂ ((hB_inl p₂).mpr hzero)
            have hgt₁ : 0 < p₁.val.val.1 := lt_of_le_of_ne p₁.property (Ne.symm hne₁)
            have hlt₂ : p₂.val.val.1 < 0 := lt_of_le_of_ne p₂.property hne₂
            have hsame : p₁.val.val.1 = p₂.val.val.1 := congrArg (fun z : ↥SlitHalfPlane =>
              z.val.1) hval
            linarith
        | inr p₂ =>
            have hval : p₁.val = p₂.val := hq
            exact congrArg Sum.inr (Subtype.ext hval)

end LocalModels

end TauCeti
