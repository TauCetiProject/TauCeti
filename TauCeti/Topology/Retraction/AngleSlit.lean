/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CylinderSlitRay

/-!
# General global slit gluing from a circle-valued angle map

The local slit models `TauCeti.planeSlitGluing` and `TauCeti.halfPlaneSlitGluing` describe the
cut topology near a point of the slit. This file carries out the global gluing along a proper
embedded ray in a general space `X` by replacing chart-by-chart gluing with a single global
continuous **angle map** `θ : X → S¹ = AddCircle (2π)`:

* the slit locus is the fibre `θ ⁻¹' {0}` (for a proper embedded ray from a boundary point, this
  fibre is the ray, and the boundary loop passes through the base point `0` only at its start);
* the cut space is the closed subspace
  `angleCutSpace X θ = {(x, t) ∈ X × I : θ x = slitCircleMap t}` of `X × I` — the graph of the
  multivalued argument of `θ`, where `slitCircleMap : I → S¹` wraps `[0, 1]` onto the circle;
* the gluing map `q : AngleCut X θ → X` is projection onto the first factor. Since `I` is compact,
  `q` is a closed surjective map, hence a quotient map, with two points over the slit locus and one
  point elsewhere: this is exactly the slit topology (near an interior slit point the space is
  locally `planeSlitGluing`, near the boundary endpoint it is locally `halfPlaneSlitGluing`).
* the cut boundary is `B = q ⁻¹' (θ ⁻¹' {0} ∪ boundary)`, and the cut-open boundary coordinate
  `theta : B → I` is simply the interval coordinate `t`. When a boundary loop `γ : C(I, boundary)`
  satisfies `θ ∘ γ = slitCircleMap`, the boundary data `AngleSlitData.boundaryData` of
  `TauCeti.BoundaryCoordinateData` is assembled, giving an `IntervalRaySlitModel` and hence, when
  the cut space is normal, a retraction of `X` onto the boundary.

The only geometric input left beyond the boundary loop is the angle map `θ` (equivalently an
unwrapped angle / cut function); the quotient, fibre, boundary-coordinate and compatibility
properties are all proved here unconditionally. The infinite cylinder model of
`TauCeti/CylinderSlit.lean` is the special case `X = S¹ × [0, ∞)`, `θ = projection` to `S¹`,
`γ = cylinderSlitGamma`; the cylinder cut space is shown to be homeomorphic to the strip
`SlitStrip = I × [0, ∞)`.

## Main results

* `TauCeti.angleCutGluing`: the global `TauCeti.CutGluing` of `X` along the slit locus of `θ`.
* `TauCeti.angleCutTheta`: the cut-open boundary coordinate `B → I`.
* `TauCeti.AngleSlitData`: the angle map together with a compatible boundary loop.
* `TauCeti.AngleSlitData.boundaryData`: the assembled `TauCeti.BoundaryCoordinateData`.
* `TauCeti.AngleSlitData.intervalRaySlitModel`: the assembled `TauCeti.IntervalRaySlitModel`.
* `TauCeti.AngleSlitData.exists_retraction`: the retraction `X → boundary` fixing the boundary.
* `TauCeti.AngleSlitData.ofBoundaryParametrization`: build a datum from an angle map extending a
  `TauCeti.BoundaryParametrization`.
* `TauCeti.AngleSlitData.IsSlitRay`: the exact compatibility between the angle map and a simple
  proper ray (finite range equal to the zero fibre); such a ray meets the boundary only at its
  base point.
* `TauCeti.AngleSlitData.ofRetraction`: conversely, a retraction onto a parametrized boundary loop
  produces an angle slit datum, so for a parametrized boundary loop the angle-map bridge and the
  boundary retraction are equivalent.
* `TauCeti.cylinderCutStripHomeomorph`: the cylinder cut space is the strip model `I × [0, ∞)`.
-/

public section

noncomputable section

open Set Topology
open scoped OnePoint unitInterval

namespace TauCeti

/-! ### The wrapping map `I → S¹` -/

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

/-! ### The angle cut space -/

/-- The set of points where the angle map vanishes together with the boundary set `bd`: the image
of the cut boundary under the gluing map. -/
@[expose]
def angleCutLocus (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) (bd : Set X) : Set X :=
  θ ⁻¹' ({0} : Set (AddCircle (2 * Real.pi))) ∪ bd

/-- The angle cut space of `X` along the slit locus `θ ⁻¹' {0}`: the closed subspace of `X × I`
of pairs `(x, t)` with `θ x = slitCircleMap t`. -/
@[expose]
def angleCutSpace (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) : Set (X × I) :=
  {y | θ y.1 = slitCircleMap y.2}

lemma mem_angleCutSpace {X : Type*} [TopologicalSpace X]
    {θ : C(X, AddCircle (2 * Real.pi))} {y : X × I} :
    y ∈ angleCutSpace X θ ↔ θ y.1 = slitCircleMap y.2 := Iff.rfl

/-- The angle cut space is closed in `X × I`. -/
theorem isClosed_angleCutSpace (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) : IsClosed (angleCutSpace X θ) := by
  have hcont : Continuous fun y : X × I => θ y.1 - slitCircleMap y.2 :=
    (θ.continuous.comp continuous_fst).sub (slitCircleMap.continuous.comp continuous_snd)
  have hset : angleCutSpace X θ = (fun y : X × I => θ y.1 - slitCircleMap y.2) ⁻¹' {0} := by
    ext y
    simp [angleCutSpace, sub_eq_zero]
  rw [hset]
  exact isClosed_singleton.preimage hcont

/-- The angle cut space of `X` along a circle-valued map `θ`, as a type. -/
abbrev AngleCut (X : Type*) [TopologicalSpace X] (θ : C(X, AddCircle (2 * Real.pi))) : Type _ :=
  {y : X × I // y ∈ angleCutSpace X θ}

/-- The gluing map of the angle cut space back to `X`: projection onto the first factor. -/
@[expose]
def angleCutMap (X : Type*) [TopologicalSpace X] (θ : C(X, AddCircle (2 * Real.pi))) :
    C(AngleCut X θ, X) where
  toFun y := (y : X × I).1
  continuous_toFun := continuous_fst.comp continuous_subtypeVal

@[simp]
lemma angleCutMap_apply (X : Type*) [TopologicalSpace X] (θ : C(X, AddCircle (2 * Real.pi)))
    (y : AngleCut X θ) : angleCutMap X θ y = (y : X × I).1 := rfl

/-- The gluing map of the angle cut space is surjective: every `x : X` has a lift to a pair
`(x, t)` with `slitCircleMap t = θ x`. -/
theorem angleCutMap_surjective (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) : Function.Surjective (angleCutMap X θ) := by
  intro x
  obtain ⟨t, ht⟩ := slitCircleMap_surjective (θ x)
  exact ⟨⟨(x, t), ht.symm⟩, rfl⟩

/-- The gluing map of the angle cut space is a quotient map: `q` is continuous and surjective, and
it is closed because `I` is compact and the cut space is closed in `X × I`. -/
theorem angleCutMap_isQuotientMap (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) : IsQuotientMap (angleCutMap X θ) := by
  have hsurj : Function.Surjective (angleCutMap X θ) := angleCutMap_surjective X θ
  have hclosed : IsClosedMap (angleCutMap X θ) := by
    have hval : IsClosedMap (Subtype.val : AngleCut X θ → X × I) :=
      (isClosed_angleCutSpace X θ).isClosedMap_subtypeVal
    have hfst : IsClosedMap (Prod.fst : X × I → X) := isClosedMap_fst_of_compactSpace
    change IsClosedMap (fun y : AngleCut X θ => (y : X × I).1)
    simpa only [Function.comp_def] using hfst.comp hval
  exact hclosed.isQuotientMap (angleCutMap X θ).continuous hsurj

/-- The angle cut space is normal whenever `X × I` is normal. -/
instance angleCut_normalSpace (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) [NormalSpace (X × I)] :
    NormalSpace (AngleCut X θ) :=
  (isClosed_angleCutSpace X θ).isClosedEmbedding_subtypeVal.normalSpace

/-! ### The global slit gluing -/

/-- **Global slit gluing from an angle map.** The cut space `AngleCut X θ` with the projection
`q : AngleCut X θ → X` and cut boundary `B = q ⁻¹' (θ ⁻¹' {0} ∪ bd)` is a `CutGluing`: `q` is a
quotient map, `B` is closed, no fibre meets both `B` and its complement, and `q` is injective off
`B`. -/
@[expose]
def angleCutGluing (X : Type*) [TopologicalSpace X] (θ : C(X, AddCircle (2 * Real.pi)))
    (bd : Set X) (hbd : IsClosed bd) : CutGluing X (AngleCut X θ) where
  q := angleCutMap X θ
  isQuotientMap_q := angleCutMap_isQuotientMap X θ
  B := (angleCutMap X θ) ⁻¹' (angleCutLocus X θ bd)
  isClosed_B := by
    have hθ0 : IsClosed (θ ⁻¹' ({0} : Set (AddCircle (2 * Real.pi)))) :=
      isClosed_singleton.preimage θ.continuous
    exact (hθ0.union hbd).preimage (angleCutMap X θ).continuous
  preimage_image_B_subset := by
    have hsurj := angleCutMap_surjective X θ
    have hqB : (angleCutMap X θ) '' ((angleCutMap X θ) ⁻¹' (angleCutLocus X θ bd)) =
        angleCutLocus X θ bd :=
      Set.image_preimage_eq _ hsurj
    intro y hy
    change (angleCutMap X θ) y ∈ (angleCutMap X θ) '' ((angleCutMap X θ) ⁻¹'
      (angleCutLocus X θ bd)) at hy
    rw [hqB] at hy
    exact hy
  injOn_compl_B := by
    intro y₁ hy₁ y₂ _hy₂ hq
    have hq' : (y₁ : X × I).1 = (y₂ : X × I).1 := hq
    have hS₁ : (y₁ : X × I).1 ∉ angleCutLocus X θ bd := hy₁
    have hθz : θ (y₁ : X × I).1 ≠ 0 := by
      intro h
      exact hS₁ (Or.inl h)
    have hmem₁ : θ (y₁ : X × I).1 = slitCircleMap (y₁ : X × I).2 := y₁.property
    have hmem₂ : θ (y₂ : X × I).1 = slitCircleMap (y₂ : X × I).2 := y₂.property
    have h1 : slitCircleMap (y₁ : X × I).2 ≠ 0 := by
      rw [← hmem₁]
      exact hθz
    have h2 : slitCircleMap (y₂ : X × I).2 ≠ 0 := by
      rw [← hmem₂, ← hq']
      exact hθz
    have hEq : slitCircleMap (y₁ : X × I).2 = slitCircleMap (y₂ : X × I).2 := by
      rw [← hmem₁, ← hmem₂, hq']
    have ht : (y₁ : X × I).2 = (y₂ : X × I).2 :=
      slitCircleMap_injOn_nonzero h1 h2 hEq
    exact Subtype.ext (Prod.ext hq' ht)

/-! ### Boundary coordinates and the boundary loop -/

/-- The cut-open boundary coordinate of the angle slit model: the interval coordinate `t` on the
cut boundary `B`. -/
@[expose]
def angleCutTheta (X : Type*) [TopologicalSpace X] (θ : C(X, AddCircle (2 * Real.pi)))
    (bd : Set X) (hbd : IsClosed bd) : C((angleCutGluing X θ bd hbd).B, I) where
  toFun b := (b.val.val).2
  continuous_toFun := continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)

@[simp]
lemma angleCutTheta_apply (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) (bd : Set X) (hbd : IsClosed bd)
    (b : (angleCutGluing X θ bd hbd).B) : angleCutTheta X θ bd hbd b = (b.val.val).2 := rfl

/-- A boundary point whose angle equals the wrapping coordinate of `t` is the image of `γ t`,
provided `γ` is a surjective loop with `θ ∘ γ = slitCircleMap`. -/
private lemma angleCut_gamma_eq_of_angle_eq {X : Type*} [TopologicalSpace X]
    {θ : C(X, AddCircle (2 * Real.pi))} {bd : Set X} {γ : C(I, bd)}
    (hγloop : γ 0 = γ 1) (hγsurj : Function.Surjective γ)
    (hγθ : ∀ t : I, θ (γ t : X) = slitCircleMap t)
    {z : X} {t : I} (hθz : θ z = slitCircleMap t) (hz : z ∈ bd) :
    (γ t : X) = z := by
  obtain ⟨u, hu⟩ := hγsurj ⟨z, hz⟩
  have hz' : z = (γ u : X) := (congrArg Subtype.val hu).symm
  have hEq : slitCircleMap t = slitCircleMap u := by
    rw [← hθz, hz', hγθ u]
  rw [hz']
  by_cases hzero : slitCircleMap t = 0
  · have hu0 : slitCircleMap u = 0 := by rw [← hEq]; exact hzero
    have htu : γ t = γ u := by
      rcases slitCircleMap_eq_zero_iff.mp hzero with h | h
      · rcases slitCircleMap_eq_zero_iff.mp hu0 with h' | h'
        · have ht : t = 0 := Subtype.ext h
          have hu : u = 0 := Subtype.ext h'
          rw [ht, hu]
        · have ht : t = 0 := Subtype.ext h
          have hu : u = 1 := Subtype.ext h'
          rw [ht, hu, hγloop]
      · rcases slitCircleMap_eq_zero_iff.mp hu0 with h' | h'
        · have ht : t = 1 := Subtype.ext h
          have hu : u = 0 := Subtype.ext h'
          rw [ht, hu, hγloop]
        · have ht : t = 1 := Subtype.ext h
          have hu : u = 1 := Subtype.ext h'
          rw [ht, hu]
    exact congrArg Subtype.val htu
  · have hu0 : slitCircleMap u ≠ 0 := by rw [← hEq]; exact hzero
    have htu : t = u := slitCircleMap_injOn_nonzero hzero hu0 hEq
    rw [htu]

/-- If the wrapping coordinate of `t` is zero, then `γ t` is the base point `γ 0`. -/
private lemma angleCut_gamma_eq_base_of_circle_eq_zero {X : Type*} [TopologicalSpace X]
    {bd : Set X} {γ : C(I, bd)} (hγloop : γ 0 = γ 1) {t : I}
    (ht : slitCircleMap t = 0) : γ t = γ 0 := by
  rcases slitCircleMap_eq_zero_iff.mp ht with h | h
  · have ht' : t = 0 := Subtype.ext h
    rw [ht']
  · have ht' : t = 1 := Subtype.ext h
    rw [ht', hγloop]

/-! ### Boundary parametrizations and the boundary angle -/

/-- A boundary loop parametrization `γ : I → bd` is a quotient map from the compact interval onto
the boundary, for instance when it is injective on `[0, 1)`; compactness and Hausdorffness give
the quotient property. -/
theorem boundaryParam_isQuotientMap {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X}
    (P : BoundaryParametrization X bd) : IsQuotientMap (P.gamma : I → bd) := by
  have hproper : IsProperMap (P.gamma : I → bd) := P.gamma.continuous.isProperMap
  exact hproper.isClosedMap.isQuotientMap P.gamma.continuous P.surjective

/-- The wrapping map `slitCircleMap` factors through a boundary loop that is injective on
`[0, 1)` and closed. -/
theorem boundaryParam_factorsThrough {X : Type*} [TopologicalSpace X] {bd : Set X}
    (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t) :
    Function.FactorsThrough (fun t : I => slitCircleMap t) (fun t : I => P.gamma t) := by
  have hloop : P.gamma 0 = P.gamma 1 := Subtype.ext P.gamma_zero_eq_one
  intro s t hst
  by_cases hs : (s : ℝ) < 1
  · by_cases ht : (t : ℝ) < 1
    · rw [hinj s t hs ht hst]
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
      have hs0 : s = 0 := by
        have h0 : P.gamma s = P.gamma (0 : I) := hst.trans (by rw [ht1]; exact hloop.symm)
        exact hinj s 0 hs (by norm_num) h0
      rw [hs0, ht1]
      change slitCircleMap (0 : I) = slitCircleMap (1 : I)
      rw [slitCircleMap_zero, slitCircleMap_one]
  · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (le_of_not_gt hs))
    by_cases ht : (t : ℝ) < 1
    · have ht0 : t = 0 := by
        have h0 : P.gamma t = P.gamma (0 : I) :=
          hst.symm.trans (by rw [hs1]; exact hloop.symm)
        exact hinj t 0 ht (by norm_num) h0
      rw [hs1, ht0]
      change slitCircleMap (1 : I) = slitCircleMap (0 : I)
      rw [slitCircleMap_zero, slitCircleMap_one]
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
      rw [hs1, ht1]

/-- The boundary angle of a parametrized boundary loop: the continuous map `bd → S¹` whose
composition with `γ` is the wrapping map `slitCircleMap`. It exists because `γ` is a quotient map
from the compact interval and `slitCircleMap` is constant on its fibres. -/
@[expose]
def boundaryAngle {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X}
    (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t) :
    C(bd, AddCircle (2 * Real.pi)) :=
  (boundaryParam_isQuotientMap P).lift slitCircleMap (boundaryParam_factorsThrough P hinj)

/-- The boundary angle composed with the boundary loop is the wrapping map. -/
theorem boundaryAngle_comp_gamma {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X}
    (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t) :
    (boundaryAngle P hinj).comp P.gamma = slitCircleMap :=
  (boundaryParam_isQuotientMap P).lift_comp slitCircleMap (boundaryParam_factorsThrough P hinj)

/-- The angle slit gluing together with a compatible boundary loop: the boundary loop
`γ : C(I, boundary)` is surjective, closed (`γ 0 = γ 1`), and `θ ∘ γ = slitCircleMap`. -/
structure AngleSlitData (X : Type*) [TopologicalSpace X] where
  /-- The original boundary set. -/
  boundary : Set X
  /-- The boundary is closed. -/
  isClosed_boundary : IsClosed boundary
  /-- The global angle map to the circle. -/
  angle : C(X, AddCircle (2 * Real.pi))
  /-- The boundary loop. -/
  gamma : C(I, boundary)
  /-- The loop is closed. -/
  gamma_loop : gamma 0 = gamma 1
  /-- The loop covers the boundary. -/
  gamma_surjective : Function.Surjective gamma
  /-- The angle map restricted to the boundary is the wrapping map. -/
  angle_gamma : ∀ t : I, angle (gamma t : X) = slitCircleMap t

namespace AngleSlitData

/-- Build an angle slit datum from a continuous angle map that extends a boundary
parametrization, i.e. satisfies `θ ∘ γ = slitCircleMap`. -/
def ofBoundaryParametrization {X : Type*} [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) {bd : Set X} (hbd : IsClosed bd)
    (P : BoundaryParametrization X bd)
    (hθ : ∀ t : I, θ (P.gamma t : X) = slitCircleMap t) : AngleSlitData X where
  boundary := bd
  isClosed_boundary := hbd
  angle := θ
  gamma := P.gamma
  gamma_loop := Subtype.ext P.gamma_zero_eq_one
  gamma_surjective := P.surjective
  angle_gamma := hθ

variable {X : Type*} [TopologicalSpace X] (D : AngleSlitData X)

/-- The cut gluing of an angle slit datum. -/
abbrev gluing : CutGluing X (AngleCut X D.angle) :=
  angleCutGluing X D.angle D.boundary D.isClosed_boundary

/-- The cut-open boundary coordinate of an angle slit datum. -/
abbrev theta : C(D.gluing.B, I) :=
  angleCutTheta X D.angle D.boundary D.isClosed_boundary

/-- The cut locus of an angle slit datum: the slit fibre `θ ⁻¹' {0}` together with `∂Z`. -/
abbrev locus : Set X := angleCutLocus X D.angle D.boundary

/-- The base point of the boundary loop on the boundary. -/
abbrev basePoint : X := (D.gamma 0 : X)

/-- The base point lies on the boundary. -/
theorem basePoint_mem : D.basePoint ∈ D.boundary := (D.gamma 0).property

/-- The boundary loop has equal endpoints as a loop in `X`. -/
theorem gamma_zero_eq_gamma_one : (D.gamma 0 : X) = (D.gamma 1 : X) :=
  congrArg Subtype.val D.gamma_loop

/-- A simple proper ray from the base point is a **slit ray** of `D` if its finite part is exactly
the zero fibre of the angle map. This is the exact geometric compatibility between the angle map
and the ray along which the surface is cut. -/
def IsSlitRay (ray : Path (D.basePoint : OnePoint X) ∞) : Prop :=
  Function.Injective ray ∧
    ∀ x : X, D.angle x = 0 ↔ ∃ t : I, (t : ℝ) < 1 ∧ (ray t : OnePoint X) = (↑x : OnePoint X)

/-- The finite part of a slit ray lies in the zero fibre of the angle map. -/
theorem IsSlitRay.angle_eq_zero {ray : Path (D.basePoint : OnePoint X) ∞} (h : D.IsSlitRay ray)
    {t : I} (ht : (t : ℝ) < 1) {x : X} (hx : (ray t : OnePoint X) = (↑x : OnePoint X)) :
    D.angle x = 0 :=
  (h.2 x).mpr ⟨t, ht, hx⟩

/-- A slit ray meets the boundary only at its base point. -/
theorem IsSlitRay.mem_boundary_iff {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) {t : I} (ht : (t : ℝ) < 1) {x : X}
    (hx : (ray t : OnePoint X) = (↑x : OnePoint X)) :
    x ∈ D.boundary ↔ x = D.basePoint := by
  constructor
  · intro hxbd
    obtain ⟨u, hu⟩ := D.gamma_surjective ⟨x, hxbd⟩
    have hxu : x = (D.gamma u : X) := (congrArg Subtype.val hu).symm
    have hzero : slitCircleMap u = 0 := by
      rw [← D.angle_gamma u, ← hxu]
      exact IsSlitRay.angle_eq_zero D h ht hx
    rcases slitCircleMap_eq_zero_iff.mp hzero with hu0 | hu1
    · have hu' : u = 0 := Subtype.ext hu0
      rw [hxu, hu']
    · have hu' : u = 1 := Subtype.ext hu1
      rw [hxu, hu']
      exact D.gamma_zero_eq_gamma_one.symm
  · rintro rfl
    exact D.basePoint_mem

/-- The compatibility on the boundary part of the cut boundary: over the boundary the interval
coordinate `theta` parametrizes the boundary by `γ`. -/
theorem compatible_boundary_apply {z : X} {t : I} (hθz : D.angle z = slitCircleMap t)
    (hz : z ∈ D.boundary) : (D.gamma t : X) = z :=
  angleCut_gamma_eq_of_angle_eq D.gamma_loop D.gamma_surjective D.angle_gamma hθz hz

/-- The assembled boundary-coordinate data of an angle slit datum. -/
@[expose]
def boundaryData : BoundaryCoordinateData D.gluing I where
  boundary := D.boundary
  gamma := D.gamma
  theta := D.theta
  image_boundary := by
    have hsurj := angleCutMap_surjective X D.angle
    have hset : ((angleCutMap X D.angle) ⁻¹' D.locus) ∩
        (angleCutMap X D.angle) ⁻¹' D.boundary = (angleCutMap X D.angle) ⁻¹' D.boundary := by
      ext y
      constructor
      · rintro ⟨-, h2⟩
        exact h2
      · intro h2
        exact ⟨Or.inr h2, h2⟩
    change (angleCutMap X D.angle) '' (((angleCutMap X D.angle) ⁻¹' D.locus) ∩
      (angleCutMap X D.angle) ⁻¹' D.boundary) = D.boundary
    rw [hset]
    exact Set.image_preimage_eq D.boundary hsurj
  compatible_boundary := by
    rintro ⟨⟨⟨z, t⟩, hmem⟩, hbB⟩ hb
    change (D.gamma t : X) = z
    exact D.compatible_boundary_apply hmem hb
  factorsThrough_q := by
    rintro ⟨⟨⟨z₁, t₁⟩, hm₁⟩, hb₁⟩ ⟨⟨⟨z₂, t₂⟩, hm₂⟩, hb₂⟩ hq
    have hz : z₁ = z₂ := hq
    subst hz
    apply Subtype.ext
    change (D.gamma t₁ : X) = (D.gamma t₂ : X)
    by_cases hbd : z₁ ∈ D.boundary
    · rw [D.compatible_boundary_apply hm₁ hbd, D.compatible_boundary_apply hm₂ hbd]
    · have hzS : z₁ ∈ D.locus := hb₁
      have hθ0 : D.angle z₁ = 0 := by
        rcases hzS with h | h
        · exact h
        · exact absurd h hbd
      have h1 : slitCircleMap t₁ = 0 := by rw [← hm₁, hθ0]
      have h2 : slitCircleMap t₂ = 0 := by rw [← hm₂, hθ0]
      rw [angleCut_gamma_eq_base_of_circle_eq_zero D.gamma_loop h1,
        angleCut_gamma_eq_base_of_circle_eq_zero D.gamma_loop h2]

@[simp]
lemma boundaryData_boundary : D.boundaryData.boundary = D.boundary := rfl

@[simp]
lemma boundaryData_gamma : D.boundaryData.gamma = D.gamma := rfl

@[simp]
lemma boundaryData_theta : D.boundaryData.theta = D.theta := rfl

/-- The assembled `CutOpenData` of an angle slit datum. -/
def cutOpenData : CutOpenData X (AngleCut X D.angle) I :=
  D.gluing.toCutOpenData D.boundaryData

/-- **The interval ray-slit model of an angle slit datum**, for any simple proper ray starting at
the base point `γ 0` of the boundary loop. -/
def intervalRaySlitModel (ray : Path (D.basePoint : OnePoint X) ∞)
    (hray : Function.Injective ray) : IntervalRaySlitModel X (AngleCut X D.angle) :=
  D.gluing.toIntervalRaySlitModel D.boundaryData D.basePoint D.basePoint_mem
    D.gamma_zero_eq_gamma_one ray hray

/-- The interval ray-slit model of an angle slit datum along one of its slit rays. -/
def IsSlitRay.intervalRaySlitModel {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) : IntervalRaySlitModel X (AngleCut X D.angle) :=
  D.intervalRaySlitModel ray h.1

/-- **Retraction of an angle slit datum onto its boundary**, assuming the angle cut space is
normal. -/
theorem exists_retraction [NormalSpace (AngleCut X D.angle)] :
    ∃ r : C(X, D.boundary), ∀ x : D.boundary, r x = x :=
  D.gluing.exists_retraction D.boundaryData

/-- **Retraction of an angle slit datum onto its boundary**, assuming `X × I` is normal (for
instance when `X` is a subspace of a metrizable space, e.g. a surface). -/
theorem exists_retraction_of_normalSpace_prod [NormalSpace (X × I)] :
    ∃ r : C(X, D.boundary), ∀ x : D.boundary, r x = x :=
  D.exists_retraction

/-- **A retraction onto a parametrized boundary loop gives an angle slit datum.** The angle map is
the boundary angle composed with the retraction. Together with
`AngleSlitData.exists_retraction`, this shows that for a parametrized boundary loop the angle-map
bridge is equivalent to the boundary retraction itself. -/
def ofRetraction {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X} (hbd : IsClosed bd)
    (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t)
    (r : C(X, bd)) (hr : ∀ x : bd, r x = x) : AngleSlitData X where
  boundary := bd
  isClosed_boundary := hbd
  angle := (boundaryAngle P hinj).comp r
  gamma := P.gamma
  gamma_loop := Subtype.ext P.gamma_zero_eq_one
  gamma_surjective := P.surjective
  angle_gamma := by
    intro t
    change boundaryAngle P hinj (r (P.gamma t)) = slitCircleMap t
    rw [hr (P.gamma t)]
    exact DFunLike.congr_fun (boundaryAngle_comp_gamma P hinj) t

/-- Existence of a retraction onto a parametrized boundary loop yields an angle slit datum with
that boundary set. -/
theorem exists_angleSlitData_of_retraction {X : Type*} [TopologicalSpace X] [T2Space X]
    {bd : Set X} (hbd : IsClosed bd) (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t)
    (h : ∃ r : C(X, bd), ∀ x : bd, r x = x) :
    ∃ D : AngleSlitData X, D.boundary = bd := by
  obtain ⟨r, hr⟩ := h
  exact ⟨ofRetraction hbd P hinj r hr, rfl⟩

end AngleSlitData

/-! ### The infinite cylinder as an angle slit datum -/

/-- The angle map of the infinite cylinder: projection onto the circle factor. -/
@[expose]
def cylinderAngleMap : C(SlitCylinder, AddCircle (2 * Real.pi)) where
  toFun z := z.1
  continuous_toFun := continuous_fst

@[simp]
lemma cylinderAngleMap_apply (z : SlitCylinder) : cylinderAngleMap z = z.1 := rfl

/-- The cylinder boundary loop is compatible with the cylinder angle map. -/
theorem cylinderAngleMap_gamma (t : I) :
    cylinderAngleMap (cylinderSlitGamma t : SlitCylinder) = slitCircleMap t := by
  rw [cylinderSlitGamma_coe]
  rfl

/-- The cylinder boundary loop is surjective. -/
theorem cylinderSlitGamma_surjective : Function.Surjective cylinderSlitGamma := by
  intro x
  have hx : (x : SlitCylinder).2.val = 0 := x.property
  obtain ⟨t, ht⟩ := slitCircleMap_surjective (x : SlitCylinder).1
  refine ⟨t, ?_⟩
  apply Subtype.ext
  rw [cylinderSlitGamma_coe]
  apply Prod.ext
  · exact ht
  · exact Subtype.ext hx.symm

/-- The infinite cylinder cut along its proper ray as an `AngleSlitData`: the angle map is the
projection to `S¹`, and the boundary loop is `cylinderSlitGamma`. -/
abbrev cylinderSlitData : AngleSlitData SlitCylinder where
  boundary := cylinderOrigBoundary
  isClosed_boundary := by
    have hcont : Continuous fun z : SlitCylinder => (z.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have hset : cylinderOrigBoundary = (fun z : SlitCylinder => (z.2 : ℝ)) ⁻¹' {0} := by
      ext z
      simp [cylinderOrigBoundary]
    rw [hset]
    exact isClosed_singleton.preimage hcont
  angle := cylinderAngleMap
  gamma := cylinderSlitGamma
  gamma_loop := Subtype.ext cylinderSlitGamma_loop
  gamma_surjective := cylinderSlitGamma_surjective
  angle_gamma := cylinderAngleMap_gamma

/-- The cylinder cut space is homeomorphic to the strip model `SlitStrip = I × [0, ∞)`. -/
def cylinderCutStripHomeomorph : SlitStrip ≃ₜ AngleCut SlitCylinder cylinderAngleMap where
  toFun y := ⟨((slitCircleMap y.1, y.2), y.1), rfl⟩
  invFun y := (y.val.2, y.val.1.2)
  left_inv y := rfl
  right_inv y := by
    rcases y with ⟨⟨z, t⟩, hmem⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact hmem.symm
      · rfl
    · rfl
  continuous_toFun := by
    have hcirc : Continuous fun y : SlitStrip => slitCircleMap y.1 :=
      slitCircleMap.continuous.comp continuous_fst
    have hpair : Continuous fun y : SlitStrip => (slitCircleMap y.1, y.2) :=
      hcirc.prodMk (continuous_snd : Continuous fun y : SlitStrip => y.2)
    have hfull : Continuous fun y : SlitStrip => ((slitCircleMap y.1, y.2), y.1) :=
      hpair.prodMk (continuous_fst : Continuous fun y : SlitStrip => y.1)
    exact hfull.subtype_mk fun y => rfl
  continuous_invFun := by
    have hI : Continuous fun y : AngleCut SlitCylinder cylinderAngleMap =>
        (y : SlitCylinder × I).2 :=
      continuous_snd.comp continuous_subtypeVal
    have hS : Continuous fun y : AngleCut SlitCylinder cylinderAngleMap =>
        (y : SlitCylinder × I).1.2 :=
      continuous_snd.comp (continuous_fst.comp continuous_subtypeVal)
    exact hI.prodMk hS

/-- The cylinder cut space is normal: it is homeomorphic to the strip `I × [0, ∞)`. -/
instance cylinderAngleCut_normalSpace : NormalSpace (AngleCut SlitCylinder cylinderAngleMap) :=
  cylinderCutStripHomeomorph.normalSpace

/-- The base point of the cylinder boundary loop is the base point of the cylinder ray. -/
private lemma cylinderSlitData_basePoint_eq :
    cylinderSlitData.basePoint = slitCylinderBasePoint := by
  change (cylinderSlitGamma 0 : SlitCylinder) = slitCylinderBasePoint
  rw [cylinderSlitGamma_coe, slitCircleMap_zero]
  exact slitCylinderBasePoint_eq.symm

/-- The cylinder ray, rebased at the base point of the cylinder boundary loop. -/
private def cylinderSlitAngleRay : Path (cylinderSlitData.basePoint : OnePoint SlitCylinder) ∞ :=
  slitRayPath.cast
    (congrArg (fun z : SlitCylinder => (↑z : OnePoint SlitCylinder)) cylinderSlitData_basePoint_eq)
    rfl

private lemma cylinderSlitAngleRay_injective : Function.Injective cylinderSlitAngleRay := by
  rw [cylinderSlitAngleRay, Path.cast_coe]
  exact slitRayPath_injective

/-- The complete interval ray-slit model of the infinite cylinder, as an instance of the general
angle slit construction (with `θ` the projection to `S¹` and the cylinder ray). -/
def cylinderIntervalAngleSlitModel :
    IntervalRaySlitModel SlitCylinder (AngleCut SlitCylinder cylinderAngleMap) :=
  cylinderSlitData.intervalRaySlitModel cylinderSlitAngleRay cylinderSlitAngleRay_injective

/-- The retraction of the infinite cylinder onto its boundary, recovered from the general angle
slit retraction theorem (with `θ` the projection to `S¹`). -/
theorem cylinderSlit_exists_retraction_of_angle :
    ∃ r : C(SlitCylinder, cylinderOrigBoundary), ∀ x : cylinderOrigBoundary, r x = x :=
  cylinderSlitData.exists_retraction

end TauCeti
