/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CylinderSlitRay

/-!
# General global slit gluing from a circle-valued angle map

The local slit models `TauCeti.planeSlitGluing` and `TauCeti.halfPlaneSlitGluing` are the intended
local shapes of a space cut along a slit. This file carries out the global gluing for a general
space `X` from a single global continuous **angle map** `θ : X → S¹ = AddCircle (2π)`, in place of
chart-by-chart gluing along a proper embedded ray:

* the slit locus is the fibre `θ ⁻¹' {0}` (when `ray` is a slit ray in the sense of
  `TauCeti.AngleSlitData.IsSlitRay`, this fibre is the finite part of the ray);
* the cut space is the closed subspace
  `angleCutSpace X θ = {(x, t) ∈ X × I : θ x = slitCircleMap t}` of `X × I` — the graph of the
  multivalued argument of `θ`, where `slitCircleMap : I → S¹` wraps `[0, 1]` onto the circle;
* the gluing map `q : AngleCut X θ → X` is projection onto the first factor. Since `I` is compact,
  `q` is a closed surjective map, hence a quotient map. Its fibres are determined by the angle
  alone: the fibres with two distinct points are exactly those over the slit locus, where the two
  points with interval coordinates `0` and `1` occur
  (`TauCeti.angleCutMap_doubled_iff`), and the map is injective everywhere else
  (`TauCeti.angleCutMap_injectiveOn`);
* the cut boundary is `B = q ⁻¹' (θ ⁻¹' {0} ∪ boundary)`, and the cut-open boundary coordinate
  `theta : B → I` is simply the interval coordinate `t`. When a boundary loop `γ : C(I, boundary)`
  satisfies `θ ∘ γ = slitCircleMap`, the boundary data `AngleSlitData.boundaryData` of
  `TauCeti.BoundaryCoordinateData` is assembled, giving an `IntervalRaySlitModel`.

Only this fibre structure of the cut is established here in general. The local topology of the cut
space is *not* identified with the local slit models: fibre counts alone do not determine the local
topology, so the cut space of an arbitrary angle map is not claimed to be locally
`TauCeti.planeSlitGluing` or `TauCeti.halfPlaneSlitGluing`. That identification is made only where
it is proved: `TauCeti/AngleSlitLocal.lean` identifies `TauCeti.planeSlitGluing` with the angle
cut space of the local angle map `TauCeti.planeAngleMap` (with empty original boundary). No such
statement is made for `TauCeti.halfPlaneSlitGluing`, and for the cylinder the only identification
is the homeomorphism `TauCeti.cylinderCutStripHomeomorph` below with the strip. For a general
surface such identifications would need surface-chart and two-sided angle hypotheses, which this
file does not assume.

The angle map `θ` together with the compatible boundary loop `γ` is not weaker input than the
existence of a retraction: the datum directly determines the retraction `φ⁻¹ ∘ θ` of `X` onto its
boundary (`TauCeti.AngleSlitData.exists_retraction`), where `φ` is the homeomorphism from the
compact boundary onto the circle induced by `θ`; conversely, a retraction onto a simple boundary
loop in a Hausdorff space determines such an angle datum (`TauCeti.AngleSlitData.ofRetraction`).
For a simple boundary loop in a Hausdorff space, the angle-map datum is therefore equivalent to a
boundary retraction. In particular this file does not construct a retraction of a general surface
from weaker geometric data, and it does not
produce `θ` from a proper embedded ray plus surface charts: that geometric input belongs to the
exhaustion step and is not carried out here. What is proved here is the quotient, fibre,
boundary-coordinate and compatibility structure of the angle cut, and that structure is what an
angle datum packages for a general space `X`. The infinite cylinder model of
`TauCeti/CylinderSlit.lean` is the special case `X = S¹ × [0, ∞)`, `θ = projection` to `S¹`,
`γ = cylinderSlitGamma`; the cylinder cut space is shown to be homeomorphic to the strip
`SlitStrip = I × [0, ∞)`, and the cylinder retraction itself is proved there directly from the
cut-open strip (`TauCeti.cylinderSlit_exists_retraction`), not from the angle datum.

## Main results

* `TauCeti.angleCutGluing`: the global `TauCeti.CutGluing` of `X` along the slit locus of `θ`.
* `TauCeti.angleCutMap_doubled_iff`, `TauCeti.angleCutMap_injectiveOn`: the fibres of the gluing
  map, doubled exactly over the slit locus and single points elsewhere.
* `TauCeti.angleCutTheta`: the cut-open boundary coordinate `B → I`.
* `TauCeti.AngleSlitData`: the angle map together with a compatible boundary loop.
* `TauCeti.AngleSlitData.boundaryData`: the assembled `TauCeti.BoundaryCoordinateData`.
* `TauCeti.AngleSlitData.intervalRaySlitModel`: the assembled `TauCeti.IntervalRaySlitModel`,
  for a slit ray of the datum.
* `TauCeti.AngleSlitData.boundaryAngleHomeomorph`: the restriction of `θ` to the boundary is a
  homeomorphism `boundary ≃ₜ S¹`, because the boundary is compact and `S¹` is Hausdorff.
* `TauCeti.AngleSlitData.exists_retraction`: the retraction `X → boundary` fixing the boundary,
  directly `φ⁻¹ ∘ θ` with no normality assumption. This is the converse of
  `TauCeti.AngleSlitData.ofRetraction`.
* `TauCeti.AngleSlitData.ofBoundaryParametrization`: build a datum from an angle map extending a
  `TauCeti.BoundaryParametrization`.
* `TauCeti.AngleSlitData.IsSlitRay`: the exact compatibility between the angle map and a simple
  proper ray (finite range equal to the zero fibre); such a ray meets the boundary only at its
  base point, and the cut follows it.
* `TauCeti.AngleSlitData.ofRetraction`: a retraction onto a simple parametrized boundary loop in a
  Hausdorff space produces an angle slit datum; with `exists_retraction` this shows that for such
  a boundary the angle-map datum is equivalent to the boundary retraction.
* `TauCeti.cylinderCutStripHomeomorph`: the cylinder cut space is the strip model `I × [0, ∞)`.
-/

public section

noncomputable section

open Set Topology
open scoped OnePoint unitInterval

namespace TauCeti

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

/-- The gluing map of the angle cut space is injective over points of nonzero angle. -/
theorem angleCutMap_injectiveOn (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) {y₁ y₂ : AngleCut X θ}
    (hy : angleCutMap X θ y₁ = angleCutMap X θ y₂) (hθ : θ (angleCutMap X θ y₁) ≠ 0) :
    y₁ = y₂ := by
  have hy' : (y₁ : X × I).1 = (y₂ : X × I).1 := hy
  have hθ₁ : θ (y₁ : X × I).1 ≠ 0 := hθ
  have hθ₂ : θ (y₂ : X × I).1 ≠ 0 := by rw [← hy']; exact hθ
  have hmem₁ : θ (y₁ : X × I).1 = slitCircleMap (y₁ : X × I).2 := y₁.property
  have hmem₂ : θ (y₂ : X × I).1 = slitCircleMap (y₂ : X × I).2 := y₂.property
  have h1 : slitCircleMap (y₁ : X × I).2 ≠ 0 := by rw [← hmem₁]; exact hθ₁
  have h2 : slitCircleMap (y₂ : X × I).2 ≠ 0 := by rw [← hmem₂]; exact hθ₂
  have hEq : slitCircleMap (y₁ : X × I).2 = slitCircleMap (y₂ : X × I).2 := by
    rw [← hmem₁, ← hmem₂, hy']
  exact Subtype.ext (Prod.ext hy' (slitCircleMap_injOn_nonzero h1 h2 hEq))

/-- **The doubled fibres of the angle cut space are exactly the slit locus.** A point of `X` has
two distinct preimages under the gluing map iff its angle is zero; then the two preimages are the
points with interval coordinates `0` and `1`. -/
theorem angleCutMap_doubled_iff (X : Type*) [TopologicalSpace X]
    (θ : C(X, AddCircle (2 * Real.pi))) (x : X) :
    (∃ y₁ y₂ : AngleCut X θ, y₁ ≠ y₂ ∧ angleCutMap X θ y₁ = x ∧ angleCutMap X θ y₂ = x) ↔
      θ x = 0 := by
  constructor
  · rintro ⟨y₁, y₂, hne, hy₁, hy₂⟩
    by_contra hθ
    exact hne (angleCutMap_injectiveOn X θ (hy₁.trans hy₂.symm) (by rw [hy₁]; exact hθ))
  · intro hθ
    refine ⟨⟨(x, 0), hθ.trans slitCircleMap_zero.symm⟩, ⟨(x, 1), hθ.trans slitCircleMap_one.symm⟩,
      fun h => zero_ne_one (congrArg Prod.snd (congrArg Subtype.val h)), rfl, rfl⟩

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
`γ : C(I, boundary)` is surjective, closed (`γ 0 = γ 1`), and `θ ∘ γ = slitCircleMap`. For a
boundary parametrized by a simple loop in a Hausdorff space, such a datum is equivalent to a
boundary retraction: it directly determines the retraction `φ⁻¹ ∘ θ` (`exists_retraction`, with no
normality assumption), and conversely a retraction onto a simple boundary loop in a Hausdorff space
determines a datum (`ofRetraction`). Thus the angle map is not weaker geometric input than the
retraction; producing it from a proper embedded ray and surface charts is a separate task. -/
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

/-- The cut locus of an angle slit datum: the slit fibre `θ ⁻¹' {0}` together with the original
boundary. -/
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

/-- The zero fibre of the angle map is the finite part of a slit ray. -/
theorem IsSlitRay.angle_eq_zero_iff {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) (x : X) : D.angle x = 0 ↔ x ∈ finiteRay ray := by
  rw [h.2 x, mem_finiteRay_iff]

/-- A slit ray meets the original boundary only at its base point: a point of `X` hit by the ray
lies on the boundary exactly when it is hit at parameter zero. -/
theorem IsSlitRay.ray_mem_boundary_iff {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) (t : I) (x : X) (hx : (ray t : OnePoint X) = x) :
    x ∈ D.boundary ↔ t = 0 := by
  have ht1 : (t : ℝ) < 1 := by
    by_contra h
    have ht1' : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h))
    rw [ht1'] at hx
    exact OnePoint.coe_ne_infty x (hx.symm.trans ray.target')
  rw [IsSlitRay.mem_boundary_iff D h ht1 hx]
  constructor
  · intro hxb
    apply h.1
    rw [hx, hxb]
    exact ray.source'.symm
  · rintro rfl
    exact OnePoint.coe_injective (hx.symm.trans ray.source')

/-- The cut of an angle slit datum along a slit ray follows the ray: the doubled fibres of the
gluing map are exactly the points of the finite ray. -/
theorem IsSlitRay.cut_doubled_iff {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) (x : X) :
    (∃ y₁ y₂ : AngleCut X D.angle, y₁ ≠ y₂ ∧ angleCutMap X D.angle y₁ = x ∧
      angleCutMap X D.angle y₂ = x) ↔ x ∈ finiteRay ray := by
  rw [angleCutMap_doubled_iff, IsSlitRay.angle_eq_zero_iff D h]

/-- The bank values `0` and `1` of the cut-open boundary coordinate occur exactly over the finite
part of a slit ray. -/
theorem IsSlitRay.theta_bank_iff {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) (b : D.gluing.B) :
    (D.theta b = 0 ∨ D.theta b = 1) ↔ (D.gluing.q : _ → X) b ∈ finiteRay ray := by
  have hmem : D.angle ((b : X × I).1) = slitCircleMap (b : X × I).2 :=
    (b : AngleCut X D.angle).property
  constructor
  · intro hbank
    have hz : D.angle ((b : X × I).1) = 0 := by
      rw [hmem]
      rcases hbank with h0 | h1
      · have h0' : (b : X × I).2 = (0 : I) := h0
        rw [h0', slitCircleMap_zero]
      · have h1' : (b : X × I).2 = (1 : I) := h1
        rw [h1', slitCircleMap_one]
    exact (IsSlitRay.angle_eq_zero_iff D h _).mp hz
  · intro hray
    have hz : D.angle ((b : X × I).1) = 0 := (IsSlitRay.angle_eq_zero_iff D h _).mpr hray
    rw [hmem] at hz
    rcases slitCircleMap_eq_zero_iff.mp hz with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext h1)

/-- Both bank values occur over every point of the finite part of a slit ray. -/
theorem IsSlitRay.theta_bank_mem {ray : Path (D.basePoint : OnePoint X) ∞}
    (h : D.IsSlitRay ray) : ∀ x ∈ finiteRay ray, ∀ w ∈ ({0, 1} : Set I),
    ∃ b : D.gluing.B, (D.gluing.q : _ → X) b = x ∧ D.theta b = w := by
  intro x hx w hw
  have hz : D.angle x = 0 := (IsSlitRay.angle_eq_zero_iff D h x).mpr hx
  have hw' : w = 0 ∨ w = 1 := hw
  rcases hw' with h0 | h1
  · subst h0
    exact ⟨⟨⟨(x, 0), hz.trans slitCircleMap_zero.symm⟩, Or.inl hz⟩, rfl, rfl⟩
  · subst h1
    exact ⟨⟨⟨(x, 1), hz.trans slitCircleMap_one.symm⟩, Or.inl hz⟩, rfl, rfl⟩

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

/-- **The interval ray-slit model of an angle slit datum along one of its slit rays.** The cut
follows the ray: the doubled fibres of the angle cut are the finite part of the ray, the bank
values `0` and `1` occur exactly over it, and the ray meets the boundary only at the base point,
where the boundary loop starts and ends. -/
def intervalRaySlitModel {ray : Path (D.basePoint : OnePoint X) ∞} (h : D.IsSlitRay ray) :
    IntervalRaySlitModel X (AngleCut X D.angle) :=
  D.gluing.toIntervalRaySlitModel D.boundaryData D.basePoint D.basePoint_mem rfl
    D.gamma_zero_eq_gamma_one ray h.1 (IsSlitRay.ray_mem_boundary_iff D h)
    (IsSlitRay.cut_doubled_iff D h) (IsSlitRay.theta_bank_iff D h) (IsSlitRay.theta_bank_mem D h)

/-- The boundary angle of an angle slit datum: the restriction of the global angle map `θ` to the
original boundary. -/
@[expose]
def boundaryAngleMap : C(D.boundary, AddCircle (2 * Real.pi)) where
  toFun b := D.angle (b : X)
  continuous_toFun := D.angle.continuous.comp continuous_subtypeVal

@[simp]
lemma boundaryAngleMap_apply (b : D.boundary) : D.boundaryAngleMap b = D.angle (b : X) := rfl

/-- The boundary angle of an angle slit datum is a bijection onto the circle: it is surjective
because `θ ∘ γ = slitCircleMap` and `γ` covers the boundary, and injective because `θ` is
compatible with the boundary loop (`compatible_boundary_apply`). -/
theorem boundaryAngleMap_bijective : Function.Bijective D.boundaryAngleMap := by
  constructor
  · intro b₁ b₂ h
    have h' : D.angle (b₁ : X) = D.angle (b₂ : X) := h
    obtain ⟨t, ht⟩ := slitCircleMap_surjective (D.angle (b₁ : X))
    have hb₁ : (D.gamma t : X) = (b₁ : X) :=
      D.compatible_boundary_apply ht.symm b₁.property
    have hb₂ : (D.gamma t : X) = (b₂ : X) :=
      D.compatible_boundary_apply (by rw [← h']; exact ht.symm) b₂.property
    exact Subtype.ext (hb₁.symm.trans hb₂)
  · intro z
    obtain ⟨t, rfl⟩ := slitCircleMap_surjective z
    exact ⟨D.gamma t, D.angle_gamma t⟩

/-- The boundary angle of an angle slit datum is a homeomorphism onto the circle: it is a
continuous bijection from the compact boundary (a continuous image of `I` under `γ`) to the
Hausdorff circle. -/
def boundaryAngleHomeomorph : D.boundary ≃ₜ AddCircle (2 * Real.pi) := by
  haveI : CompactSpace D.boundary := by
    have hrange : Set.range (D.gamma : I → D.boundary) = Set.univ :=
      Set.range_eq_univ.mpr D.gamma_surjective
    have hcompact : IsCompact (Set.univ : Set D.boundary) := by
      rw [← hrange]
      exact isCompact_range D.gamma.continuous
    exact isCompact_univ_iff.mp hcompact
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective D.boundaryAngleMap D.boundaryAngleMap_bijective)
    D.boundaryAngleMap.continuous

/-- The retraction `X → boundary` determined by an angle slit datum: `φ⁻¹ ∘ θ`, where `φ` is the
boundary angle homeomorphism `boundary ≃ₜ S¹`. -/
@[expose]
def retraction : C(X, D.boundary) :=
  D.boundaryAngleHomeomorph.symm.toContinuousMap.comp D.angle

@[simp]
lemma retraction_apply (x : X) :
    D.retraction x = D.boundaryAngleHomeomorph.symm (D.angle x) := rfl

/-- The retraction determined by an angle slit datum fixes the boundary pointwise. -/
theorem retraction_eq_self (x : D.boundary) : D.retraction x = x := by
  change D.boundaryAngleHomeomorph.symm (D.angle (x : X)) = x
  rw [← D.boundaryAngleMap_apply x]
  exact D.boundaryAngleHomeomorph.symm_apply_apply x

/-- **The retraction determined by an angle slit datum.** The angle map already determines a
continuous retraction of `X` onto its boundary fixing the boundary pointwise: restricting `θ` to
the boundary gives a continuous bijection `φ : boundary → S¹` from the compact boundary (compact
because `γ` is a surjective loop on `I`) to the Hausdorff circle, hence a homeomorphism, and
`φ⁻¹ ∘ θ` is the retraction. No normality of the cut space or of `X × I`, and no Tietze
extension, is needed.

This is the converse direction of `TauCeti.AngleSlitData.ofRetraction`: together they show that,
for a simple boundary loop in a Hausdorff space, the angle-map datum is equivalent to a boundary
retraction. It does not construct a retraction from weaker geometric data. In particular,
obtaining `θ` from a proper embedded ray and surface charts (and hence the exhaustion retraction)
is a separate task not carried out here. -/
theorem exists_retraction : ∃ r : C(X, D.boundary), ∀ x : D.boundary, r x = x :=
  ⟨D.retraction, D.retraction_eq_self⟩

/-- **A retraction onto a parametrized boundary loop gives an angle slit datum.** The angle map is
the boundary angle composed with the retraction. This is the converse direction of
`TauCeti.AngleSlitData.exists_retraction`, which needs no extra hypotheses beyond the datum.
The hypotheses here are those of the construction: `[T2Space X]` makes the boundary
parametrization a quotient map (used in `TauCeti.boundaryAngle`) and ensures that the compact
boundary is closed, while `hinj` says the loop is injective on `[0, 1)` so that `slitCircleMap`
factors through it. Thus, for a simple boundary loop in a Hausdorff space, the angle-map datum
and the boundary retraction are equivalent. -/
def ofRetraction {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X}
    (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t)
    (r : C(X, bd)) (hr : ∀ x : bd, r x = x) : AngleSlitData X where
  boundary := bd
  isClosed_boundary := by
    have hrange : Set.range (fun t : I => (P.gamma t : X)) = bd := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact (P.gamma t).property
      · intro hx
        obtain ⟨t, ht⟩ := P.surjective ⟨x, hx⟩
        exact ⟨t, congrArg Subtype.val ht⟩
    rw [← hrange]
    exact (isCompact_range (continuous_subtypeVal.comp P.gamma.continuous)).isClosed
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
that boundary set, under the hypotheses of `ofRetraction`: Hausdorff `X` and a boundary loop
injective on `[0, 1)`. The boundary set is closed automatically, as the compact image of the
boundary loop. -/
theorem exists_angleSlitData_of_retraction {X : Type*} [TopologicalSpace X] [T2Space X]
    {bd : Set X} (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t)
    (h : ∃ r : C(X, bd), ∀ x : bd, r x = x) :
    ∃ D : AngleSlitData X, D.boundary = bd := by
  obtain ⟨r, hr⟩ := h
  exact ⟨ofRetraction P hinj r hr, rfl⟩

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

/-- The rebased cylinder ray is the cylinder ray. -/
private lemma cylinderSlitAngleRay_coe (t : I) : cylinderSlitAngleRay t = slitRayPath t := by
  rw [cylinderSlitAngleRay, Path.cast_coe]

/-- The cylinder ray is a slit ray of the cylinder angle slit datum: the zero fibre of the
projection to `S¹` is the cylinder ray `{0} × [0, ∞)`. -/
private theorem cylinderSlitData_isSlitRay : cylinderSlitData.IsSlitRay cylinderSlitAngleRay := by
  refine ⟨cylinderSlitAngleRay_injective, fun z => ?_⟩
  constructor
  · intro hz0
    have hz0' : z.1 = 0 := hz0
    obtain ⟨t, ht⟩ :=
      (mem_finiteRay slitRayPath).mp ((mem_finiteRay_slitRayPath_iff).mpr hz0')
    refine ⟨t, ?_, (cylinderSlitAngleRay_coe t).symm.trans ht⟩
    by_contra h
    have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h))
    rw [ht1] at ht
    exact OnePoint.coe_ne_infty z (ht.symm.trans slitRayPath.target')
  · rintro ⟨t, -, ht⟩
    exact (mem_finiteRay_slitRayPath_iff).mp
      ((mem_finiteRay slitRayPath).mpr ⟨t, cylinderSlitAngleRay_coe t ▸ ht⟩)

/-- The complete interval ray-slit model of the infinite cylinder, as an instance of the general
angle slit construction (with `θ` the projection to `S¹` and the cylinder ray). -/
def cylinderIntervalAngleSlitModel :
    IntervalRaySlitModel SlitCylinder (AngleCut SlitCylinder cylinderAngleMap) :=
  cylinderSlitData.intervalRaySlitModel cylinderSlitData_isSlitRay

end TauCeti
