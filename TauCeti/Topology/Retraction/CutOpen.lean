/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.TietzeExtension

/-!
# Retractions from a cut-open presentation

This file formalizes the Tietze-extension and quotient-descent part of the construction of a
retraction of a surface onto its boundary circle. The surface is cut open along a proper arc;
the resulting space `Y` carries a quotient map `q : Y → X` gluing the two banks of the cut, and
its boundary `B` contains both banks and the cut-open original boundary.

The interface has two layers. `TauCeti.CutGluing X Y` records the **slit topology**: a quotient
map `q : Y → X` gluing the two banks of a cut, with cut boundary `B ⊆ Y` such that no fibre meets
both `B` and its complement and `q` is injective off `B`. `TauCeti.CutOpenData X Y Z` extends it
with the **boundary coordinates** for coordinate space `Z`: a distinguished subset `boundary` of
`X` (the intended original boundary), maps `theta : C(B, Z)` and `gamma : C(Z, boundary)`
recording the cut-open boundary coordinate and its parametrization of the boundary, and the
conditions that every point of `boundary` is hit by the boundary part of `B`, the boundary
parametrization agrees with `q` over `boundary`, and it is constant on fibres of `q` inside `B`.

The boundary parametrization of any cut-open presentation is automatically surjective
(`TauCeti.CutOpenData.gamma_surjective`); this is used by the ray-slit API in
`TauCeti.Topology.Retraction.RaySlit`, whose explicit model `TauCeti.cylinderSlitModel` realizes
the interface for the closed cylinder cut along a proper ray.

If `Y` is normal and `Z` is a Tietze extension space, Tietze extension of `theta` along the
closed set `B` and descent along the quotient `q` produce a continuous retraction of `X` onto
`boundary`.

The target `boundary` is an arbitrary distinguished subset; closedness is not assumed by the
interface or the theorem and is supplied only in the intended Hausdorff-surface application.

## Main results

* `TauCeti.CutGluing`: the slit-topology layer: a quotient map gluing the two banks of a cut.
* `TauCeti.CutOpenData`: a cut-open presentation, extending `TauCeti.CutGluing` with boundary
  coordinates.
* `TauCeti.CutOpenData.gamma_surjective`: the boundary parametrization of a cut-open presentation
  is surjective.
* `TauCeti.CutOpenData.exists_retraction`: for a normal cut space `Y` and a Tietze extension space
  `Z`, a cut-open presentation gives a continuous retraction of `X` onto `boundary`, fixing
  `boundary` pointwise.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6 (Theorem 12). Their exhaustion proof cuts the surface along a proper
  ray and uses a Tietze extension on the cut-open surface to construct a retraction onto a
  compact core; this file formalizes the Tietze-extension and quotient-descent part of that
  argument.
-/

public section

noncomputable section

open Set Topology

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

/-- A cut-open presentation of a space `X` along a distinguished subset `boundary`, with cut
space `Y` and coordinate space `Z`: the slit topology `CutGluing X Y` together with boundary
coordinates.

`Y` is intended to be the result of cutting `X` along a proper arc, `q : Y → X` the quotient
map gluing the two banks of the cut, `B` the boundary of `Y` (the two banks together with the
cut-open original boundary), and `boundary` the original boundary. The map `theta : B → Z`
records the cut-open boundary coordinate, and `gamma : Z → boundary` parametrizes the boundary.
The coordinate space is arbitrary here; the theorem only needs it to be a Tietze extension
space.

The conditions on `B` say that no fibre of `q` meets both `B` and its complement, and that `q`
is injective off `B`. Thus every fibre with at least two points is contained in `B` and is
identified by the boundary map. The compatibility conditions say that the boundary map agrees
with `q` over `boundary` and that it is constant on fibres of `q` inside `B`.

This is the interface consumed by `TauCeti.CutOpenData.exists_retraction`; constructing the
cut space and the quotient map from a proper embedded arc is a separate topological task. -/
structure CutOpenData (X : Type u) (Y : Type v) (Z : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    extends CutGluing X Y where
  /-- The original boundary, the target of the retraction. -/
  boundary : Set X
  /-- A parametrization of the original boundary by the coordinate space. -/
  gamma : C(Z, boundary)
  /-- The cut-open boundary coordinate. -/
  theta : C(B, Z)
  /-- Every point of the original boundary is hit by the boundary part of the cut space. -/
  image_boundary : (q : Y → X) '' (B ∩ (q : Y → X) ⁻¹' boundary) = boundary
  /-- Over the original boundary, the boundary parameter agrees with the gluing map. -/
  compatible_boundary : ∀ b : B, (q : Y → X) b ∈ boundary →
    (gamma (theta b) : X) = (q : Y → X) b
  /-- The parametrized boundary map is constant on the fibres of the gluing map inside `B`. -/
  factorsThrough_q :
    Function.FactorsThrough (fun b : B => gamma (theta b)) (fun b : B => (q : Y → X) b)

namespace CutOpenData

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Evaluating the extended boundary map on a point of the boundary of the cut space. -/
private theorem gamma_comp_apply_of_mem (P : CutOpenData X Y Z) (μ : C(Y, Z))
    (hμ : ∀ b : P.B, μ b = P.theta b) {y : Y} (hy : y ∈ P.B) :
    (P.gamma.comp μ) y = P.gamma (P.theta ⟨y, hy⟩) := by
  simp only [ContinuousMap.comp_apply]
  exact congrArg P.gamma (hμ ⟨y, hy⟩)

/-- Evaluating the extended boundary map over the original boundary. -/
private theorem gamma_comp_apply_of_mem_boundary (P : CutOpenData X Y Z) (μ : C(Y, Z))
    (hμ : ∀ b : P.B, μ b = P.theta b) {y : Y} (hy : y ∈ P.B)
    (hy' : (P.q : Y → X) y ∈ P.boundary) :
    (P.gamma.comp μ) y = (⟨(P.q : Y → X) y, hy'⟩ : P.boundary) := by
  apply Subtype.ext
  rw [gamma_comp_apply_of_mem P μ hμ hy]
  exact P.compatible_boundary ⟨y, hy⟩ hy'

/-- The extended boundary map, followed by the boundary parametrization, is constant on the
fibres of the gluing map. -/
private theorem factorsThrough_extension (P : CutOpenData X Y Z)
    (μ : C(Y, Z)) (hμ : ∀ b : P.B, μ b = P.theta b) :
    Function.FactorsThrough (P.gamma.comp μ) (P.q : Y → X) := by
  intro y₁ y₂ hq
  by_cases hB₁ : y₁ ∈ P.B
  · have hB₂ : y₂ ∈ P.B := by
      by_contra hB₂
      exact hB₂ (P.preimage_image_B_subset ⟨y₁, hB₁, hq⟩)
    rw [gamma_comp_apply_of_mem P μ hμ hB₁, gamma_comp_apply_of_mem P μ hμ hB₂]
    exact P.factorsThrough_q (by simpa using hq)
  · have hB₂ : y₂ ∉ P.B := by
      intro hB₂
      have : (P.q : Y → X) y₁ ∈ (P.q : Y → X) '' P.B := by
        rw [hq]
        exact ⟨y₂, hB₂, rfl⟩
      exact hB₁ (P.preimage_image_B_subset this)
    have hEq : y₁ = y₂ := P.injOn_compl_B (by simpa using hB₁) (by simpa using hB₂) hq
    rw [hEq]

/-- A boundary point lifts to a point of the cut boundary over it. -/
private theorem exists_mem_B_of_mem_boundary (P : CutOpenData X Y Z) (x : P.boundary) :
    ∃ b ∈ P.B ∩ (P.q : Y → X) ⁻¹' P.boundary, (P.q : Y → X) b = x := by
  have hx : (x : X) ∈ (P.q : Y → X) '' (P.B ∩ (P.q : Y → X) ⁻¹' P.boundary) := by
    rw [P.image_boundary]
    exact x.property
  obtain ⟨b, hb, hqb⟩ := hx
  exact ⟨b, hb, hqb⟩

/-- **A cut-open presentation with a normal cut space and a Tietze extension coordinate space
retracts onto the original boundary.** Tietze extension of the boundary coordinate along the
closed boundary of the cut space, composed with the boundary parametrization, is constant on the
fibres of the gluing quotient and therefore descends to a continuous retraction of the original
space onto its boundary, fixing the boundary pointwise. -/
theorem exists_retraction (P : CutOpenData X Y Z) [NormalSpace Y] [TietzeExtension.{v, w} Z] :
    ∃ r : C(X, P.boundary), ∀ x : P.boundary, r x = x := by
  obtain ⟨μ, hμ⟩ := P.theta.exists_restrict_eq P.isClosed_B
  rw [DFunLike.ext_iff] at hμ
  have hμ' : ∀ b : P.B, μ b = P.theta b := fun b => by simpa using hμ b
  let R : C(Y, P.boundary) := P.gamma.comp μ
  have hfac : Function.FactorsThrough R (P.q : Y → X) :=
    P.factorsThrough_extension μ hμ'
  let r : C(X, P.boundary) := P.isQuotientMap_q.lift R hfac
  have hrq : r.comp P.q = R := P.isQuotientMap_q.lift_comp R hfac
  refine ⟨r, fun x => ?_⟩
  obtain ⟨b, hb, hqb⟩ := P.exists_mem_B_of_mem_boundary x
  have hval : r (P.q b) = R b := DFunLike.congr_fun hrq b
  have hRb : R b = (⟨(P.q : Y → X) b, hb.2⟩ : P.boundary) :=
    gamma_comp_apply_of_mem_boundary P μ hμ' hb.1 hb.2
  rw [← hqb]
  calc r (P.q b) = R b := hval
    _ = (⟨(P.q : Y → X) b, hb.2⟩ : P.boundary) := hRb
    _ = x := Subtype.ext hqb

/-- The boundary parametrization of a cut-open presentation is surjective onto `boundary`. -/
theorem gamma_surjective (P : CutOpenData X Y Z) : Function.Surjective P.gamma := by
  -- Every boundary point is hit by the boundary part of the cut space, and `gamma ∘ theta`
  -- agrees with the gluing map there.
  intro x
  obtain ⟨b, hb, hqb⟩ := P.exists_mem_B_of_mem_boundary x
  refine ⟨P.theta ⟨b, hb.1⟩, ?_⟩
  apply Subtype.ext
  rw [P.compatible_boundary ⟨b, hb.1⟩ hb.2]
  exact hqb

end CutOpenData

end TauCeti

end

end
