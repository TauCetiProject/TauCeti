/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Defs.Induced

/-!
# Retractions from a cut-open presentation

This file records the Tietze-extension and quotient-descent part of the construction of a
retraction of a surface onto its compact boundary circle. The surface is cut open along a
proper arc; the resulting space `Y` carries a quotient map `q : Y → X` gluing the two banks of
the cut, and its boundary `B` contains both the banks and the cut-open original boundary.

`TauCeti.CutOpenData X Y` collects the data of such a cut-open presentation. Tietze extension
along the closed set `B` and descent along the quotient `q` produce a continuous retraction of
`X` onto the distinguished subset `C`, provided the boundary parameter of `Y` agrees with
the gluing map on the preimage of `C` and is constant on the rest of `B`.

The target `C` is an arbitrary distinguished subset; closedness is not assumed by the interface or
the theorem and is supplied only in the intended Hausdorff-surface application.

## Main results

* `TauCeti.CutOpenData.exists_retraction`: a cut-open presentation gives a continuous retraction
  of `X` onto `C`, fixing `C` pointwise.
-/

public section

noncomputable section

open Set Topology

universe u v

namespace TauCeti

/-- A cut-open presentation of a space `X` along a distinguished subset `C`, with cut space `Y`.

`Y` is intended to be the result of cutting `X` along a proper arc, `q : Y → X` the quotient
map gluing the two banks of the cut, `B` the boundary of `Y` (the two banks together with the
cut-open original boundary), and `C` the original boundary. The map `B → Icc 0 1` records the
cut-open boundary coordinate, and `gamma : Icc 0 1 → C` wraps that interval around the boundary.

The conditions on `B` say that no fibre of `q` meets both `B` and its complement, and that `q`
is injective off `B`. Thus every fibre with at least two points is contained in `B` and is
identified by the boundary map. The compatibility conditions say that the boundary map agrees
with `q` over `C` and is constant on the part of `B` cut away from `C`.

This is the interface consumed by `TauCeti.CutOpenData.exists_retraction`; constructing the
cut space and the quotient map from a proper embedded arc is a separate topological task. -/
structure CutOpenData (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The gluing map from the cut space back to the original space. -/
  q : C(Y, X)
  /-- The gluing map is a quotient map. -/
  isQuotientMap_q : IsQuotientMap (q : Y → X)
  /-- The boundary of the cut space. -/
  B : Set Y
  /-- The boundary of the cut space is closed. -/
  isClosed_B : IsClosed B
  /-- The original boundary, the target of the retraction. -/
  boundary : Set X
  /-- Every point in `q '' B` has all of its preimages in `B`. -/
  preimage_image_B_subset : (q : Y → X) ⁻¹' ((q : Y → X) '' B) ⊆ B
  /-- The gluing map is injective away from the boundary of the cut space. -/
  injOn_compl_B : Set.InjOn (q : Y → X) Bᶜ
  /-- A parameterization of the cut-open boundary by the unit interval. -/
  gamma : C(Icc (0 : ℝ) 1, boundary)
  /-- The point to which the cut part of the boundary is collapsed. -/
  point : boundary
  /-- The cut-open boundary coordinate. -/
  theta : C(B, Icc (0 : ℝ) 1)
  /-- Every point of the original boundary is hit by the boundary part of the cut space. -/
  image_boundary : (q : Y → X) '' (B ∩ (q : Y → X) ⁻¹' boundary) = boundary
  /-- Over the original boundary, the boundary parameter agrees with the gluing map. -/
  compatible_boundary : ∀ b : B, (q : Y → X) b ∈ boundary →
    (gamma (theta b) : X) = (q : Y → X) b
  /-- Away from the original boundary, the boundary parameter is the collapsed point. -/
  compatible_cut : ∀ b : B, (q : Y → X) b ∉ boundary →
    gamma (theta b) = point

namespace CutOpenData

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary coordinate read as a real-valued function on `B`. -/
private def thetaReal (P : CutOpenData X Y) : C(P.B, ℝ) :=
  (ContinuousMap.subtypeVal (Icc (0 : ℝ) 1)).comp P.theta

/-- Tietze extension of the boundary coordinate to the whole cut space. -/
private theorem exists_thetaExtension (P : CutOpenData X Y) [NormalSpace Y] :
    ∃ μ : C(Y, Icc (0 : ℝ) 1), ∀ b : P.B, μ b = P.theta b := by
  obtain ⟨μ, hμ, hμB⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed (P.thetaReal)
      (t := Icc (0 : ℝ) 1) (fun b => (P.theta b).property)
      ⟨0, by norm_num, by norm_num⟩ P.isClosed_B
  refine ⟨⟨fun y => ⟨μ y, hμ y⟩, μ.continuous.subtype_mk _⟩, fun b => ?_⟩
  apply Subtype.ext
  have h := congrArg (fun f : C(P.B, ℝ) => f b) hμB
  simpa [thetaReal] using h

/-- The extended boundary map, followed by the boundary parameterization, is constant on the
fibres of the gluing map. -/
private theorem factorsThrough_extension (P : CutOpenData X Y)
    (μ : C(Y, Icc (0 : ℝ) 1)) (hμ : ∀ b : P.B, μ b = P.theta b) :
    Function.FactorsThrough (P.gamma.comp μ) (P.q : Y → X) := by
  intro y₁ y₂ hq
  by_cases hB₁ : y₁ ∈ P.B
  · have hB₂ : y₂ ∈ P.B := by
      by_contra hB₂
      exact hB₂ (P.preimage_image_B_subset ⟨y₁, hB₁, hq⟩)
    have hR₁ : (P.gamma.comp μ) y₁ = P.gamma (P.theta ⟨y₁, hB₁⟩) := by
      simp only [ContinuousMap.comp_apply]
      exact congrArg P.gamma (hμ ⟨y₁, hB₁⟩)
    have hR₂ : (P.gamma.comp μ) y₂ = P.gamma (P.theta ⟨y₂, hB₂⟩) := by
      simp only [ContinuousMap.comp_apply]
      exact congrArg P.gamma (hμ ⟨y₂, hB₂⟩)
    by_cases hC₁ : (P.q : Y → X) y₁ ∈ P.boundary
    · have hC₂ : (P.q : Y → X) y₂ ∈ P.boundary := by
        rw [← hq]
        exact hC₁
      have hR₁' : (P.gamma.comp μ) y₁ =
          (⟨(P.q : Y → X) y₁, hC₁⟩ : P.boundary) := by
        apply Subtype.ext
        rw [hR₁]
        exact P.compatible_boundary ⟨y₁, hB₁⟩ hC₁
      have hR₂' : (P.gamma.comp μ) y₂ =
          (⟨(P.q : Y → X) y₂, hC₂⟩ : P.boundary) := by
        apply Subtype.ext
        rw [hR₂]
        exact P.compatible_boundary ⟨y₂, hB₂⟩ hC₂
      rw [hR₁', hR₂']
      apply Subtype.ext
      exact hq
    · have hC₂ : (P.q : Y → X) y₂ ∉ P.boundary := by
        intro hC₂
        exact hC₁ (by simpa [hq] using hC₂)
      have hR₁' : (P.gamma.comp μ) y₁ = P.point := by
        rw [hR₁]
        exact P.compatible_cut ⟨y₁, hB₁⟩ hC₁
      have hR₂' : (P.gamma.comp μ) y₂ = P.point := by
        rw [hR₂]
        exact P.compatible_cut ⟨y₂, hB₂⟩ hC₂
      rw [hR₁', hR₂']
  · have hB₂ : y₂ ∉ P.B := by
      intro hB₂
      have : (P.q : Y → X) y₁ ∈ (P.q : Y → X) '' P.B := by
        rw [hq]
        exact ⟨y₂, hB₂, rfl⟩
      exact hB₁ (P.preimage_image_B_subset this)
    have hEq : y₁ = y₂ := P.injOn_compl_B (by simpa using hB₁) (by simpa using hB₂) hq
    rw [hEq]

/-- **A cut-open presentation retracts onto the original boundary.** Tietze extension of the
boundary coordinate along the closed boundary of the cut space, composed with the boundary
parameterization, is constant on the fibres of the gluing quotient and therefore descends to a
continuous retraction of the original space onto its boundary, fixing the boundary pointwise. -/
theorem exists_retraction (P : CutOpenData X Y) [NormalSpace Y] :
    ∃ r : C(X, P.boundary), ∀ x : P.boundary, r x = x := by
  obtain ⟨μ, hμ⟩ := P.exists_thetaExtension
  let R : C(Y, P.boundary) := P.gamma.comp μ
  have hfac : Function.FactorsThrough R (P.q : Y → X) :=
    P.factorsThrough_extension μ hμ
  let r : C(X, P.boundary) := P.isQuotientMap_q.lift R hfac
  have hrq : r.comp P.q = R := P.isQuotientMap_q.lift_comp R hfac
  refine ⟨r, fun x => ?_⟩
  have hx : (x : X) ∈ (P.q : Y → X) '' (P.B ∩ (P.q : Y → X) ⁻¹' P.boundary) := by
    rw [P.image_boundary]
    exact x.property
  obtain ⟨b, hb, hqb⟩ := hx
  have hval : r (P.q b) = R b := by
    have h := congrArg (fun f : C(Y, P.boundary) => (f : Y → P.boundary)) hrq
    simpa [ContinuousMap.comp_apply] using congrFun h b
  have hRb : R b = (⟨(P.q : Y → X) b, hb.2⟩ : P.boundary) := by
    apply Subtype.ext
    simp only [R, ContinuousMap.comp_apply]
    rw [show μ b = P.theta ⟨b, hb.1⟩ from hμ ⟨b, hb.1⟩]
    exact P.compatible_boundary ⟨b, hb.1⟩ hb.2
  rw [← hqb]
  calc r (P.q b) = R b := hval
    _ = (⟨(P.q : Y → X) b, hb.2⟩ : P.boundary) := hRb
    _ = x := Subtype.ext hqb

end CutOpenData

end TauCeti

end

end
