/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Spherical charts of the cone unit slice

Restricting an isometric Euclidean chart to radius one and translating its radial
center to zero gives a chart of the existing unit slice modeled on the unit sphere.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Metric Set

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [MetricSpace X]
  {p : X} (hc : RayComparison p)

/-- A Euclidean cone chart with known radial center restricts to a chart on the cone unit
slice. Its coordinates are the translated Euclidean coordinates, and its inverse translates
back before using the ambient chart. -/
theorem exists_asymptoticConeUnitSlice_chart
    (A : OpenPartialHomeomorph E (AsymptoticCone p hc)) {a : E}
    (ha : ∀ x ∈ A.source, (asymptoticConeRadius hc (A x) : ℝ) = ‖x - a‖)
    {z₀ : AsymptoticConeUnitSlice p hc} (hz₀ : z₀.val ∈ A.target) :
    ∃ C : OpenPartialHomeomorph (AsymptoticConeUnitSlice p hc) (sphere (0 : E) 1),
      C.source = Subtype.val ⁻¹' A.target ∧
      C.target = (fun u : sphere (0 : E) 1 ↦ (u : E) + a) ⁻¹' A.source ∧
      (∀ z ∈ C.source, (C z : E) = A.symm z.val - a) ∧
      (∀ u ∈ C.target, (C.symm u).val = A ((u : E) + a)) := by
  classical
  let ι : sphere (0 : E) 1 → E := fun u ↦ (u : E) + a
  have hcenter {z : AsymptoticConeUnitSlice p hc} (hz : z.val ∈ A.target) :
      A.symm z.val - a ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, ← ha _ (A.map_target hz), A.right_inv hz, z.property]
    exact NNReal.coe_one
  let u₀ : sphere (0 : E) 1 := ⟨A.symm z₀.val - a, hcenter hz₀⟩
  let π : E → sphere (0 : E) 1 := fun x ↦
    if hx : x - a ∈ sphere (0 : E) 1 then ⟨x - a, hx⟩ else u₀
  have hπ {x : E} (hx : x - a ∈ sphere (0 : E) 1) : (π x : E) = x - a := by
    dsimp only [π]
    rw [dite_eq_left hx]
  have hι {u : sphere (0 : E) 1} (hu : ι u ∈ A.source) :
      asymptoticConeRadius hc (A (ι u)) = 1 := by
    apply NNReal.coe_injective
    rw [ha _ hu, show ι u - a = (u : E) by simp [ι], NNReal.coe_one]
    exact mem_sphere_zero_iff_norm.mp u.property
  have hslice {x : AsymptoticCone p hc} (hx : x ∈ A.target)
      (hr : asymptoticConeRadius hc x = 1) : ι (π (A.symm x)) = A.symm x := by
    dsimp only [ι]
    rw [hπ (hcenter (z := ⟨x, hr⟩) hx), sub_add_cancel]
  have hπι (u : sphere (0 : E) 1) : π (ι u) = u := by
    apply Subtype.ext
    have hu : ι u - a ∈ sphere (0 : E) 1 := by simpa only [ι, add_sub_cancel_right] using u.property
    rw [hπ hu]
    simp [ι]
  have hπc : ContinuousOn π (A.source ∩ range ι) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hsub : Continuous (fun x : E ↦ x - a) := continuous_id.sub continuous_const
    refine hsub.continuousOn.congr fun x hx ↦ ?_
    obtain ⟨u, rfl⟩ := hx.2
    rw [Function.comp_apply, hπι]
    simp [ι]
  let C := A.symm.subtypeCoord {x | asymptoticConeRadius hc x = 1} ⟨z₀⟩ ι π hι hslice
    (fun u _ ↦ hπι u) (continuous_subtypeVal.add continuous_const) hπc
  have hCs : C.source = Subtype.val ⁻¹' A.target := OpenPartialHomeomorph.subtypeCoord_source ..
  have hCt : C.target = ι ⁻¹' A.source := OpenPartialHomeomorph.subtypeCoord_target ..
  refine ⟨C, hCs, hCt, ?_, ?_⟩
  · intro z hz
    rw [show C z = π (A.symm z.val) from OpenPartialHomeomorph.subtypeCoord_apply ..]
    exact hπ (hcenter (by rwa [hCs] at hz))
  · intro u hu
    have hu' : ι u ∈ A.source := by rwa [hCt] at hu
    exact OpenPartialHomeomorph.coe_subtypeCoord_symm_apply A.symm
      {x | asymptoticConeRadius hc x = 1} ⟨z₀⟩ ι π @hι @hslice
      (fun v _ ↦ hπι v) (continuous_subtypeVal.add continuous_const) hπc (hz := hu')

end TauCeti
