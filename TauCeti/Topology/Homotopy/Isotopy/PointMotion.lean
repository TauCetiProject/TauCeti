/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Data.Set.Function
import TauCeti.Topology.Homotopy.Isotopy.Push
import TauCeti.Topology.Homotopy.Isotopy.Restrict
import TauCeti.Topology.Homotopy.Isotopy.Extend

/-!
# Supported point motion in a topological chart

A small radial push in a model ball moves the chart center to any sufficiently close point.
Restrict the push to the chart target and extend the resulting ambient isotopy by the identity.
This is the topological point-moving construction behind the homogeneity lemma
(Milnor, *Topology from the Differentiable Viewpoint*, §4).
-/

public section

open Metric Set Topology

namespace TauCeti.AmbientIsotopy

/-- A point of a finite-dimensional Hausdorff topological manifold can be moved to each point
of an open neighborhood by an ambient isotopy fixing the complement of a common compact subset
of the prescribed neighborhood. -/
theorem exists_final_eq_of_mem_nhds
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {V : Set M} {p : M} (hV : V ∈ 𝓝 p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
        ∀ q ∈ U, ∃ Φ : AmbientIsotopy M, Φ.final p = q ∧
          ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  obtain ⟨W, hWV, hWopen, hp⟩ := mem_nhds_iff.1 hV
  let e := chartAt E p
  have ep : p ∈ e.source := mem_chart_source E p
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hWopen
  have hpW : e p ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source ep, by simpa only [mem_preimage, e.left_inv ep] using hp⟩
  obtain ⟨s, hs, hsW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hpW)
  let B := closedBall (e p) (s / 2)
  have hBW : B ⊆ e.target ∩ e.symm ⁻¹' W :=
    (closedBall_subset_ball (by linarith)).trans hsW
  have hBt : B ⊆ e.target := hBW.trans inter_subset_left
  let K := e.symm '' B
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hBt)
  let U := e.source ∩ e ⁻¹' ball (e p) (s / 2)
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  let j : e.target → M := Subtype.val ∘ e.toHomeomorphSourceTarget.symm
  have hj : IsOpenEmbedding j :=
    e.open_source.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.symm.isOpenEmbedding
  have hj_apply (y : e.target) : j y = e.symm y := by simp [j]
  have hKr : K ⊆ range j := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hBt hy⟩, hj_apply _⟩
  refine ⟨U, hU, ⟨ep, mem_ball_self (by positivity)⟩, K, hK, ?_, fun q hq ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hWV (hBW hy).2
  obtain ⟨Φ, hΦp, hfix⟩ := exists_final_eq_of_mem_ball hq.2
  let Φt := Φ.restrict e.target fun t ↦
    (Φ.isHomeomorph_apply t).injective.apply_mem_iff_of_eq_self (hfix t) hBt
  obtain ⟨Ψ, hΨ, hΨfix⟩ := hj.exists_ambientIsotopy_extend hK.isClosed hKr Φt fun t y hy ↦ by
    apply Subtype.ext
    rw [AmbientIsotopy.coe_restrict_apply]
    exact hfix t y (fun hB ↦ hy ⟨y, hB, (hj_apply y).symm⟩)
  refine ⟨Ψ, ?_, hΨfix⟩
  let y : e.target := ⟨e p, e.map_source ep⟩
  have hy : j y = p := (hj_apply y).trans (e.left_inv ep)
  -- Read through the chart, the extended isotopy ends where the radial push does.
  have hΨp : Ψ.final p = e.symm (Φ.final (e p)) := by
    conv_lhs => rw [← hy]
    rw [final_apply, hΨ, hj_apply, coe_restrict_apply, final_apply]
  exact hΨp.trans (hΦp ▸ e.left_inv hq.1)

end TauCeti.AmbientIsotopy
