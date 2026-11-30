/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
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

open Metric Set Topology unitInterval

namespace TauCeti.AmbientIsotopy

private theorem exists_push_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : E} {r : ℝ} (hr : 0 < r) (hq : q ∈ ball p r) :
    ∃ Φ : AmbientIsotopy E, Φ.final p = q ∧
      ∀ t y, y ∉ closedBall p r → Φ.toContinuousMap (t, y) = y := by
  let μ : E → ℝ := fun w ↦ ‖w‖ / r
  have hμ : Continuous μ := continuous_norm.div_const r
  have hμ₀ (w : E) : 0 ≤ μ w := div_nonneg (norm_nonneg _) hr.le
  have hv (w : E) (a : ℝ) (ha : 0 < a) : μ (w + a • (q - p)) < μ w + a := by
    change ‖w + a • (q - p)‖ / r < ‖w‖ / r + a
    have hd : ‖q - p‖ < r := by simpa only [mem_ball, dist_eq_norm] using hq
    apply (div_lt_iff₀ hr).2
    calc
      ‖w + a • (q - p)‖ ≤ ‖w‖ + a * ‖q - p‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha] using norm_add_le w (a • (q - p))
      _ < ‖w‖ + a * r := by gcongr
      _ = (‖w‖ / r + a) * r := by rw [add_mul, div_mul_cancel₀ _ hr.ne']
  let Φ := AmbientIsotopy.push μ p (q - p) hμ hμ₀ hv
  refine ⟨Φ, ?_, fun t y hy ↦ ?_⟩
  · rw [AmbientIsotopy.push_final_apply]
    simp [μ]
  · apply AmbientIsotopy.push_apply_of_one_le hμ hμ₀ hv _ t
    change 1 ≤ ‖y - p‖ / r
    apply (le_div_iff₀ hr).2
    have hn : ¬ ‖y - p‖ ≤ r := by
      simpa only [mem_closedBall, dist_eq_norm] using hy
    simpa only [one_mul] using le_of_not_ge hn

/-- Every point of an open subset of a finite-dimensional topological manifold has a
neighborhood to which the point can be moved by ambient isotopies, all supported in a single
compact subset of the prescribed open set. -/
theorem exists_supported_pointMotion
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {V : Set M} (hV : IsOpen V) {p : M} (hp : p ∈ V) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
        ∀ q ∈ U, ∃ Φ : AmbientIsotopy M, Φ.final p = q ∧
          ∀ t x, x ∉ K → Φ.toContinuousMap (t, x) = x := by
  let e := chartAt E p
  have ep : p ∈ e.source := mem_chart_source E p
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have hpW : e p ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source ep, by simpa only [mem_preimage, e.left_inv ep] using hp⟩
  obtain ⟨s, hs, hsW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hpW)
  let B := closedBall (e p) (s / 2)
  have hBW : B ⊆ e.target ∩ e.symm ⁻¹' V :=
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
  have hj_apply (y : e.target) : j y = e.symm y := rfl
  have hKr : K ⊆ range j := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hBt hy⟩, hj_apply _⟩
  refine ⟨U, hU, ⟨ep, mem_ball_self (by positivity)⟩, K, hK, ?_, fun q hq ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hBW hy).2
  obtain ⟨Φ, hΦp, hfix⟩ := exists_push_closedBall (by positivity : 0 < s / 2) hq.2
  have hinv (t : I) (y : E) : Φ.toContinuousMap (t, y) ∈ e.target ↔ y ∈ e.target := by
    constructor
    · intro h
      by_contra hy
      rw [hfix t y (fun hB ↦ hy (hBt hB))] at h
      exact hy h
    · intro h
      by_contra hy
      have hf := hfix t (Φ.toContinuousMap (t, y)) (fun hB ↦ hy (hBt hB))
      have he : y = Φ.toContinuousMap (t, y) := (Φ.isHomeomorph_apply t).injective hf.symm
      exact hy (he ▸ h)
  let Φt := Φ.restrict e.target hinv
  obtain ⟨Ψ, hΨ, hΨfix⟩ := exists_extend_of_isOpenEmbedding hj hK.isClosed hKr Φt fun t y hy ↦ by
    apply Subtype.ext
    rw [AmbientIsotopy.coe_restrict_apply]
    exact hfix t y (fun hB ↦ hy ⟨y, hB, (hj_apply y).symm⟩)
  refine ⟨Ψ, ?_, hΨfix⟩
  let y : e.target := ⟨e p, e.map_source ep⟩
  have hy : j y = p := (hj_apply y).trans (e.left_inv ep)
  rw [← hy, AmbientIsotopy.final_apply, hΨ, hj_apply, AmbientIsotopy.coe_restrict_apply,
    ← AmbientIsotopy.final_apply, hΦp]
  exact e.left_inv hq.1

end TauCeti.AmbientIsotopy
