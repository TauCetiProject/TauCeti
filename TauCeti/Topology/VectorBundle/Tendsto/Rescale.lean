/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Limits of rescaled vectors in a real vector bundle

Let `x i → x₀` be converging points of the base of a real vector bundle `E` and `ξ i ∈ E (x i)`.
This file contains two facts about positive rescalings of the `ξ i`. They are used to show that the
pullback along a map `f` of a cone of covectors, closed in the complement of the zero section, is
again closed there when no covector of the cone is conormal to `f`
(`ContMDiffMap.isOpen_diff_covectorPullback`).

* `Bundle.exists_tendsto_mk_smul`: if the model fibre is finite-dimensional (or just proper), then
  nonzero vectors `ξ i` can be rescaled by positive factors so as to converge, along an
  ultrafilter, to a nonzero vector over `x₀`. This is the compactness of the unit sphere.
* `Bundle.exists_pos_tendsto_and_eq_smul`: if `ξ i → ξ₀ ≠ 0` and `c i • ξ i → η₀ ≠ 0` with
  `c i ≥ 0`, then the factors `c i` converge to some `t > 0`, and `η₀ = t • ξ₀`. So the ray through
  a limit is the limit of the rays.
-/

public section

open Filter
open scoped Topology

namespace Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} {x : ι → B} {x₀ : B} {ξ : ∀ i, E (x i)}

/-- **Rescaling nonzero vectors to a nonzero limit.** Let the points `x i` converge to `x₀` along
an ultrafilter and let `ξ i ∈ E (x i)` be nonzero vectors of a real vector bundle with proper model
fibre. Then there are positive factors `c i` such that `c i • ξ i` converges in the total space to
a nonzero vector over `x₀`. -/
theorem exists_tendsto_mk_smul [ProperSpace F] {𝒰 : Ultrafilter ι} (hx : Tendsto x 𝒰 (𝓝 x₀))
    (hξ : ∀ᶠ i in 𝒰, ξ i ≠ 0) :
    ∃ (c : ι → ℝ) (ξ₀ : E x₀), (∀ᶠ i in 𝒰, 0 < c i) ∧ ξ₀ ≠ 0 ∧
      Tendsto (fun i ↦ TotalSpace.mk' F (x i) (c i • ξ i)) 𝒰 (𝓝 (TotalSpace.mk' F x₀ ξ₀)) := by
  set e := trivializationAt F E x₀
  have h₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E x₀
  -- Divide by the norm of the fibre coordinate `u i` of `ξ i`, to land in the unit sphere.
  set u : ι → F := fun i ↦ e.continuousLinearMapAt ℝ (x i) (ξ i)
  have hu : ∀ᶠ i in 𝒰, u i ≠ 0 := by
    filter_upwards [hξ, hx (e.open_baseSet.mem_nhds h₀)] with i hi hib h
    exact hi (by simpa [u, h] using (e.symmL_continuousLinearMapAt (R := ℝ) hib (ξ i)).symm)
  have hmem : ∀ᶠ i in 𝒰, ‖u i‖⁻¹ • u i ∈ Metric.sphere (0 : F) 1 :=
    hu.mono fun i hi ↦ by simp [norm_smul, hi]
  obtain ⟨w, hw, hlim⟩ := (isCompact_sphere (0 : F) 1).exists_tendsto_of_eventually_mem hmem
  have hcoord : e.continuousLinearMapAt ℝ x₀ (e.symmL ℝ x₀ w) = w :=
    e.continuousLinearMapAt_symmL h₀ w
  refine ⟨fun i ↦ ‖u i‖⁻¹, e.symmL ℝ x₀ w, hu.mono fun i hi ↦ by positivity, fun h ↦ ?_,
    (e.tendsto_mk_nhds_mk_iff ℝ h₀).2 ⟨hx, ?_⟩⟩
  · rw [h, map_zero] at hcoord
    simp [← hcoord] at hw
  · simp only [hcoord, map_smul]
    exact hlim

/-- **The ray through a limit is the limit of the rays.** Let `ξ i` and their nonnegative multiples
`c i • ξ i` both converge in the total space of a real vector bundle, to nonzero vectors `ξ₀` and
`η₀` over the same point. Then the factors `c i` converge to a positive number `t`, and
`η₀ = t • ξ₀`. -/
theorem exists_pos_tendsto_and_eq_smul {l : Filter ι} [l.NeBot] {c : ι → ℝ} {ξ₀ η₀ : E x₀}
    (hξ : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i)) l (𝓝 (TotalSpace.mk' F x₀ ξ₀)))
    (hcξ : Tendsto (fun i ↦ TotalSpace.mk' F (x i) (c i • ξ i)) l (𝓝 (TotalSpace.mk' F x₀ η₀)))
    (hc : ∀ᶠ i in l, 0 ≤ c i) (hξ₀ : ξ₀ ≠ 0) (hη₀ : η₀ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ Tendsto c l (𝓝 t) ∧ η₀ = t • ξ₀ := by
  set e := trivializationAt F E x₀
  have h₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E x₀
  have hinj : Function.Injective (e.continuousLinearMapAt ℝ x₀) :=
    Function.LeftInverse.injective (g := e.symmL ℝ x₀) (e.symmL_continuousLinearMapAt h₀)
  rw [e.tendsto_mk_nhds_mk_iff ℝ h₀] at hξ hcξ
  have hu₀ : e.continuousLinearMapAt ℝ x₀ ξ₀ ≠ 0 := (map_ne_zero_iff _ hinj).2 hξ₀
  have hw₀ : e.continuousLinearMapAt ℝ x₀ η₀ ≠ 0 := (map_ne_zero_iff _ hinj).2 hη₀
  -- Where the coordinate of `ξ i` is nonzero, `c i` is the quotient of the norms.
  have hlim : Tendsto c l (𝓝 (‖e.continuousLinearMapAt ℝ x₀ η₀‖ /
      ‖e.continuousLinearMapAt ℝ x₀ ξ₀‖)) := by
    refine (hcξ.2.norm.div hξ.2.norm (norm_ne_zero_iff.2 hu₀)).congr' ?_
    filter_upwards [hc, hξ.2.eventually_ne hu₀] with i hi hui
    rw [Pi.div_apply, map_smul, norm_smul, Real.norm_of_nonneg hi,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hui)]
  refine ⟨_, by positivity, hlim, hinj ?_⟩
  rw [map_smul]
  exact tendsto_nhds_unique hcξ.2 (by simpa only [map_smul] using hlim.smul hξ.2)

end Bundle
