/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.VectorBundle.Splitting

/-!
# Fibrewise linear isometries are embeddings of total spaces

Let `W` and `E` be vector bundles over the same base whose fibres are inner product spaces over
`𝕜 = ℝ` or `ℂ`, with `W` of finite rank, and let `ι x : W x →ₗᵢ[𝕜] E x` be fibrewise linear
isometries, continuous as a map of total spaces. Then this map of total spaces is a topological
embedding (`Continuous.isEmbedding_totalSpaceMk_linearIsometry`): a family of vectors of `W` is
continuous as soon as its image under `ι` is.

As a section of the Hom bundle, `ι` is continuous (`TauCeti.continuous_hom_bundle_iff`) and
injective at every point, so near every point of the base it has a left inverse which is a
Hom-bundle section continuous there (`ContinuousOn.exists_continuousOn_clm_bundle_leftInverse`).
Applied fibrewise, this left inverse is continuous near the image of every point.

This is used to read the frames of a subbundle, such as the orthogonal complement of a unit normal
field, inside the frames of the ambient bundle.
-/

public section

noncomputable section

open Bundle Filter Topology Module

open TauCeti

namespace Continuous

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F'] {W : B → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace 𝕜 (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {ι : ∀ x, W x →ₗᵢ[𝕜] E x}

/-- A continuous fibrewise linear isometry `ι` has, near the image of each point, a continuous left
inverse on total spaces: a left inverse of `ι` as a section of the Hom bundle, continuous near the
base point (`ContinuousOn.exists_continuousOn_clm_bundle_leftInverse`), applied fibrewise. -/
private theorem exists_leftInverse_continuousAt_totalSpaceMk_linearIsometry
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))
    (v₀ : TotalSpace F' W) :
    ∃ L : TotalSpace F E → TotalSpace F' W, ContinuousAt L ⟨v₀.proj, ι v₀.proj v₀.snd⟩ ∧
      ∃ U ∈ 𝓝 v₀.proj, ∀ v : TotalSpace F' W, v.proj ∈ U → L ⟨v.proj, ι v.proj v.snd⟩ = v := by
  have : CompleteSpace F' := FiniteDimensional.completeSpace 𝕜 F'
  have : FiniteDimensional 𝕜 (W v₀.proj) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F' W v₀.proj).symm.toLinearEquiv.finiteDimensional
  -- `ι` is a continuous section of the Hom bundle, injective at the base point of `v₀`, so it has a
  -- left inverse `t` which is a Hom-bundle section continuous on a neighbourhood `U`.
  have hιc := (continuous_hom_bundle_iff fun x ↦ (ι x).toContinuousLinearMap).2 hι
  obtain ⟨U, hU, t, ht, htι⟩ := hιc.continuousOn.exists_continuousOn_clm_bundle_leftInverse
    univ_mem (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain
      (ι v₀.proj).injective)
  refine ⟨fun u ↦ ⟨u.proj, t u.proj u.snd⟩, ?_, U, hU, fun v hv ↦ ?_⟩
  · exact ContinuousAt.clm_bundle_apply ((ht.continuousAt hU).comp_of_eq
      (FiberBundle.continuous_proj F E).continuousAt rfl) continuousAt_id
  · exact congrArg (TotalSpace.mk v.proj) (ContinuousLinearMap.ext_iff.1 (htι v.proj hv) v.snd)

/-- **A continuous fibrewise linear isometry is an embedding of total spaces.** For fibrewise
linear isometries `ι x : W x → E x` from a finite-rank bundle, continuous on total spaces, the map
`⟨x, w⟩ ↦ ⟨x, ι x w⟩` is a topological embedding. -/
theorem isEmbedding_totalSpaceMk_linearIsometry
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E)) :
    IsEmbedding fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E) := by
  refine ⟨Topology.isInducing_iff_nhds.2 fun v₀ ↦ le_antisymm (hι.tendsto v₀).le_comap ?_,
    fun v v' h ↦ ?_⟩
  · obtain ⟨L, hL, U₀, hU₀, hLT⟩ :=
      hι.exists_leftInverse_continuousAt_totalSpaceMk_linearIsometry v₀
    intro U hU
    -- Near the image of `v₀`, `L` inverts `ι` and sends the image into `U`.
    refine ⟨L ⁻¹' U ∩ TotalSpace.proj ⁻¹' U₀, inter_mem
      (hL.preimage_mem_nhds (by rwa [hLT v₀ (mem_of_mem_nhds hU₀)]))
      ((FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds hU₀),
      fun v hv ↦ ?_⟩
    simpa [hLT v hv.2] using hv.1
  · -- Fibrewise injectivity of `ι`.
    obtain ⟨x, w⟩ := v
    obtain ⟨x', w'⟩ := v'
    obtain rfl : x = x' := congrArg TotalSpace.proj h
    exact congrArg (TotalSpace.mk x) ((ι x).injective (TotalSpace.mk_inj.1 h))
end Continuous
