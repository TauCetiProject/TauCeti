/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.VectorBundle.Splitting

/-!
# Fibrewise injective linear maps are embeddings of total spaces

Let `W` and `E` be topological vector bundles over the same base, over `𝕜 = ℝ` or `ℂ`, with
normed model fibres and `W` of finite rank, and let `ι x : W x →L[𝕜] E x` be fibrewise injective
continuous linear maps, continuous as a map of total spaces. Then this map of total spaces is a
topological embedding (`Continuous.isEmbedding_totalSpaceMk_continuousLinearMap`): a family of
vectors of `W` is continuous as soon as its image under `ι` is. In particular this holds for
fibrewise linear isometries (`Continuous.isEmbedding_totalSpaceMk_linearIsometry`).

As a section of the Hom bundle, `ι` is continuous (`TauCeti.continuous_hom_bundle_iff`) and
injective at every point, so near every point of the base it has a left inverse which is a
Hom-bundle section continuous there (`ContinuousOn.exists_continuousOn_clm_bundle_leftInverse`).
Applied fibrewise, this left inverse is continuous near the image of every point. The fibrewise
left inverse at a point is found in the model fibres, through the trivializations at that point,
so the fibres themselves need no norm.

This is used to restrict the frames of a bundle adapted to a unit section to frames of a bundle
identified with the orthogonal complements of the section, such as the tangent bundle of a boundary
inside the tangent bundle along it
(`TauCeti.OrthonormalFrameBundle.continuous_restrict_of_continuous`).
-/

public section

noncomputable section

open Bundle Filter Topology Module

open TauCeti

namespace Continuous

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [FiniteDimensional 𝕜 F']

section Topological

variable {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {W : B → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- A continuous fibrewise continuous linear map `ι`, injective at the base point of `v₀`, has near
the image of `v₀` a continuous left inverse on total spaces: a left inverse of `ι` as a section of
the Hom bundle, continuous near the base point
(`ContinuousOn.exists_continuousOn_clm_bundle_leftInverse`), applied fibrewise. -/
private theorem exists_leftInverse_continuousAt_totalSpaceMk_continuousLinearMap
    {ι : ∀ x, W x →L[𝕜] E x}
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))
    (v₀ : TotalSpace F' W) (hinj : Function.Injective (ι v₀.proj)) :
    ∃ L : TotalSpace F E → TotalSpace F' W, ContinuousAt L ⟨v₀.proj, ι v₀.proj v₀.snd⟩ ∧
      ∃ U ∈ 𝓝 v₀.proj, ∀ v : TotalSpace F' W, v.proj ∈ U → L ⟨v.proj, ι v.proj v.snd⟩ = v := by
  have : CompleteSpace F' := FiniteDimensional.completeSpace 𝕜 F'
  -- In the model fibres, `ι` at the base point of `v₀` is injective, so it has a left inverse;
  -- conjugating back by the trivializations gives a left inverse of `ι v₀.proj`.
  let eW := VectorBundle.continuousLinearEquivAt 𝕜 F' W v₀.proj
  let eE := VectorBundle.continuousLinearEquivAt 𝕜 F E v₀.proj
  have hinv : (ι v₀.proj).HasLeftInverse := by
    have h := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain
      (f := (eE : E v₀.proj →L[𝕜] F) ∘L ι v₀.proj ∘L (eW.symm : F' →L[𝕜] W v₀.proj))
      (eE.injective.comp (hinj.comp eW.symm.injective))
    refine (h.continuousLinearEquivalence_comp (g := eE.symm)).comp_continuousLinearEquivalence
      (f₀ := eW) |>.congr ?_
    ext w
    simp
  -- `ι` is a continuous section of the Hom bundle, injective at the base point of `v₀`, so it has a
  -- left inverse `t` which is a Hom-bundle section continuous on a neighbourhood `U`.
  have hιc := (continuous_hom_bundle_iff ι).2 hι
  obtain ⟨U, hU, t, ht, htι⟩ :=
    hιc.continuousOn.exists_continuousOn_clm_bundle_leftInverse univ_mem hinv
  refine ⟨fun u ↦ ⟨u.proj, t u.proj u.snd⟩, ?_, U, hU, fun v hv ↦ ?_⟩
  · exact ContinuousAt.clm_bundle_apply ((ht.continuousAt hU).comp_of_eq
      (FiberBundle.continuous_proj F E).continuousAt rfl) continuousAt_id
  · exact congrArg (TotalSpace.mk v.proj) (ContinuousLinearMap.ext_iff.1 (htι v.proj hv) v.snd)

/-- **A continuous fibrewise injective continuous linear map is an embedding of total spaces.**
For fibrewise injective continuous linear maps `ι x : W x → E x` from a finite-rank bundle,
continuous on total spaces, the map `⟨x, w⟩ ↦ ⟨x, ι x w⟩` is a topological embedding. -/
theorem isEmbedding_totalSpaceMk_continuousLinearMap {ι : ∀ x, W x →L[𝕜] E x}
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))
    (hinj : ∀ x, Function.Injective (ι x)) :
    IsEmbedding fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E) := by
  refine ⟨Topology.isInducing_iff_nhds.2 fun v₀ ↦ le_antisymm (hι.tendsto v₀).le_comap ?_,
    fun v v' h ↦ ?_⟩
  · obtain ⟨L, hL, U₀, hU₀, hLT⟩ :=
      hι.exists_leftInverse_continuousAt_totalSpaceMk_continuousLinearMap v₀ (hinj v₀.proj)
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
    exact congrArg (TotalSpace.mk x) (hinj x (TotalSpace.mk_inj.1 h))

end Topological

variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {W : B → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace 𝕜 (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- **A continuous fibrewise linear isometry is an embedding of total spaces.** For fibrewise
linear isometries `ι x : W x → E x` from a finite-rank bundle, continuous on total spaces, the map
`⟨x, w⟩ ↦ ⟨x, ι x w⟩` is a topological embedding
(`Continuous.isEmbedding_totalSpaceMk_continuousLinearMap`). -/
theorem isEmbedding_totalSpaceMk_linearIsometry {ι : ∀ x, W x →ₗᵢ[𝕜] E x}
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E)) :
    IsEmbedding fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E) :=
  isEmbedding_totalSpaceMk_continuousLinearMap (ι := fun x ↦ (ι x).toContinuousLinearMap) hι
    fun x ↦ (ι x).injective

end Continuous
