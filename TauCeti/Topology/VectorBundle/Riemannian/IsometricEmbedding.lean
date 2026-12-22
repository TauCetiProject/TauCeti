/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Fibrewise linear isometries are embeddings of total spaces

Let `W` and `E` be vector bundles over the same base whose fibres are inner product spaces over
`𝕜 = ℝ` or `ℂ`, with `W` of finite rank and `E` with a continuous fibre norm
(`TauCeti.ContinuousFiberNorm`), and let `ι x : W x →ₗᵢ[𝕜] E x` be fibrewise linear isometries,
continuous as a map of total spaces. Then this map of total spaces is a topological embedding
(`Continuous.isEmbedding_totalSpaceMk_linearIsometry`): a family of vectors of `W` is continuous as
soon as its image under `ι` is.

Near a point of the base, a local orthonormal frame `τ` of `W` reads a vector `w` of `W` through its
coordinates `⟪τ eᵢ, w⟫ = ⟪ι (τ eᵢ), ι w⟫`, which are inner products in `E` and hence continuous
functions of `ι w`. This gives a left inverse of `ι` which is continuous near the image of every
point. In particular the fibre norms of `W` are continuous too, being those of `E` read through `ι`.

This is used to read the frames of a subbundle, such as the orthogonal complement of a unit normal
field, inside the frames of the ambient bundle.
-/

public section

noncomputable section

open Bundle Filter Topology Module
open scoped InnerProductSpace

open TauCeti

namespace Continuous

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F'] {W : B → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace 𝕜 (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {ι : ∀ x, W x →ₗᵢ[𝕜] E x}

/-- A continuous fibrewise linear isometry `ι` has, near the image of each point, a continuous left
inverse on total spaces: near the base point, it applies a local orthonormal frame `τ` of `W` to the
inner products of a vector of `E` with the images under `ι` of the frame vectors. -/
private theorem exists_leftInverse_continuousAt_totalSpaceMk_linearIsometry
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))
    (v₀ : TotalSpace F' W) :
    ∃ L : TotalSpace F E → TotalSpace F' W, ContinuousAt L ⟨v₀.proj, ι v₀.proj v₀.snd⟩ ∧
      ∀ v : TotalSpace F' W, L ⟨v.proj, ι v.proj v.snd⟩ = v := by
  -- The fibre norms of `W` are those of `E` read through `ι`, so they are continuous.
  have : ContinuousFiberNorm F' W :=
    ⟨((ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp hι).congr fun v ↦
      (ι v.proj).norm_map v.snd⟩
  -- A local orthonormal frame `τ` of `W` near the base point of `v₀`.
  let e := trivializationAt F' W v₀.proj
  let c := Module.finBasisOfFinrankEq 𝕜 F' (rfl : finrank 𝕜 F' = finrank 𝕜 F')
  let b := EuclideanSpace.basisFun (Fin (finrank 𝕜 F')) 𝕜
  let τ := e.orthonormalFrameAt c b
  -- The coordinates in `τ` of the vector of `W` attached to a vector `u` of `E`.
  let coords : TotalSpace F E → EuclideanSpace 𝕜 (Fin (finrank 𝕜 F')) := fun u ↦
    ∑ i, ⟪ι u.proj (τ u.proj (b i)), u.snd⟫_𝕜 • b i
  refine ⟨fun u ↦ ⟨u.proj, τ u.proj (coords u)⟩, ?_, fun v ↦ ?_⟩
  swap
  · obtain ⟨x, w⟩ := v
    refine congrArg (TotalSpace.mk x) ?_
    simp only [coords, LinearIsometry.inner_map_map]
    rw [← (τ x).eq_symm_apply]
    exact ((τ x).symm_apply_eq_sum_inner b w).symm
  -- Over the base set of `e`, the frame `τ` is continuous and the coordinates are inner products of
  -- continuous families in `E`.
  have hU : TotalSpace.proj ⁻¹' e.baseSet ∈ 𝓝 (⟨v₀.proj, ι v₀.proj v₀.snd⟩ : TotalSpace F E) :=
    (e.open_baseSet.preimage (FiberBundle.continuous_proj F E)).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' v₀.proj)
  have hframe : ContinuousOn (fun u : TotalSpace F E ↦
      (⟨u.proj, τ u.proj⟩ : OrthonormalFrameBundle 𝕜 F' W (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F')))))
      (TotalSpace.proj ⁻¹' e.baseSet) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((e.continuous_orthonormalFrame c b).comp
      (((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).subtype_mk
        fun u ↦ u.property)).congr
      fun u ↦ by simp [τ, Trivialization.orthonormalFrameAt_of_mem e c b u.property]
  have hcoords : ContinuousOn coords (TotalSpace.proj ⁻¹' e.baseSet) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hτi : ContinuousOn (fun u : TotalSpace F E ↦
        (⟨u.proj, ι u.proj (τ u.proj (b i))⟩ : TotalSpace F E)) (TotalSpace.proj ⁻¹' e.baseSet) :=
      hι.comp_continuousOn ((e.continuousOn_totalSpaceMk_orthonormalFrameAt c b (b i)).comp
        (FiberBundle.continuous_proj F E).continuousOn fun _ hu ↦ hu)
    exact (ContinuousOn.inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) hτi continuousOn_id).smul
      (continuousOn_const (c := b i))
  exact (OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp_continuousOn
    (hframe.prodMk hcoords)).continuousAt hU

/-- **A continuous fibrewise linear isometry is an embedding of total spaces.** For fibrewise
linear isometries `ι x : W x → E x` from a finite-rank bundle into a bundle with continuous fibre
norm, continuous on total spaces, the map `⟨x, w⟩ ↦ ⟨x, ι x w⟩` is a topological embedding. -/
theorem isEmbedding_totalSpaceMk_linearIsometry
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E)) :
    IsEmbedding fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E) := by
  refine ⟨Topology.isInducing_iff_nhds.2 fun v₀ ↦ le_antisymm (hι.tendsto v₀).le_comap ?_,
    fun v v' h ↦ ?_⟩
  · obtain ⟨L, hL, hLT⟩ := hι.exists_leftInverse_continuousAt_totalSpaceMk_linearIsometry v₀
    intro U hU
    exact ⟨L ⁻¹' U, hL.preimage_mem_nhds (by rwa [hLT]), fun v hv ↦ by simpa [hLT] using hv⟩
  · obtain ⟨L, -, hLT⟩ := hι.exists_leftInverse_continuousAt_totalSpaceMk_linearIsometry v
    exact (hLT v).symm.trans ((congrArg L h).trans (hLT v'))

end Continuous
