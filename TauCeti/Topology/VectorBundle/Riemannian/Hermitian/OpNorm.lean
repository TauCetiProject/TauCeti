/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.LocalBound

/-!
# Operator norms of bundle homomorphisms over a compact base

Let `V` and `W` be vector bundles over a compact space, over `ℝ` or `ℂ`, with continuous fibre norms
(`TauCeti.ContinuousFiberNorm`) and with `V` of finite rank; for instance continuous Riemannian
bundles, or complex bundles with continuous Hermitian metrics. A continuous family of continuous
linear maps `K b : V b → W b` is bounded in operator norm
(`TauCeti.exists_forall_opNorm_le_of_continuous_bundle`). No continuity of `b ↦ ‖K b‖` is needed: in
a trivialization of `V`, the function `(b, u) ↦ ‖K b u‖` is continuous, hence bounded for `b` near a
given point and `u` in the unit sphere of the model fibre, which is compact.
-/

public section

open Bundle Filter Set
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] [CompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace 𝕜 (V b)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContinuousFiberNorm F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : B → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace 𝕜 (W b)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [ContinuousFiberNorm F' W]

/-- A continuous section `K` of `Hom(V, W)` is bounded in operator norm, for vector bundles `V` and
`W` with continuous fibre norms over a compact space, with `V` of finite rank. -/
theorem exists_forall_opNorm_le_of_continuous_bundle {K : ∀ b, V b →L[𝕜] W b}
    (hK : Continuous fun b ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun b ↦ V b →L[𝕜] W b) b (K b)) :
    ∃ C, 0 ≤ C ∧ ∀ b, ‖K b‖ ≤ C := by
  have := FiniteDimensional.proper_rclike 𝕜 F
  -- It suffices to bound `‖K b‖` near each point `b₀`.
  suffices h : ∀ b₀, ∃ C, ∀ᶠ b in 𝓝 b₀, ‖K b‖ ≤ C by
    choose C hC using h
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun b _ ↦ hC b
    obtain ⟨A, hA⟩ := (t.finite_toSet.image C).bddAbove
    refine ⟨max A 0, le_max_right _ _, fun b ↦ ?_⟩
    obtain ⟨x, hx, hb⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact (mem_ofPred.1 hb).trans ((hA (mem_image_of_mem C hx)).trans (le_max_left _ _))
  intro b₀
  let e := trivializationAt F V b₀
  have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  have hφ : ContinuousOn (fun z : B × F ↦ ‖K z.1 (e.symm z.1 z.2)‖) (e.baseSet ×ˢ univ) :=
    (hK.comp_continuousOn continuousOn_fst).clm_bundle_apply e.continuousOn_symm
      |>.norm_bundle_of_continuousFiberNorm
  -- On the compact unit sphere `‖K b₀ (e.symm b₀ u)‖ ≤ D`, and `D + 1` is a bound near `b₀`.
  obtain ⟨D, hD⟩ := (isCompact_sphere (0 : F) 1).bddAbove_image
    (hφ.comp (Continuous.prodMk_right b₀).continuousOn fun u _ ↦ ⟨hb₀, mem_univ u⟩)
  have hsphere : ∀ᶠ b in 𝓝 b₀, ∀ u ∈ Metric.sphere (0 : F) 1, ‖K b (e.symm b u)‖ < D + 1 :=
    (isCompact_sphere (0 : F) 1).eventually_forall_of_forall_eventually fun u hu ↦
      (hφ.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds hb₀) univ_mem)).eventually
        (gt_mem_nhds ((hD (mem_image_of_mem _ hu)).trans_lt (lt_add_one D)))
  obtain ⟨M, -, hM⟩ := e.exists_eventually_norm_continuousLinearEquivAt_le 𝕜 hb₀
  refine ⟨max (D + 1) 0 * M, ?_⟩
  filter_upwards [hsphere, hM] with b hb ⟨hbe, hbM, _⟩
  let L := e.continuousLinearEquivAt 𝕜 b hbe
  have hKL : ‖K b ∘L (L.symm : F →L[𝕜] V b)‖ ≤ max (D + 1) 0 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _) fun u hu ↦
      (hb u (mem_sphere_zero_iff_norm.2 hu)).le.trans (le_max_left _ _)
  calc ‖K b‖ = ‖(K b ∘L (L.symm : F →L[𝕜] V b)) ∘L (L : V b →L[𝕜] F)‖ := by
        congr 1; ext v; simp
    _ ≤ _ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hKL hbM (norm_nonneg _) (le_max_right _ _))

end TauCeti
