/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Operator norms of bundle homomorphisms over a compact base

Let `V` and `W` be continuous Riemannian vector bundles over a compact space, with `V` of finite
rank. A continuous family of continuous linear maps `K b : V b → W b` is bounded in operator norm
(`TauCeti.exists_forall_opNorm_le_of_continuous_bundle`). No continuity of `b ↦ ‖K b‖` is needed:
the function `v ↦ ‖K v‖` is continuous on the closed unit disc bundle of `V`, which is compact.
-/

public section

open Bundle

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : B → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ b, NormedAddCommGroup (W b)] [∀ b, InnerProductSpace ℝ (W b)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [IsContinuousRiemannianBundle F' W]

/-- A continuous section `K` of `Hom(V, W)` is bounded in operator norm, for continuous Riemannian
bundles `V` and `W` over a compact space with `V` of finite rank. -/
theorem exists_forall_opNorm_le_of_continuous_bundle {K : ∀ b, V b →L[ℝ] W b}
    (hK : Continuous fun b ↦
      TotalSpace.mk' (F →L[ℝ] F') (E := fun b ↦ V b →L[ℝ] W b) b (K b)) :
    ∃ C, 0 ≤ C ∧ ∀ b, ‖K b‖ ≤ C := by
  have hc : Continuous fun p : TotalSpace F V ↦ ‖K p.proj p.snd‖ :=
    (continuous_norm_bundle F' W).comp ((hK.comp (FiberBundle.continuous_proj F V)).clm_bundle_apply
      (v := fun p : TotalSpace F V ↦ p.snd) continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_setOf_norm_le_bundle (F := F) (V := V)
    (continuous_const (y := (1 : ℝ)))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun b ↦ ContinuousLinearMap.opNorm_le_of_unit_norm
    (le_max_right _ _) fun v hv ↦ (le_max_left _ _).trans' ?_⟩
  simpa using hC ⟨b, v⟩ hv.le

end TauCeti
