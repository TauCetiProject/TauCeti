/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Topology.Compactification.OnePoint.ComplSingleton
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero

import TauCeti.Topology.Compactness.Compact

/-!
# Functions vanishing at infinity on one-point compactifications

Mathlib constructs the zero-extension
`ZeroAtInftyContinuousMap.toOnePoint : C₀(X, R) → C(OnePoint X, R)` for an `R₁` space `X`, and
`TauCeti.onePointComplSingletonHomeomorph` identifies `OnePoint {x : K // x ≠ x₀}` with any compact
Hausdorff space `K` by sending `∞` to `x₀`.

This file supplies metric, norm, and boundary behavior results for one-point compactifications:

* `ZeroAtInftyContinuousMap.range_toOnePoint`, `ZeroAtInftyContinuousMap.isometry_toOnePoint`, and
  `ZeroAtInftyContinuousMap.norm_toOnePoint`: the image of `toOnePoint` is the set of continuous
  functions vanishing at `∞`, and `toOnePoint` is an isometry preserving the supremum norm;
* `Dense.image2_toOnePoint_add_const`: if `H` is dense in `C₀(X, E)`, then the extensions of the
  elements of `H` plus constants are dense in `C(OnePoint X, E)`;
* `ZeroAtInftyContinuousMap.toContinuousMap_extendZero_complSingleton`: for compact Hausdorff
  `K`, extending `g : C₀({x : K // x ≠ x₀}, β)` by zero at `x₀` via
  `ZeroAtInftyContinuousMap.extendZero` agrees with `g.toOnePoint` precomposed with
  `(TauCeti.onePointComplSingletonHomeomorph x₀).symm`;
* `ContinuousMap.tendsto_restrict_complSingleton_cocompact`: restricting `F : C(K, β)` on a
  compact space `K` to `{x : K // x ≠ x₀}` approaches `F x₀` along the cocompact filter.
-/

public section

open Filter Function Set Topology OnePoint
open scoped ZeroAtInfty BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

section OnePoint

variable {X β E : Type*} [TopologicalSpace X] [R1Space X]

/-- The image of `ZeroAtInftyContinuousMap.toOnePoint` consists precisely of the continuous
functions on `OnePoint X` that vanish at `∞`. -/
theorem range_toOnePoint [TopologicalSpace β] [Zero β] :
    Set.range (toOnePoint : C₀(X, β) → C(OnePoint X, β)) = {g : C(OnePoint X, β) | g ∞ = 0} := by
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    exact toOnePoint_infty f
  · refine ⟨⟨g.comp ⟨(↑), OnePoint.continuous_coe⟩, ?_⟩, ?_⟩
    · rw [← coclosedCompact_eq_cocompact, ← hg]
      exact (g.continuous.tendsto ∞).comp OnePoint.tendsto_coe_infty
    · ext p
      induction p using OnePoint.rec with
      | infty => exact hg.symm
      | coe x => rfl

/-- Extension by zero to `OnePoint X` is an isometry. -/
theorem isometry_toOnePoint [PseudoMetricSpace β] [Zero β] :
    Isometry (toOnePoint : C₀(X, β) → C(OnePoint X, β)) :=
  Isometry.of_dist_eq fun f g ↦ by
    refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun p ↦ ?_) ?_
    · induction p using OnePoint.rec with
      | infty => simp [dist_nonneg]
      | coe x =>
        rw [← dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
    · rw [← dist_toBCF_eq_dist]
      exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦
        ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint) (x : OnePoint X)

/-- Extension by zero to the one-point compactification preserves the supremum norm. -/
@[simp]
theorem norm_toOnePoint [SeminormedAddCommGroup E] (f : C₀(X, E)) :
    ‖f.toOnePoint‖ = ‖f‖ :=
  isometry_toOnePoint.norm_map_of_map_zero toOnePoint_zero f

/-- If `H` is dense in `C₀(X, E)`, then the functions `f.toOnePoint + c`, with `f ∈ H` and `c` a
constant, are dense in the continuous functions on the one-point compactification. -/
theorem _root_.Dense.image2_toOnePoint_add_const [PseudoMetricSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] {H : Set C₀(X, E)} (hH : Dense H) :
    Dense (image2 (fun f c ↦ f.toOnePoint + .const (OnePoint X) c) H (univ : Set E)) := by
  rw [← image_prod]
  refine (Surjective.denseRange fun g ↦ ?_).dense_image ?_ (hH.prod dense_univ)
  · exact ⟨(g.toZeroAtInfty, g ∞), by ext x; induction x using OnePoint.rec <;> simp⟩
  · exact (isometry_toOnePoint.continuous.comp continuous_fst).add
      (ContinuousMap.continuous_const'.comp continuous_snd)

/-- Extending `g : C₀({x : K // x ≠ x₀}, β)` by zero across `x₀` via
`ZeroAtInftyContinuousMap.extendZero` agrees with `g.toOnePoint` composed with
`(TauCeti.onePointComplSingletonHomeomorph x₀).symm`. -/
theorem toContinuousMap_extendZero_complSingleton {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    (extendZero (TauCeti.isOpenEmbedding_complSingleton x₀ isClosed_singleton)
      g).toContinuousMap =
      g.toOnePoint.comp (TauCeti.onePointComplSingletonHomeomorph x₀).symm.toContinuousMap := by
  ext x
  by_cases hx : x = x₀
  · subst hx
    simp [TauCeti.onePointComplSingletonHomeomorph_symm_apply_self]
  · simp [extendZero_apply (TauCeti.isOpenEmbedding_complSingleton x₀ isClosed_singleton) g
      ⟨x, hx⟩,
      TauCeti.onePointComplSingletonHomeomorph_symm_apply_of_ne hx]

end OnePoint

end ZeroAtInftyContinuousMap

namespace ContinuousMap

/-- Restricting any `F : C(K, β)` to `{x : K // x ≠ x₀}` approaches `F x₀` along the cocompact
filter. -/
theorem tendsto_restrict_complSingleton_cocompact {K β : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace β] (F : C(K, β)) (x₀ : K) :
    Tendsto (fun x : {x : K // x ≠ x₀} ↦ F x.val) (cocompact {x : K // x ≠ x₀}) (𝓝 (F x₀)) :=
  (F.continuous.tendsto x₀).comp (TauCeti.tendsto_subtypeVal_cocompact_nhds x₀)

end ContinuousMap
