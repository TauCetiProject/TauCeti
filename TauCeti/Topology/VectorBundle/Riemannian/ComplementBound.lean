/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Complementary.Projection

/-!
# Uniformly bounded projections onto complementary bundle subspaces

Let `E` be a continuous Riemannian vector bundle with finite-dimensional model fibre, and let
`V x` and `W x` be complementary subspaces of the fibres over the points `x` of a compact set
`Λ`, whose carriers are closed over `Λ`. Then the projections onto `V x` along `W x` are bounded
by one constant for all `x ∈ Λ` (`TauCeti.BundleSubspace.exists_norm_projection_le`).

Near each point `x₀ ∈ Λ`, the projection in the trivialization at `x₀` is continuous
(`TauCeti.BundleSubspace.continuousAt_projectionInCoordinates`), so its norm is bounded near
`x₀`, and the coordinate maps of this trivialization and their inverses have norms bounded near
`x₀` (`eventually_norm_trivializationAt_lt`, `eventually_norm_symmL_trivializationAt_lt`). This
bounds the fibre projections near `x₀`, and compactness of `Λ` makes the bound uniform.

## Main results

* `TauCeti.BundleSubspace.exists_norm_projection_le`: the uniform bound.
-/

public section

open Bundle Filter Set Topology

namespace TauCeti.BundleSubspace

variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {Λ : Set B} (V W : ∀ x : Λ, Submodule ℝ (E (x : B))) (hcompl : ∀ x, IsCompl (V x) (W x))
  (hV : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} | v.val.snd ∈ V ⟨v.val.proj, v.property⟩})
  (hW : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} | v.val.snd ∈ W ⟨v.val.proj, v.property⟩})

include hV hW in
/-- Near each indexing point, the projections onto the first subspace are bounded by one
constant: read them in the trivialization at that point. -/
private theorem exists_eventually_norm_projection_le (x₀ : Λ) :
    ∃ C, 0 < C ∧ ∀ᶠ x : Λ in 𝓝 x₀, ∀ u : E (x : B),
      ‖(V x).projection (W x) (hcompl x) u‖ ≤ C * ‖u‖ := by
  set e := trivializationAt F E (x₀ : B)
  have hx₀ : (x₀ : B) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hc : Tendsto ((↑) : Λ → B) (𝓝 x₀) (𝓝 x₀) := continuous_subtypeVal.continuousAt
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_norm_trivializationAt_lt F E (x₀ : B)
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_norm_symmL_trivializationAt_lt F E (x₀ : B)
  set R := ‖projectionInCoordinates V W hcompl e x₀‖ + 1
  have hP : ∀ᶠ x in 𝓝 x₀, ‖projectionInCoordinates V W hcompl e x‖ < R :=
    (continuousAt_projectionInCoordinates V W hcompl hV hW e hx₀).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  refine ⟨C₂ * R * C₁, by positivity, ?_⟩
  filter_upwards [hc.eventually h₁, hc.eventually h₂, hP,
    hc.eventually (e.open_baseSet.mem_nhds hx₀)] with x hx₁ hx₂ hxP hxe u
  calc ‖(V x).projection (W x) (hcompl x) u‖
      = ‖e.symmL ℝ x (projectionInCoordinates V W hcompl e x (e.continuousLinearMapAt ℝ x u))‖ := by
        rw [symmL_projectionInCoordinates_apply V W hcompl e hxe, projection_apply,
          e.symmL_continuousLinearMapAt hxe]
    _ ≤ C₂ * (R * (C₁ * ‖u‖)) := by
        refine ((e.symmL ℝ x).le_opNorm _).trans (mul_le_mul hx₂.le ?_ (norm_nonneg _) hC₂.le)
        refine ((projectionInCoordinates V W hcompl e x).le_opNorm _).trans
          (mul_le_mul hxP.le ?_ (norm_nonneg _) (by positivity))
        exact ((e.continuousLinearMapAt ℝ x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hx₁.le (norm_nonneg _))
    _ = C₂ * R * C₁ * ‖u‖ := by ring

include hV hW in
/-- **Uniformly bounded projections.** Over a compact set `Λ`, the projections onto `V x` along
a complementary `W x` are bounded by one constant for all `x ∈ Λ`, when both families have
closed carriers over `Λ`. -/
theorem exists_norm_projection_le (hΛ : IsCompact Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ u : E (x : B), ‖(V x).projection (W x) (hcompl x) u‖ ≤ C * ‖u‖ := by
  have : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛ
  refine isCompact_univ.induction_on
    (p := fun s : Set Λ ↦ ∃ C, 0 < C ∧ ∀ x ∈ s, ∀ u : E (x : B),
      ‖(V x).projection (W x) (hcompl x) u‖ ≤ C * ‖u‖)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hst hx)⟩)
    (fun s t ⟨C, hC, hs⟩ ⟨D, _, ht⟩ ↦ ⟨max C D, lt_max_of_lt_left hC, ?_⟩) ?_ |>.imp
      fun C ⟨hC, h⟩ ↦ ⟨hC, fun x ↦ h x (mem_univ x)⟩
  · rintro x (hx | hx) u
    · exact (hs x hx u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (ht x hx u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x₀ _
    obtain ⟨C, hC, h⟩ := exists_eventually_norm_projection_le V W hcompl hV hW x₀
    exact ⟨{x | ∀ u : E (x : B), ‖(V x).projection (W x) (hcompl x) u‖ ≤ C * ‖u‖},
      mem_nhdsWithin_of_mem_nhds h, C, hC, fun x hx ↦ hx⟩

end TauCeti.BundleSubspace
