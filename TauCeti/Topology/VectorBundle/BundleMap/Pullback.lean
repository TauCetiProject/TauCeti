/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.Pullback

/-!
# The canonical bundle map onto a pullback bundle

The fibre at `y` of the pullback `f *ᵖ E` of a bundle `E → M` along a map `f : N → M` is the fibre
`E (f y)`. The identities of these fibres (`Bundle.Pullback.fiberₗᵢ`) form a fibrewise isometric
bundle map from `E` to `f *ᵖ E` covering `f`. When `f` is continuous this bundle map is continuous
in charts (`TauCeti.isContinuousBundleMap_pullback`); applied to a section `s` of `E` it gives the
pulled-back section `y ↦ s (f y)`.
-/

public section

noncomputable section

open Bundle Set

namespace Bundle.Pullback

variable (𝕜 : Type*) [NormedField 𝕜] {M N : Type*} {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]

/-- The fibre of the pullback bundle `f *ᵖ E` at `y` is the fibre `E (f y)`; this is the identity of
that fibre, as a linear isometry. -/
def fiberₗᵢ (f : N → M) (y : N) : E (f y) →ₗᵢ[𝕜] (f *ᵖ E) y where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The canonical isometry onto the fibre of a pullback bundle does not change the vector. -/
@[simp]
theorem fiberₗᵢ_apply (f : N → M) (y : N) (v : E (f y)) : fiberₗᵢ (E := E) 𝕜 f y v = v :=
  (rfl)

end Bundle.Pullback

namespace TauCeti

variable (𝕜 : Type*) {M N : Type*} (F : Type*) [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [TopologicalSpace N] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (E : M → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- The canonical bundle map onto a pullback bundle, covering the base map and equal to the identity
on each fibre, is continuous in charts. -/
theorem isContinuousBundleMap_pullback (f : C(N, M)) :
    IsContinuousBundleMap 𝕜 F F (E := E) (E' := (f : N → M) *ᵖ E) f
      fun y ↦ (Pullback.fiberₗᵢ (E := E) 𝕜 f y).toContinuousLinearMap := by
  refine isContinuousBundleMap_iff.2 fun e _ e' he' v ↦ ?_
  obtain ⟨e₁, he₁, rfl⟩ := he'.out
  -- In the pullback of a chart `e₁`, the chart expression is that of the identity of `E` between
  -- `e` and `e₁`, composed with `f`.
  have h := ((isContinuousBundleMap_iff.1 (isContinuousBundleMap_id 𝕜 F E) e e₁ v).comp
    f.continuous.continuousOn (mapsTo_preimage f _))
  rw [preimage_id, preimage_inter] at h
  rw [Trivialization.pullback_baseSet]
  refine h.congr fun y _ ↦ ?_
  rw [LinearIsometry.coe_toContinuousLinearMap, Pullback.fiberₗᵢ_apply]
  -- The right side is the value at `f y` of the chart expression of the identity of `E`. The fibre
  -- of the pullback bundle at `y` is `E (f y)` only after unfolding, so `rw` cannot be used here.
  exact DFunLike.congr_fun (e₁.continuousLinearMapAt_pullback (𝕜 := 𝕜) f y) (e.symmL 𝕜 (f y) v)

end TauCeti
