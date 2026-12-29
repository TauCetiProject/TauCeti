/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric

/-!
# Pullbacks of continuous Riemannian bundles

The fibres of the pullback `f *ᵖ E` of a vector bundle `E` along a continuous map `f` carry the
inner products of the fibres of `E` (`Bundle.Pullback.instInnerProductSpace`). This file shows that
these inner products depend continuously on the base point when those of `E` do: the pullback of
a continuous Riemannian bundle is a continuous Riemannian bundle
(`Bundle.Pullback.instIsContinuousRiemannianBundle`). A continuous family `g` of bilinear forms
defining the inner products of `E` pulls back to the family `x ↦ g (f x)`; in the pulled-back
chart at `x₀` it reads, near `x₀`, as `g` does in the chart of `E` at `f x₀`
(`ContinuousLinearMap.inCoordinates_pullback_of_mem₂`).

For the inclusion of an open subset `U` of a manifold, this makes the restrictions of Riemannian
bundles to `U` continuous Riemannian bundles, as needed to compare inner products and integrals of
sections over `U` with those over the whole manifold.
-/

public section

open Bundle ContinuousLinearMap Filter
open scoped Topology

namespace Bundle.Pullback

variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  {K : Type*} [FunLike K X B] [ContinuousMapClass K X B]

section BilinearForm

variable [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Pulling back a continuous section of the bundle of real bilinear forms preserves continuity.
The coordinate argument comes from `Bundle.Pullback.instIsContinuousRiemannianBundle`. -/
theorem continuous_bilinearForm (f : K) (g : ∀ b, E b →L[ℝ] E b →L[ℝ] ℝ)
    (hg : Continuous fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b)) :
    let E' := (f : X → B) *ᵖ E
    Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun x ↦ E' x →L[ℝ] E' x →L[ℝ] ℝ) x (g (f x)) := by
  dsimp only
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hc := (hg.continuousAt (x := f x₀)).comp (map_continuous f).continuousAt
  rw [continuousAt_hom_bundle] at hc ⊢
  refine ⟨continuousAt_id, hc.2.congr ?_⟩
  have hmem := (trivializationAt F E (f x₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (f x₀))
  filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds hmem] with x hx
  exact (inCoordinates_pullback_of_mem₂ f x₀ x (g (f x)) hx hx).symm

end BilinearForm

/-- The pullback of a continuous Riemannian bundle along a continuous map, with the fibre inner
products of the original bundle, is a continuous Riemannian bundle. -/
instance instIsContinuousRiemannianBundle [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [h : IsContinuousRiemannianBundle F E] (f : K) :
    IsContinuousRiemannianBundle F ((f : X → B) *ᵖ E) := by
  obtain ⟨g, hg, hgi⟩ := h.exists_continuous
  exact ⟨⟨fun x ↦ g (f x), continuous_bilinearForm f g hg, fun x v w ↦ hgi (f x) v w⟩⟩

end Bundle.Pullback

namespace Bundle.ContinuousRiemannianMetric

open TauCeti

variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type*} [FunLike K X B] [ContinuousMapClass K X B]
  (g : ContinuousRiemannianMetric F E) (f : K)

/-- Pull back a chosen metric on an ordinary real bundle by evaluating it at the image point.
The continuity proof is adapted from `Bundle.Pullback.instIsContinuousRiemannianBundle`. -/
def pullback : ContinuousRiemannianMetric F ((f : X → B) *ᵖ E) where
  inner x := g.inner (f x)
  symm x := g.symm (f x)
  pos x := g.pos (f x)
  isVonNBounded x := g.isVonNBounded (f x)
  continuous := Bundle.Pullback.continuous_bilinearForm f g.inner g.continuous

/-- The inner product of the pulled-back metric is the original one at the image point. -/
@[simp]
theorem pullback_inner (x : X) (u v : ((f : X → B) *ᵖ E) x) :
    (g.pullback f).inner x u v = g.inner (f x) u v :=
  (rfl)

/-- The identity of the underlying vector space preserves the inner product of a pullback fibre. -/
noncomputable def pullbackIsometry (x : X) :
    WithFiberMetric (g.pullback f) x ≃ₗᵢ[ℝ] WithFiberMetric g (f x) := by
  let e : WithFiberMetric (g.pullback f) x ≃ₗ[ℝ] WithFiberMetric g (f x) :=
    LinearEquiv.refl ℝ (E (f x))
  exact e.isometryOfInner fun u v ↦ by
    rw [WithFiberMetric.inner_eq, WithFiberMetric.inner_eq]
    exact (pullback_inner g f x u v).symm

/-- The real linear equivalence underlying the pullback isometry is the identity. -/
@[simp]
theorem pullbackIsometry_toLinearEquiv (x : X) :
    (g.pullbackIsometry f x).toLinearEquiv = LinearEquiv.refl ℝ (E (f x)) :=
  (rfl)

/-- The pullback isometry preserves the underlying vector. -/
theorem pullbackIsometry_apply (x : X) (v : WithFiberMetric (g.pullback f) x) :
    g.pullbackIsometry f x v = v :=
  (rfl)

/-- The inverse of the pullback isometry preserves the underlying vector. -/
theorem pullbackIsometry_symm_apply (x : X) (v : WithFiberMetric g (f x)) :
    (g.pullbackIsometry f x).symm v = v :=
  (rfl)

end Bundle.ContinuousRiemannianMetric
