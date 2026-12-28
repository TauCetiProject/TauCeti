/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric

/-!
# The copy of a Riemannian bundle carrying its own metric

Let `V` be a vector bundle whose fibres carry inner products, and let `g` be a continuous Riemannian
metric on `V` consisting of these inner products. The copy `TauCeti.WithFiberMetric g` of `V` has
the same fibres with the same inner products, but its norm is built from `g`. The identity of the
fibres is a linear isometric equivalence onto the copy
(`TauCeti.WithFiberMetric.toWithFiberMetricₗᵢ`), and these form a bundle map continuous in charts
(`TauCeti.WithFiberMetric.isContinuousBundleMap_toWithFiberMetricₗᵢ`), as do their inverses
(`TauCeti.WithFiberMetric.isContinuousBundleMap_toWithFiberMetricₗᵢ_symm`). They transport
statements about the copy, where a metric is given as data, to the fibre norms of `V`.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti.WithFiberMetric

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (g : ContinuousRiemannianMetric F V) (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫_ℝ)

/-- The identity of the fibre over `x`, as a linear isometric equivalence onto the copy carrying the
metric `g`, when `g` consists of the inner products of the fibres. -/
def toWithFiberMetricₗᵢ (x : B) : V x ≃ₗᵢ[ℝ] WithFiberMetric g x :=
  (toWithFiberMetric g x).toLinearEquiv.isometryOfInner fun v w ↦
    (inner_toWithFiberMetric g x v w).trans (hg x v w)

@[simp]
theorem toWithFiberMetricₗᵢ_apply (x : B) (v : V x) :
    toWithFiberMetricₗᵢ g hg x v = toWithFiberMetric g x v :=
  (rfl)

@[simp]
theorem toWithFiberMetricₗᵢ_symm_apply (x : B) (v : WithFiberMetric g x) :
    (toWithFiberMetricₗᵢ g hg x).symm v = (toWithFiberMetric g x).symm v :=
  (rfl)

/-- The isometries of the fibres onto the copy carrying `g` are a bundle map continuous in
charts. -/
theorem isContinuousBundleMap_toWithFiberMetricₗᵢ :
    IsContinuousBundleMap ℝ F F id
      fun x ↦ (toWithFiberMetricₗᵢ g hg x).toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous
    ((continuous_totalSpaceMk_toWithFiberMetric_iff g
      (p := fun p : TotalSpace F V ↦ p.proj) (s := fun p ↦ p.snd)).2 continuous_id)

/-- The inverse isometries, from the copy carrying `g` to the fibres, are a bundle map continuous in
charts. -/
theorem isContinuousBundleMap_toWithFiberMetricₗᵢ_symm :
    IsContinuousBundleMap ℝ F F id
      fun x ↦ (toWithFiberMetricₗᵢ g hg x).symm.toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous
    ((continuous_totalSpaceMk_toWithFiberMetric_iff g
      (p := fun p : TotalSpace F (WithFiberMetric g) ↦ p.proj)
      (s := fun p ↦ (toWithFiberMetric g p.proj).symm p.snd)).1 (by
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        exact continuous_id))

end TauCeti.WithFiberMetric
