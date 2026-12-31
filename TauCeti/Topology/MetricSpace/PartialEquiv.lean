/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Logic.Equiv.PartialEquiv
import TauCeti.Topology.Separation.InvFunOn

/-!
# Partial equivalences on metric balls

A partial equivalence preserving distance from distinguished centers maps every source
closed ball in its domain into the corresponding target closed ball. If its target contains
an open ball, its inverse lifts that ball into the corresponding source closed ball.

`Set.InjOn.continuousOn_toPartialEquiv_ball_symm` gives a continuous inverse on the image of
an open ball for a map into a Hausdorff space that is continuous on the corresponding compact
closed ball and injective on the open ball, provided the images of the sphere and the open
ball are disjoint.
-/

public section

open Set Metric

namespace PartialEquiv

variable {E X : Type*} [PseudoMetricSpace E] [PseudoMetricSpace X]

/-- A radial partial equivalence maps a source closed ball in its domain into the target
closed ball of the same radius. -/
theorem mapsTo_closedBall_of_dist_eq (Φ : PartialEquiv E X) {a : E} {q : X} {r : ℝ}
    (hsource : closedBall a r ⊆ Φ.source)
    (hradial : ∀ x ∈ Φ.source, dist (Φ x) q = dist x a) :
    MapsTo Φ (closedBall a r) (closedBall q r) := by
  intro x hx
  rw [Metric.mem_closedBall, hradial x (hsource hx)]
  exact Metric.mem_closedBall.mp hx

/-- If the target of a radial partial equivalence contains a ball, that ball is covered by
the image of the source closed ball of the same radius. -/
theorem ball_subset_image_closedBall_of_dist_eq (Φ : PartialEquiv E X)
    {a : E} {q : X} {r : ℝ} (htarget : ball q r ⊆ Φ.target)
    (hradial : ∀ x ∈ Φ.source, dist (Φ x) q = dist x a) :
    ball q r ⊆ Φ '' closedBall a r := by
  intro y hy
  have hyt := htarget hy
  refine ⟨Φ.symm y, ?_, Φ.right_inv hyt⟩
  rw [Metric.mem_closedBall, ← hradial _ (Φ.map_target hyt), Φ.right_inv hyt]
  exact (Metric.mem_ball.mp hy).le

end PartialEquiv

/-- A map into a Hausdorff space that is continuous on a compact closed ball and injective on
the corresponding open ball has a continuous inverse on the image of the open ball if the images
of the sphere and the open ball are disjoint. -/
theorem Set.InjOn.continuousOn_toPartialEquiv_ball_symm {E X : Type*} [PseudoMetricSpace E]
    [Nonempty E] [TopologicalSpace X] [T2Space X] {f : E → X} {a : E} {r : ℝ}
    (hinj : InjOn f (ball a r)) (hf : ContinuousOn f (closedBall a r))
    (hcompact : IsCompact (closedBall a r)) (hdisj : Disjoint (f '' sphere a r) (f '' ball a r)) :
    ContinuousOn (hinj.toPartialEquiv f (ball a r)).symm
      (hinj.toPartialEquiv f (ball a r)).target := by
  rw [InjOn.toPartialEquiv, BijOn.toPartialEquiv_symm_apply, BijOn.toPartialEquiv_target]
  exact hf.continuousOn_invFunOn_image_of_isCompact hcompact ball_subset_closedBall hinj
    (by simpa only [closedBall_sdiff_ball] using hdisj)
