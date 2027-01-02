/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Ball coverage by images in metric spaces

A lower distance bound on a compact closed ball forces its open ball's image to contain a
controlled preconnected ball. If a map sends an open ball to an open set and the closed ball to a
closed set, or more generally the closure of the image of the open ball lies in the image of the
closed ball, a preconnected set meeting the image of the open ball and missing the image of the
boundary sphere lies in the image of the open ball (`IsPreconnected.subset_image_ball`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* `IsPreconnected.subset_image_ball` is ported from `Novikov/Microbundle/Germ.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to a pseudometric source and an arbitrary target.
-/

public section

open Metric Set

/-- Suppose `k` maps the open ball `ball x r` to an open set whose closure lies in the image of the
closed ball. If a preconnected set meets the image of the open ball and misses the image of the
sphere, then it lies in the image of the open ball. -/
theorem IsPreconnected.subset_image_ball {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {s : Set F} (hs : IsPreconnected s) {k : E → F} {x : E} {r : ℝ}
    (hopen : IsOpen (k '' ball x r)) (hclosure : closure (k '' ball x r) ⊆ k '' closedBall x r)
    (hmeet : (s ∩ k '' ball x r).Nonempty) (hsphere : ∀ z ∈ sphere x r, k z ∉ s) :
    s ⊆ k '' ball x r := by
  refine hs.subset_of_closure_inter_subset hopen hmeet fun v ⟨hv, hvs⟩ => ?_
  have hv' := hclosure hv
  rw [← ball_union_sphere, image_union] at hv'
  rcases hv' with h | ⟨z, hz, rfl⟩
  · exact h
  · exact absurd hvs (hsphere z hz)

namespace TauCeti

/-- A continuous open map with a lower distance bound covers the corresponding
preconnected ball whenever the closed domain ball is compact. -/
theorem ball_subset_image_of_mul_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [T2Space Y] {f : X → Y} {x : X} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hK : IsCompact (closedBall x r))
    (hf : ContinuousOn f (closedBall x r)) (hopen : IsOpen (f '' ball x r))
    (hlower : ∀ y ∈ closedBall x r, a * dist y x ≤ dist (f y) (f x))
    (hconn : IsPreconnected (ball (f x) (a * r))) :
    ball (f x) (a * r) ⊆ f '' ball x r := by
  have hclosure : closure (f '' ball x r) ⊆ f '' closedBall x r :=
    closure_minimal (image_mono ball_subset_closedBall) (hK.image_of_continuousOn hf).isClosed
  refine hconn.subset_image_ball hopen hclosure
    ⟨f x, mem_ball_self (mul_pos ha hr), mem_image_of_mem f (mem_ball_self hr)⟩ fun z hz h => ?_
  have := hlower z (sphere_subset_closedBall hz)
  rw [mem_sphere.mp hz] at this
  exact (mem_ball.mp h).not_ge this

end TauCeti
