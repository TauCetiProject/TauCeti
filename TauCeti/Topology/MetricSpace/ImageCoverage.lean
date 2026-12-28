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
controlled preconnected ball.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Metric Set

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
  apply hconn.subset_of_closure_inter_subset hopen
    ⟨f x, mem_ball_self (mul_pos ha hr), mem_image_of_mem f (mem_ball_self hr)⟩
  rintro _ ⟨hmem, hz⟩
  obtain ⟨y, hyK, rfl⟩ := hclosure hmem
  exact mem_image_of_mem f ((mul_lt_mul_iff_right₀ ha).mp ((hlower y hyK).trans_lt hz))

end TauCeti
