/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Uniqueness
import TauCeti.Topology.MetricSpace.Isometry.ClosedBall

/-!
# Uniqueness of proper marked limits

Two proper metric spaces that are marked limits of the same family at cofinal closed-ball
radii are isometric by a mark-preserving isometry. This combines compact marked uniqueness
on the balls with the isometry between the ambient spaces.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Metric
open scoped Topology

namespace TauCeti

/-- Proper marked limits of the closed balls of the same family along the same
nontrivial filter are isometric by a map preserving the marks. It suffices to
have convergence at a common cofinal sequence of radii. -/
theorem exists_isometryEquiv_of_markedGHConverges_cofinal_closedBalls
    {ι : Type*} {A : ι → Type*} [∀ i, PseudoMetricSpace (A i)] {a : ∀ i, A i}
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {x : X} {y : Y} {l : Filter ι} [l.NeBot] {R : ℕ → ℝ}
    (hR₀ : ∀ i, 0 ≤ R i) (hR : Tendsto R atTop atTop)
    (hx : ∀ k, MarkedGHConverges (fun i ↦ ⟨a i, mem_closedBall_self (hR₀ k)⟩ :
      ∀ i, closedBall (a i) (R k)) l (⟨x, mem_closedBall_self (hR₀ k)⟩ : closedBall x (R k)))
    (hy : ∀ k, MarkedGHConverges (fun i ↦ ⟨a i, mem_closedBall_self (hR₀ k)⟩ :
      ∀ i, closedBall (a i) (R k)) l (⟨y, mem_closedBall_self (hR₀ k)⟩ : closedBall y (R k))) :
    ∃ e : X ≃ᵢ Y, e x = y :=
  exists_isometryEquiv_of_cofinal_closedBall_isometryEquiv hR₀ hR fun k ↦
    (hx k).exists_isometryEquiv (hy k)

end TauCeti
