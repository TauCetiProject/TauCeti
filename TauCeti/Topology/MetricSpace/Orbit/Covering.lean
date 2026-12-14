/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Orbit.Quotient
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Distance near a point of an orbit covering

For an isometric group action, local injectivity of the orbit projection implies
that it preserves distance from each point on a neighborhood of that point.
In particular this applies when the orbit projection is a covering map. It allows
continuous lifts of quotient isometries to be compared metrically upstairs.
-/

public section

open Filter Set
open scoped Topology

namespace MulAction.orbitRel.Quotient

variable {X G : Type*} [PseudoMetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- A locally injective orbit projection preserves distances from each point nearby. -/
theorem eventually_dist_mk_eq
    (hp : IsLocallyInjective (Quotient.mk (MulAction.orbitRel G X))) (x : X) :
    ∀ᶠ y in 𝓝 x, dist (⟦y⟧ : MulAction.orbitRel.Quotient G X) ⟦x⟧ = dist y x := by
  obtain ⟨U, ho, hx, hi⟩ := hp x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine le_antisymm (dist_mk_mk_le y x) (le_of_not_gt fun h ↦ ?_)
  have hmem : (⟦y⟧ : MulAction.orbitRel.Quotient G X) ∈ Metric.ball ⟦x⟧ (dist y x) := h
  rw [ball_mk] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  have hzy := hi (hsub (Metric.ball_subset_ball (Metric.mem_ball.mp hy).le hz)) (hsub hy) he
  exact (Metric.mem_ball.mp hz).ne (congrArg (dist · x) hzy)

end MulAction.orbitRel.Quotient
