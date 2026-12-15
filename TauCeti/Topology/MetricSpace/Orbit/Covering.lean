/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Orbit.Quotient

/-!
# Distance near a locally injective orbit projection

For an isometric group action, injectivity of the orbit projection on a neighborhood
of a point implies that it preserves distance from that point nearby. No injectivity
at other orbits is required. In particular this applies at every point when the
orbit projection is a covering map, allowing continuous lifts of quotient
isometries to be compared metrically upstairs.
-/

public section

open Filter Set
open scoped Topology

namespace Set.InjOn

variable {X G : Type*} [PseudoMetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]
  {U : Set X} {x : X}

/-- An orbit projection injective on a neighborhood preserves distances from its center nearby. -/
theorem eventually_dist_orbitRel_mk_eq
    (hi : U.InjOn (Quotient.mk (MulAction.orbitRel G X))) (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, dist (⟦y⟧ : MulAction.orbitRel.Quotient G X) ⟦x⟧ = dist y x := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine le_antisymm (MulAction.orbitRel.Quotient.dist_mk_mk_le y x)
    (le_of_not_gt fun h ↦ ?_)
  have hmem : (⟦y⟧ : MulAction.orbitRel.Quotient G X) ∈ Metric.ball ⟦x⟧ (dist y x) := h
  rw [MulAction.orbitRel.Quotient.ball_mk] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  have hzy := hi (hsub (Metric.ball_subset_ball (Metric.mem_ball.mp hy).le hz)) (hsub hy) he
  exact (Metric.mem_ball.mp hz).ne (congrArg (dist · x) hzy)

end Set.InjOn
