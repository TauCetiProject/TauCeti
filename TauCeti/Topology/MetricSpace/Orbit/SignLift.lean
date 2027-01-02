/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Orbit.IntUnits
public import TauCeti.Topology.Algebra.GroupAction.Quotient.IntUnits

/-!
# Continuity of maps to finite isometric quotients

For a normed real vector space, a map into vectors modulo sign is continuous exactly when
its magnitude is continuous and it admits continuous local lifts wherever it is nonzero.
Indeed the only vector fixed by negation is zero, and distance to its orbit is the norm
by `MulAction.orbitRel.Quotient.dist_mk_mk_eq_min_neg`.

For general finite groups, test distances to orbits with nontrivial stabilizer and require
local lifts at free orbits. For sign actions the distance tests run over fixed points.
At a two-element orbit the lift can start at either prescribed representative.
-/

public section

open Set Topology MulAction


namespace TauCeti.MulAction

variable {G M X : Type*} [TopologicalSpace M] [MetricSpace X]

/-- For finite isometric actions, continuity amounts to continuity of distances to
orbits with nontrivial stabilizer and the existence of continuous local lifts elsewhere. -/
theorem continuous_iff_dist_and_local_lift [Group G] [Finite G] [MulAction G X]
    [IsIsometricSMul G X] {v : M → orbitRel.Quotient G X} :
    Continuous v ↔
      (∀ x : X, stabilizer G x ≠ ⊥ → Continuous fun y ↦ dist (v y) ⟦x⟧) ∧
      ∀ p : M, ∀ x : X, v p = ⟦x⟧ → stabilizer G x = ⊥ →
        ∃ U ∈ 𝓝 p, ∃ f : M → X, f p = x ∧ ContinuousOn f U ∧ ∀ y ∈ U, v y = ⟦f y⟧ := by
  constructor
  · exact fun hv ↦ ⟨fun _ _ ↦ hv.dist continuous_const,
      fun _ _ ↦ hv.exists_continuousOn_lift_of_stabilizer_eq_bot⟩
  rintro ⟨hd, hl⟩
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨x, hx⟩ := Quotient.exists_rep (v p)
  by_cases h : stabilizer G x ≠ ⊥
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hx, dist_self] using (hd x h).tendsto p
  · obtain ⟨U, hU, f, -, hf, he⟩ := hl p x hx.symm (not_ne_iff.mp h)
    have hc := (continuous_quot_mk (r := orbitRel G X)).continuousAt.comp
      (hf.continuousAt hU)
    exact hc.congr (Filter.eventually_of_mem hU fun y hy ↦ (he y hy).symm)

/-- Continuity of a two-valued map is detected by distances to fixed orbits and
continuous local lifts at the remaining orbits. -/
theorem continuous_iff_dist_and_local_lift_intUnits [MulAction ℤˣ X]
    [IsIsometricSMul ℤˣ X] {v : M → orbitRel.Quotient ℤˣ X} :
    Continuous v ↔
      (∀ x : X, (-1 : ℤˣ) • x = x → Continuous fun y ↦ dist (v y) ⟦x⟧) ∧
      ∀ p : M, ∀ x : X, v p = ⟦x⟧ → (-1 : ℤˣ) • x ≠ x →
        ∃ U ∈ 𝓝 p, ∃ f : M → X, f p = x ∧ ContinuousOn f U ∧ ∀ y ∈ U, v y = ⟦f y⟧ := by
  simpa only [stabilizer_intUnits_eq_bot_iff, ne_eq, not_not] using
    (continuous_iff_dist_and_local_lift (v := v))

end TauCeti.MulAction
