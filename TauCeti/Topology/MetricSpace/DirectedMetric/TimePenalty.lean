/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.ForwardPair
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Compact convergence of directed costs near the time diagonal

Subtracting the penalty `max 0 (1 - n * (t - s))` preserves the reverse triangle inequality.
The perturbed costs converge uniformly exactly on sets separated from the time diagonal.
In particular this gives compact convergence but fails on a bounded set, even starting with
the Dirichlet cost. Thus uniform convergence on bounded sets in the space of directed costs
of Das, Dauvergne and Virág (*Upper tail large deviations of the directed landscape*, §1)
is strictly stronger than compact convergence.
-/

public section

open Filter Topology

namespace TauCeti

/-- Penalize short time gaps, leaving gaps of at least `1 / n` unchanged for positive `n`. -/
noncomputable def timePenalizedCost {X : Type*} [TopologicalSpace X]
    (e : C(ForwardPair X, ℝ)) (n : ℕ) : C(ForwardPair X, ℝ) where
  toFun p := e p - max 0 (1 - n * (p.val.2.2 - p.val.1.2))
  continuous_toFun := by fun_prop

variable {X : Type*} [TopologicalSpace X] {e : C(ForwardPair X, ℝ)}

/-- The penalty decreases with elapsed time, so splitting a journey only increases its cost
in penalties. -/
theorem isNegativeDirectedMetric_forwardExtension_timePenalizedCost
    (he : IsNegativeDirectedMetric (forwardExtension e)) (n : ℕ) :
    IsNegativeDirectedMetric (forwardExtension (timePenalizedCost e n)) := by
  rw [isNegativeDirectedMetric_forwardExtension_iff] at he ⊢
  intro p q r hpq hqr
  simp only [timePenalizedCost, ContinuousMap.coe_mk]
  rw [sub_add_sub_comm]
  refine sub_le_sub (he p q r hpq hqr) (le_add_of_le_of_nonneg ?_ (le_max_left _ _))
  exact max_le_max_left _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hqr.le _) (Nat.cast_nonneg _)) _)

/-- Uniform convergence is equivalent to a common positive lower bound on elapsed time. -/
theorem tendstoUniformlyOn_timePenalizedCost_iff (e : C(ForwardPair X, ℝ))
    (s : Set (ForwardPair X)) :
    TendstoUniformlyOn (fun n p ↦ timePenalizedCost e n p) e atTop s ↔
      ∃ δ > 0, ∀ p ∈ s, δ ≤ p.val.2.2 - p.val.1.2 := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h
    obtain ⟨n, hn, hn'⟩ := ((h (1 / 2) (by norm_num)).and (eventually_gt_atTop 0)).exists
    refine ⟨(1 / 2 : ℝ) / n, by positivity, fun p hp ↦ ?_⟩
    have ht := hn p hp
    rw [Real.dist_eq] at ht
    simp only [timePenalizedCost, ContinuousMap.coe_mk, sub_sub_cancel] at ht
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    have h := (le_max_right 0 (1 - n * (p.val.2.2 - p.val.1.2))).trans_lt
      ((le_abs_self _).trans_lt ht)
    linarith
  · rintro ⟨δ, hδ, hs⟩ ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop m] with n hn p hp
    have h : 1 ≤ n * (p.val.2.2 - p.val.1.2) :=
      ((div_lt_iff₀ hδ).mp hm).le.trans
        (mul_le_mul (by exact_mod_cast hn) (hs p hp) hδ.le (by positivity))
    simpa [timePenalizedCost, max_eq_left (sub_nonpos.mpr h)] using hε

/-- On compact sets the minimum elapsed time is positive. -/
theorem tendsto_timePenalizedCost (e : C(ForwardPair X, ℝ)) :
    Tendsto (timePenalizedCost e) atTop (𝓝 e) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [tendstoUniformlyOn_timePenalizedCost_iff]
  rcases K.eq_empty_or_nonempty with rfl | h
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨p, _, hmin⟩ := hK.exists_isMinOn h
    (show ContinuousOn (fun p : ForwardPair X ↦ p.val.2.2 - p.val.1.2) K by fun_prop)
  exact ⟨_, sub_pos.mpr p.property, fun q hq ↦ hmin hq⟩

/-- Even a bounded family of vertical journeys can approach the time diagonal. -/
theorem exists_isBounded_not_tendstoUniformlyOn_timePenalizedCost
    {Y : Type*} [PseudoMetricSpace Y] [Nonempty Y] (e : C(ForwardPair Y, ℝ)) :
    ∃ s : Set (ForwardPair Y), Bornology.IsBounded s ∧
      ¬ TendstoUniformlyOn (fun n p ↦ timePenalizedCost e n p) e atTop s := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let p : ForwardPair Y := ⟨((y, 0), (y, 1)), zero_lt_one⟩
  refine ⟨Metric.closedBall p 1, Metric.isBounded_closedBall, ?_⟩
  rw [tendstoUniformlyOn_timePenalizedCost_iff]
  rintro ⟨δ, hδ, hs⟩
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ zero_lt_one)
  have h := hs ⟨((y, 0), (y, t)), ht⟩ (by
    simp [Metric.mem_closedBall, Subtype.dist_eq, Prod.dist_eq, p, Real.dist_eq,
      abs_le, ht.le]
    linarith [(lt_min_iff.mp ht').2])
  exact (lt_min_iff.mp ht').1.not_ge (by simpa using h)

end TauCeti
