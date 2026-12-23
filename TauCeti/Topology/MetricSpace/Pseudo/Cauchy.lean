/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Cauchy criteria from objective values

A sequence is Cauchy if its objective values converge to a reference value and, for every
`ε > 0`, a single positive gap above it works for all pairs at distance at least `ε`. A sequence
is also Cauchy if `dist (u n) (u m) ^ 2 ≤ f n - f m` for `m < n` and a bounded sequence `f`.

## Main results

* `TauCeti.cauchySeq_of_le_max_sub`: the Cauchy criterion for separated pairs.
* `TauCeti.cauchySeq_of_dist_sq_le_sub`: a sequence whose squared distances are bounded by the
  increments of a bounded sequence of reals is Cauchy.
-/

public section

open Filter Topology

namespace TauCeti

variable {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι] [SemilatticeSup ι]

/-- Suppose the objective values converge to `a`. If, for each `ε > 0`, one positive gap
above `a` bounds the maximum objective from below for every pair at distance at least `ε`,
then the sequence is Cauchy. -/
theorem cauchySeq_of_le_max_sub {u : ι → X} {g : ι → ℝ} {a : ℝ}
    (hgap : ∀ ε > 0, ∃ c > 0, ∀ n k, ε ≤ dist (u n) (u k) → c ≤ max (g n) (g k) - a)
    (hlim : Tendsto g atTop (𝓝 a)) : CauchySeq u := by
  refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  obtain ⟨c, hc, hgapc⟩ := hgap ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right a hc)))
  refine ⟨N, fun n hn k hk ↦ lt_of_not_ge fun hd ↦ ?_⟩
  have hmax : max (g n) (g k) < a + c := max_lt (hN n hn) (hN k hk)
  linarith [hgapc n k hd]

/-- A sequence with `dist (u n) (u m) ^ 2 ≤ f n - f m` for `m < n`, where the real sequence `f`
is bounded above, is Cauchy. -/
theorem cauchySeq_of_dist_sq_le_sub {u : ℕ → X} {f : ℕ → ℝ}
    (h : ∀ m n, m < n → dist (u n) (u m) ^ 2 ≤ f n - f m) (hf : BddAbove (Set.range f)) :
    CauchySeq u := by
  refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) (by positivity : 0 < ε ^ 2))
  refine ⟨M, fun n hn ↦ ?_⟩
  have hle : f n ≤ sSup (Set.range f) := le_csSup hf ⟨n, rfl⟩
  have hsq : dist (u n) (u M) ^ 2 < ε ^ 2 := by
    rcases hn.eq_or_lt with rfl | hlt
    · rw [dist_self, zero_pow two_ne_zero]
      positivity
    · linarith [h M n hlt]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end TauCeti
