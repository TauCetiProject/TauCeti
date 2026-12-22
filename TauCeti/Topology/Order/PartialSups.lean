/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PartialSups
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Running maxima of sublinear sequences

If a real sequence `f` grows sublinearly, `f n / n → 0`, then so do its running maxima
`partialSups f n = max (f 0) … (f n)`. This lets a sublinear bound valid at each index be used
uniformly over all indices up to `n`, as in binomial expansions.

## Main results

* `Filter.Tendsto.partialSups_div`: `f n / n → 0` implies `partialSups f n / n → 0`.
-/

public section

open Filter Topology

namespace Filter.Tendsto

/-- The running maxima of a sublinear real sequence are sublinear: if `f n / n → 0`, then
`partialSups f n / n → 0`. -/
theorem partialSups_div {f : ℕ → ℝ} (hf : Tendsto (fun n => f n / n) atTop (𝓝 0)) :
    Tendsto (fun n => partialSups f n / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |partialSups f K| / ε)
  refine ⟨max (max N K) 1, fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.2
  -- Beyond `K` the terms are below `ε / 2 * n`; up to `K` they are below `partialSups f K`.
  have hup : partialSups f n ≤ |partialSups f K| + ε / 2 * n := by
    obtain ⟨j, hjn, hj⟩ := exists_partialSups_eq f n
    rw [hj]
    rcases le_or_gt j K with hjK | hjK
    · have := le_partialSups_of_le f hjK
      have := le_abs_self (partialSups f K)
      have : 0 ≤ ε / 2 * n := by positivity
      linarith
    · have hj0 : (0 : ℝ) < j := by exact_mod_cast (Nat.zero_le K).trans_lt hjK
      have h := hK j hjK.le
      rw [Real.dist_eq, sub_zero, abs_lt, div_lt_iff₀ hj0] at h
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      nlinarith [abs_nonneg (partialSups f K)]
  have hlow := hK n hn.1.2
  rw [Real.dist_eq, sub_zero, abs_lt] at hlow
  have hC : 2 * |partialSups f K| / ε < n := hN.trans_le (by exact_mod_cast hn.1.1)
  rw [div_lt_iff₀ hε] at hC
  rw [Real.dist_eq, sub_zero, abs_lt, lt_div_iff₀ hn0, div_lt_iff₀ hn0]
  constructor
  · have := le_partialSups f n
    have := (lt_div_iff₀ hn0).1 hlow.1
    nlinarith
  · nlinarith

end Filter.Tendsto
