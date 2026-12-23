/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniform convergence of sequences of functions with summable increments

Mathlib's `tendstoUniformlyOn_tsum_nat_eventually` is the Weierstrass M-test for the partial sums
of a series of functions. `Summable.tendstoUniformlyOn_limUnder` is its form for a sequence of
functions with values in a complete pseudometric space, in which the distances between consecutive
functions are bounded by a summable sequence: the sequence converges uniformly to its pointwise
limit. No additive structure on the target is needed.
-/

public section

open Filter
open scoped Topology

/-- A sequence of functions with values in a complete pseudometric space, whose consecutive
distances are eventually bounded on a set `s` by a summable sequence, converges uniformly on `s` to
its pointwise limit. -/
theorem Summable.tendstoUniformlyOn_limUnder {α E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    [Nonempty E] {f : ℕ → α → E} {u : ℕ → ℝ} {s : Set α} (hu : Summable u)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ s, dist (f n x) (f (n + 1) x) ≤ u n) :
    TendstoUniformlyOn f (fun x ↦ limUnder atTop (f · x)) atTop s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  have hu' : Summable fun n ↦ u (n + N) := (summable_nat_add_iff N).2 hu
  have hd (x : α) (hx : x ∈ s) (n : ℕ) : dist (f (n + N) x) (f (n.succ + N) x) ≤ u (n + N) := by
    simpa only [Nat.succ_add] using hN (n + N) (Nat.le_add_left N n) x hx
  have hlim : ∀ x ∈ s, Tendsto (f · x) atTop (𝓝 ((fun x ↦ limUnder atTop (f · x)) x)) := fun x hx ↦
    ((cauchySeq_shift N).1 (cauchySeq_of_dist_le_of_summable _ (hd x hx) hu')).tendsto_limUnder
  generalize (fun x ↦ limUnder atTop (f · x)) = g at hlim ⊢
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [(tendsto_sum_nat_add fun n ↦ u (n + N)).eventually_lt_const hε] with n hn x hx
  rw [dist_comm]
  refine (dist_le_tsum_of_dist_le_of_tendsto _ (hd x hx) hu'
    ((hlim x hx).comp (tendsto_add_atTop_nat N)) n).trans_lt ?_
  simpa only [add_comm n] using hn
