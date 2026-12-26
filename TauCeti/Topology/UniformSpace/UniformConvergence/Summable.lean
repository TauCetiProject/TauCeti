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
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.MetricSpace.Pseudo.Basic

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
  have hlim (x : α) (hx : x ∈ s) : Tendsto (f · x) atTop (𝓝 (limUnder atTop (f · x))) :=
    (TauCeti.cauchySeq_of_eventually_dist_le_of_summable hu
      (hf.mono fun _ h ↦ h x hx)).tendsto_limUnder
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine TauCeti.tendstoUniformlyOn_of_dist_le (tendsto_sum_nat_add u) ?_
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  simpa only [zero_add] using dist_le_tsum_of_dist_le_of_tendsto₀ (f := fun k ↦ f (k + n) x)
    (fun k ↦ u (k + n))
    (fun k ↦ by simpa only [Nat.succ_add] using hN (k + n) (hn.trans (Nat.le_add_left n k)) x hx)
    ((summable_nat_add_iff n).2 hu) ((hlim x hx).comp (tendsto_add_atTop_nat n))
