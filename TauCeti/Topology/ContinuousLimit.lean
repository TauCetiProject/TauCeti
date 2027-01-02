/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed

/-!
# Continuity of limits which stabilise

A map which near every point agrees with one member of a sequence of continuous maps is
continuous. Here the index from which on it agrees is bounded by a continuous real function.

## Main results

* `TauCeti.continuous_of_forall_le_eq`: continuity of a stabilising limit.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

namespace TauCeti

/-- Suppose `F n` is continuous for every `n`, `b` is continuous, and `f x = F n x` whenever
`b x ≤ n`. Then `f` is continuous. -/
theorem continuous_of_forall_le_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ℕ → X → Y} {f : X → Y} (hF : ∀ n, Continuous (F n)) {b : X → ℝ} (hb : Continuous b)
    (h : ∀ (n : ℕ) x, b x ≤ n → f x = F n x) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (b x)
  refine (hF n).continuousAt.congr ?_
  filter_upwards [(isOpen_lt hb continuous_const).mem_nhds hn] with y hy
  exact (h n y (le_of_lt hy)).symm

end TauCeti
