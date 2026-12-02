/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Factorial series in an adic ring

If an ideal `I` contains a nonzero natural number `q`, then `n!` belongs to `I^k` once
`q^k ≤ n`. Consequently, factorial-weighted series with arbitrary coefficients converge in
complete rings with the `I`-adic topology. In particular this applies to the logarithmic
series written using divided powers in a completed period envelope, including at `q = 2`.
-/

public section

open Filter Topology

namespace IsAdic

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- Factorial multiples of an arbitrary sequence tend to zero in an adic ring whose defining
ideal contains a nonzero natural number. The coefficients need no boundedness assumption. -/
theorem tendsto_natCast_factorial_mul [TopologicalSpace R] (hI : IsAdic I)
    {q : ℕ} (hq : q ≠ 0) (hqI : (q : R) ∈ I) (a : ℕ → R) :
    Tendsto (fun n ↦ (n.factorial : R) * a n) atTop (𝓝 0) := by
  refine hI.hasBasis_nhds_zero.tendsto_right_iff.mpr fun k _ ↦ ?_
  filter_upwards [eventually_ge_atTop (q ^ k)] with n hn
  exact (I ^ k).mul_mem_right _ (I.natCast_factorial_mem_pow hq hqI hn)

/-- In a complete adic ring whose defining ideal contains a nonzero natural number,
every factorial-weighted series is summable. -/
theorem summable_natCast_factorial_mul [UniformSpace R] [IsUniformAddGroup R]
    [CompleteSpace R] (hI : IsAdic I) {q : ℕ} (hq : q ≠ 0) (hqI : (q : R) ∈ I)
    (a : ℕ → R) : Summable (fun n ↦ (n.factorial : R) * a n) := by
  have : NonarchimedeanRing R := hI ▸ I.nonarchimedean
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ hI.tendsto_natCast_factorial_mul hq hqI a)

end IsAdic
