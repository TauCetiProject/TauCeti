/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.RingTheory.PowerSeries.NormCoeff

/-!
# Absolutely convergent products of power series over a complete normed ring

Let `f i` be a family of power series over a complete seminormed commutative ring. If the
coefficients of `X ^ n` in the `f i` are absolutely summable for each `n`, then the product
`∏ (1 + f i)` converges unconditionally for the coefficientwise topology. In contrast with the
criteria through the orders of the `f i`, which hold for every topology on the coefficients, this
applies to products such as `∏_{r ≥ 1} (1 - uʳ X)` with `0 < ‖u‖ < 1`, whose factors do not tend
to `1` in the `(X)`-adic topology.

## Main results

* `PowerSeries.WithPiTopology.multipliable_one_add_of_summable_norm_coeff`: the convergence
  criterion.
-/

public section

open Finset
open scoped PowerSeries.WithPiTopology

namespace PowerSeries.WithPiTopology

/-- **Absolutely convergent products of power series.** Over a complete seminormed commutative
ring, if for each `n` the coefficients of `X ^ n` in the series `f i` are absolutely summable, then
the product of the `1 + f i` converges unconditionally for the coefficientwise topology. -/
theorem multipliable_one_add_of_summable_norm_coeff {R ι : Type*} [SeminormedCommRing R]
    [CompleteSpace R] {f : ι → R⟦X⟧} (hf : ∀ n, Summable fun i ↦ ‖coeff n (f i)‖) :
    Multipliable (1 + f ·) := by
  refine multipliable_one_add_of_summable_prod <| (summable_iff_summable_coeff _).mpr fun n ↦ ?_
  -- The `n`-th coefficient is bounded by the sum of the norms of the coefficients up to degree `n`,
  -- which is submultiplicative.
  have hsum : Summable fun i ↦ ∑ k ∈ range (n + 1), ‖coeff k (f i)‖ :=
    summable_sum fun k _ ↦ hf k
  refine ((summable_finsetProd_of_summable_nonneg (fun i ↦ by positivity) hsum).mul_left
    ‖(1 : R)‖).of_norm_bounded fun s ↦ ?_
  exact (single_le_sum (f := fun k ↦ ‖coeff k (∏ i ∈ s, f i)‖) (fun _ _ ↦ norm_nonneg _)
    (self_mem_range_succ n)).trans (sum_range_norm_coeff_prod_le s f (n + 1))

end PowerSeries.WithPiTopology
