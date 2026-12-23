/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Infinite products of rescaled power series over an ordered field

A power series `F` with constant coefficient one and `F(X) = Z(r X) F(r X)` is the limit of the
partial products of `∏_{i ≥ 1} Z(rⁱ X)`, when the powers of `r` tend to zero
(`PowerSeries.WithPiTopology.tendsto_prod_range_rescale_pow`). Over an archimedean ordered field, if
`0 ≤ r < 1` and `Z` has nonnegative coefficients, the product converges unconditionally. This is
kept apart from the general file on the coefficientwise topology because it needs the limits of
geometric sequences in ordered fields.

## Main results

* `PowerSeries.WithPiTopology.hasProd_rescale_pow_of_nonneg`: `F(X) = ∏_{i ≥ 1} Z(rⁱ X)`.
-/

public section

open Finset
open scoped Topology PowerSeries.WithPiTopology

namespace PowerSeries.WithPiTopology

/-- **Infinite products from a scaling equation, with nonnegative coefficients.** Let `r` be
between `0` and `1` in an archimedean ordered field. If `Z` has nonnegative coefficients, `F` has
constant coefficient one and `F(X) = Z(r X) F(r X)`, then `F(X) = ∏_{i ≥ 1} Z(rⁱ X)`, the product
converging unconditionally for the coefficientwise topology. -/
theorem hasProd_rescale_pow_of_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] [TopologicalSpace K] [OrderTopology K] {r : K} {F Z : K⟦X⟧} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hF : constantCoeff F = 1) (hZ0 : ∀ n, 0 ≤ coeff n Z)
    (h : F = rescale r Z * rescale r F) :
    HasProd (fun i : ℕ ↦ rescale (r ^ (i + 1)) Z) F := by
  classical
  have hZ : constantCoeff Z = 1 := by simpa [hF] using (congrArg constantCoeff h).symm
  have hlim := (tendsto_iff_coeff_tendsto K _ _ _).mp <| tendsto_prod_range_rescale_pow
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) hF h
  -- The coefficients of the finite products are nonnegative and increase with the set of factors.
  have hnonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ coeff n (∏ i ∈ s, rescale (r ^ (i + 1)) Z) := by
    induction s using Finset.induction_on generalizing n with
    | empty => rw [prod_empty, coeff_one]; split_ifs <;> simp
    | insert i s hi ih =>
      rw [prod_insert hi, coeff_mul]
      exact sum_nonneg fun p _ ↦ mul_nonneg
        (by rw [coeff_rescale]; exact mul_nonneg (by positivity) (hZ0 _)) (ih _)
  have hmono (n : ℕ) : Monotone fun s : Finset ℕ ↦
      coeff n (∏ i ∈ s, rescale (r ^ (i + 1)) Z) := fun s t hst ↦ by
    dsimp only
    rw [← prod_sdiff hst, coeff_mul]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ ↦ mul_nonneg (hnonneg _ _)
      (hnonneg _ _)) (mem_antidiagonal (a := ((0, n) : ℕ × ℕ)).mpr (zero_add n)))
    simp [map_prod, hZ]
  rw [HasProd, tendsto_iff_coeff_tendsto]
  intro n
  have hrange : Monotone fun N ↦ coeff n (∏ i ∈ range N, rescale (r ^ (i + 1)) Z) :=
    (hmono n).comp range_mono
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ .of_forall fun s ↦ ?_⟩
  · obtain ⟨N, hN⟩ := ((hlim n).eventually_const_lt ha).exists
    filter_upwards [Filter.eventually_ge_atTop (range N)] with s hs
    exact hN.trans_le (hmono n hs)
  · obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    exact ((hmono n hN).trans (hrange.ge_of_tendsto (hlim n) N)).trans_lt ha

end PowerSeries.WithPiTopology
