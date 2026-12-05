/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Infinite sums of restricted power series controlled by the Gauss norm

Over a complete seminormed ring, summable Gauss norms ensure summability in every coefficient.
Over any normed ring, the coefficientwise `tsum`s of such a family of restricted series form a
restricted series. For complete coefficients this is the convergence statement behind
successive-approximation arguments, taking the place of completeness of the restricted-series
space for the Gauss norm. Over an ultrametric normed ring, it suffices for the Gauss norms at a
nonnegative radius to tend to zero along the cofinite filter, without absolute summability of
those real norms or completeness. Over a complete ultrametric ring at a positive radius, the
coefficient families are summable by `summable_coeff_of_tendsto_gaussNorm_zero`.

## Main results

* `TauCeti.PowerSeries.summable_norm_coeff_of_summable_gaussNorm`: coefficient-norm summability
  over seminormed rings from summable Gauss norms.
* `TauCeti.PowerSeries.summable_coeff_of_summable_gaussNorm`: coefficient summability over
  complete seminormed rings from summable Gauss norms.
* `TauCeti.PowerSeries.summable_coeff_of_tendsto_gaussNorm_zero`: coefficient summability over
  complete ultrametric rings from cofinite Gauss-norm decay.
* `TauCeti.PowerSeries.isRestricted_mk_tsum_coeff`: restricted coefficientwise sums over normed
  rings from summable Gauss norms.
* `TauCeti.PowerSeries.isRestricted_mk_tsum_coeff_of_tendsto_gaussNorm_zero`: restricted
  coefficientwise sums over ultrametric normed rings from cofinite Gauss-norm decay.
-/

public section

namespace TauCeti.PowerSeries

open Filter
open scoped Topology

section SeminormedRing

variable {R : Type*} [SeminormedRing R] {c : ℝ}
  {ι : Type*} {a : ι → PowerSeries R}

/-- Summable Gauss norms give summable coefficient norms in every degree over a seminormed
ring, without any completeness assumption. -/
theorem summable_norm_coeff_of_summable_gaussNorm (hc : 0 < c)
    (ha : ∀ k, (a k).HasGaussNorm norm c)
    (hs : Summable fun k ↦ (a k).gaussNorm norm c) (i : ℕ) :
    Summable fun k ↦ ‖(a k).coeff i‖ := by
  refine (hs.mul_right (c ^ i)⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hc i)]
  exact PowerSeries.le_gaussNorm norm c _ (ha k) i

variable [CompleteSpace R]

/-- Over a complete seminormed ring, a family of power series with summable Gauss norms has
summable coefficients in every degree. -/
theorem summable_coeff_of_summable_gaussNorm (hc : 0 < c)
    (ha : ∀ k, (a k).HasGaussNorm norm c)
    (hs : Summable fun k ↦ (a k).gaussNorm norm c) (i : ℕ) :
    Summable fun k ↦ (a k).coeff i :=
  (summable_norm_coeff_of_summable_gaussNorm hc ha hs i).of_norm

variable [IsUltrametricDist R]

/-- Over a complete ultrametric seminormed ring, a family of power series with finite Gauss
norms tending to zero along the cofinite filter has summable coefficients in every degree. -/
theorem summable_coeff_of_tendsto_gaussNorm_zero (hc : 0 < c)
    (ha : ∀ k, (a k).HasGaussNorm norm c)
    (hs : Tendsto (fun k ↦ (a k).gaussNorm norm c) cofinite (𝓝 0)) (i : ℕ) :
    Summable fun k ↦ (a k).coeff i := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using hs.mul_const (c ^ i)⁻¹)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hc i)]
  exact PowerSeries.le_gaussNorm norm c _ (ha k) i

end SeminormedRing

variable {R : Type*} [NormedRing R] {c : ℝ}
  {ι : Type*} {a : ι → PowerSeries R}

/-- The coefficientwise `tsum`s of restricted power series with summable Gauss norms form a
restricted power series over any normed ring.

Over a complete ring, `summable_coeff_of_summable_gaussNorm` ensures that these are sums of the
corresponding coefficient families. The restrictedness estimate itself does not require
completeness. -/
theorem isRestricted_mk_tsum_coeff (hc : 0 < c) (ha : ∀ k, (a k).IsRestricted c)
    (hs : Summable fun k ↦ (a k).gaussNorm norm c) :
    (PowerSeries.mk fun i ↦ ∑' k, (a k).coeff i).IsRestricted c := by
  have hsum (i) : Summable fun k ↦ ‖(a k).coeff i‖ :=
    summable_norm_coeff_of_summable_gaussNorm (R := R) hc
      (fun k ↦ hasGaussNorm_of_isRestricted (ha k)) hs i
  have hlimit : Tendsto (fun i ↦ ∑' k, ‖(a k).coeff i‖ * c ^ i) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs
      (fun k ↦ (PowerSeries.isRestricted_iff' c (a k)).mp (ha k))
      (.of_forall fun i k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hc.le i))]
        exact PowerSeries.le_gaussNorm norm c _ (hasGaussNorm_of_isRestricted (ha k)) i)
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ ?_) hlimit
  rw [PowerSeries.coeff_mk, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsum i)) (pow_nonneg hc.le i)

variable [IsUltrametricDist R]

/-- Over an ultrametric normed ring, the coefficientwise `tsum`s of restricted power series at a
nonnegative radius form a restricted power series whenever their Gauss norms tend to zero along
the cofinite filter. Unlike absolute summability of the real Gauss norms, this is the convergence
criterion intrinsic to an ultrametric norm, and the restrictedness estimate itself does not
require completeness. Over a complete ring at a positive radius, the coefficient families are
summable by `summable_coeff_of_tendsto_gaussNorm_zero`. -/
theorem isRestricted_mk_tsum_coeff_of_tendsto_gaussNorm_zero (hc : 0 ≤ c)
    (ha : ∀ k, (a k).IsRestricted c)
    (hs : Tendsto (fun k ↦ (a k).gaussNorm norm c) cofinite (𝓝 0)) :
    (PowerSeries.mk fun i ↦ ∑' k, (a k).coeff i).IsRestricted c := by
  rw [PowerSeries.isRestricted_iff']
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hfin : {k | ε / 2 ≤ (a k).gaussNorm norm c}.Finite := by
    simpa only [eventually_cofinite, not_lt] using hs.eventually (gt_mem_nhds (half_pos hε))
  have hF : ∀ᶠ i in atTop, ∀ k ∈ hfin.toFinset, ‖(a k).coeff i‖ * c ^ i < ε / 2 :=
    (Finset.eventually_all _).mpr fun k _ ↦
      ((PowerSeries.isRestricted_iff' c (a k)).mp (ha k)).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hF
  refine ⟨N, fun i hi ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hc i)),
    PowerSeries.coeff_mk]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  by_cases hsum : Summable fun k ↦ (a k).coeff i
  · have hbound (k : ι) : ‖(a k).coeff i‖ * c ^ i ≤ ε / 2 := by
      by_cases hk : k ∈ hfin.toFinset
      · exact (hN i hi k hk).le
      · have hlt : (a k).gaussNorm norm c < ε / 2 := by simpa [hfin] using hk
        exact (PowerSeries.le_gaussNorm norm c _ (hasGaussNorm_of_isRestricted (ha k)) i).trans
          hlt.le
    have hclosed : IsClosed {x : R | ‖x‖ * c ^ i ≤ ε / 2} :=
      isClosed_le (continuous_norm.mul continuous_const) continuous_const
    exact hclosed.mem_of_tendsto hsum.hasSum <| Eventually.of_forall fun s ↦ by
      simpa only [Set.mem_ofPred_eq, map_sum] using
        norm_coeff_sum_mul_pow_le s a i (half_pos hε).le fun k _ ↦ hbound k
  · simp [tsum_eq_zero_of_not_summable hsum, (half_pos hε).le]

end TauCeti.PowerSeries
