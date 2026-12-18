/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Samples.EmpiricalCdf
import TauCeti.Topology.Order.LeftRight

/-!
# The one-sample Kolmogorov–Smirnov statistic

For a measure `P` on the line with distribution function `F = ProbabilityTheory.cdf P`, and a
finite sample `x : κ → ℝ` with empirical distribution function `F_x = TauCeti.empiricalCdf x`,
the *Kolmogorov–Smirnov statistic* is

`ksStatistic P x = sup_{t ∈ ℚ} |F_x(t) - F(t)|`.

The supremum is taken over the rationals so that the statistic is visibly a countable supremum,
hence a measurable function of the sample. Both `F_x` and `F` are right continuous, so the
rational supremum is the supremum over all real `t`. For a nonempty sample `F_x` is the
distribution function of the empirical distribution, so the statistic is the supremum over `ℝ` of
`|cdf P̂ₓ t - cdf P t|` with `P̂ₓ = TauCeti.Probability.empiricalFiniteMeasure x`. For an empty
sample `F_x = 0` while `cdf` of the zero measure is a distribution function, so this last identity
fails; the statistic of an empty sample is `1`.

## Main definitions

* `TauCeti.ksStatistic P x`: the one-sample Kolmogorov–Smirnov statistic.

## Main results

* `TauCeti.abs_empiricalCdf_sub_cdf_le_ksStatistic`, `TauCeti.ksStatistic_le_iff`: the statistic
  bounds `|F_x(t) - F(t)|` at every real `t`, and is the least such bound.
* `TauCeti.ksStatistic_eq_iSup_real`: the rational supremum is the real supremum.
* `TauCeti.ksStatistic_eq_iSup_cdf`: for a nonempty sample, the statistic is the supremum
  distance between the distribution functions of the empirical distribution and of `P`.
* `TauCeti.ksStatistic_nonneg`, `TauCeti.ksStatistic_le_one`, `TauCeti.ksStatistic_of_isEmpty`:
  the statistic lies in `[0, 1]` and is `1` for an empty sample.
* `TauCeti.measurable_ksStatistic`, `TauCeti.measurable_ksStatistic_comp`: the statistic is a
  measurable function of the sample, hence of `ω` for measurable observations `X i`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.1, p. 265.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability (empiricalFiniteMeasure)

namespace TauCeti

variable {κ : Type*} [Fintype κ]

/-- The **one-sample Kolmogorov–Smirnov statistic** `sup_t |F_x(t) - F(t)|` of a sample `x`, with
empirical distribution function `F_x`, against the distribution function `F = cdf P`, as a
supremum over the rationals. It is the supremum over the reals, see
`TauCeti.ksStatistic_eq_iSup_real`. -/
def ksStatistic (P : Measure ℝ) (x : κ → ℝ) : ℝ :=
  ⨆ t : ℚ, |empiricalCdf x t - cdf P t|

/-- The defining formula of the one-sample Kolmogorov–Smirnov statistic. -/
theorem ksStatistic_def (P : Measure ℝ) (x : κ → ℝ) :
    ksStatistic P x = ⨆ t : ℚ, |empiricalCdf x t - cdf P t| := (rfl)

/-- The empirical distribution function and a distribution function differ by at most `1`. -/
theorem abs_empiricalCdf_sub_cdf_le_one (P : Measure ℝ) (x : κ → ℝ) (t : ℝ) :
    |empiricalCdf x t - cdf P t| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (empiricalCdf_nonneg x t) (empiricalCdf_le_one x t)
    (cdf_nonneg P t) (cdf_le_one P t)

/-- The differences defining the Kolmogorov–Smirnov statistic are bounded above. -/
private theorem bddAbove_range_abs_empiricalCdf_sub_cdf (P : Measure ℝ) (x : κ → ℝ) :
    BddAbove (range fun t : ℚ ↦ |empiricalCdf x t - cdf P t|) :=
  ⟨1, forall_mem_range.2 fun t ↦ abs_empiricalCdf_sub_cdf_le_one P x t⟩

/-- The Kolmogorov–Smirnov statistic is nonnegative. -/
theorem ksStatistic_nonneg (P : Measure ℝ) (x : κ → ℝ) : 0 ≤ ksStatistic P x :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The Kolmogorov–Smirnov statistic is at most `1`. -/
theorem ksStatistic_le_one (P : Measure ℝ) (x : κ → ℝ) : ksStatistic P x ≤ 1 :=
  ciSup_le fun t ↦ abs_empiricalCdf_sub_cdf_le_one P x t

/-- The Kolmogorov–Smirnov statistic bounds `|F_x(t) - F(t)|` at every real point, not only at
the rational ones: both distribution functions are right continuous. -/
theorem abs_empiricalCdf_sub_cdf_le_ksStatistic (P : Measure ℝ) (x : κ → ℝ) (t : ℝ) :
    |empiricalCdf x t - cdf P t| ≤ ksStatistic P x := by
  have hcont : ContinuousWithinAt (fun s ↦ |empiricalCdf x s - cdf P s|) (Ioi t) t :=
    (((continuousWithinAt_Ici_empiricalCdf x t).sub
      ((cdf P).right_continuous t)).abs).mono Ioi_subset_Ici_self
  by_contra hlt
  obtain ⟨_, ⟨q, rfl⟩, -, hq⟩ := Rat.denseRange_cast.exists_mem_Ioo_apply_mem (lt_add_one t)
    hcont (Ioi_mem_nhds (not_le.1 hlt))
  exact (le_ciSup (bddAbove_range_abs_empiricalCdf_sub_cdf P x) q).not_gt hq

/-- The Kolmogorov–Smirnov statistic is at most `a` exactly when `|F_x(t) - F(t)| ≤ a` at every
real point `t`. -/
theorem ksStatistic_le_iff (P : Measure ℝ) (x : κ → ℝ) {a : ℝ} :
    ksStatistic P x ≤ a ↔ ∀ t : ℝ, |empiricalCdf x t - cdf P t| ≤ a :=
  ⟨fun h t ↦ (abs_empiricalCdf_sub_cdf_le_ksStatistic P x t).trans h,
    fun h ↦ ciSup_le fun q ↦ h q⟩

/-- The Kolmogorov–Smirnov statistic is the supremum of `|F_x(t) - F(t)|` over all real `t`. -/
theorem ksStatistic_eq_iSup_real (P : Measure ℝ) (x : κ → ℝ) :
    ksStatistic P x = ⨆ t : ℝ, |empiricalCdf x t - cdf P t| :=
  le_antisymm
    (ciSup_le fun q ↦ le_ciSup (f := fun t : ℝ ↦ |empiricalCdf x t - cdf P t|)
      ⟨1, forall_mem_range.2 fun t ↦ abs_empiricalCdf_sub_cdf_le_one P x t⟩ (q : ℝ))
    (ciSup_le fun t ↦ abs_empiricalCdf_sub_cdf_le_ksStatistic P x t)

/-- For a nonempty sample, the Kolmogorov–Smirnov statistic is the supremum over all real `t` of
the distance between the distribution functions of the empirical distribution and of `P`. -/
theorem ksStatistic_eq_iSup_cdf [Nonempty κ] (P : Measure ℝ) (x : κ → ℝ) :
    ksStatistic P x = ⨆ t : ℝ, |cdf (empiricalFiniteMeasure x : Measure ℝ) t - cdf P t| := by
  simp only [cdf_empiricalFiniteMeasure, ksStatistic_eq_iSup_real]

/-- The Kolmogorov–Smirnov statistic of an empty sample is `1`: its empirical distribution
function is `0`, while `cdf P` tends to `1`. -/
@[simp]
theorem ksStatistic_of_isEmpty [IsEmpty κ] (P : Measure ℝ) (x : κ → ℝ) : ksStatistic P x = 1 := by
  refine le_antisymm (ksStatistic_le_one P x) (le_of_tendsto' ((tendsto_cdf_atTop P).comp
    tendsto_natCast_atTop_atTop) fun n ↦ ?_)
  rw [Function.comp_apply]
  have h := abs_empiricalCdf_sub_cdf_le_ksStatistic P x n
  rwa [empiricalCdf_of_isEmpty, zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg P n)] at h

/-- The Kolmogorov–Smirnov statistic is a measurable function of the sample. -/
theorem measurable_ksStatistic (P : Measure ℝ) : Measurable (ksStatistic P : (κ → ℝ) → ℝ) :=
  Measurable.iSup fun t : ℚ ↦ continuous_abs.measurable.comp
    ((measurable_empiricalCdf (t : ℝ)).sub measurable_const)

/-- The Kolmogorov–Smirnov statistic of measurable observations `X i` is a measurable function of
`ω`. -/
theorem measurable_ksStatistic_comp (P : Measure ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω ↦ ksStatistic P fun i ↦ X i ω :=
  (measurable_ksStatistic P).comp (measurable_pi_iff.2 hX)

end TauCeti
