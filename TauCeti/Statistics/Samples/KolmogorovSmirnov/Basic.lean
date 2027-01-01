/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Samples.EmpiricalCdf
public import TauCeti.Probability.Cdf.KolmogorovDist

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

* `MeasureTheory.Measure.ksStatistic P x` is the one-sample Kolmogorov–Smirnov statistic.

## Main results

In the namespace `MeasureTheory.Measure`:

* `abs_empiricalCdf_sub_cdf_le_ksStatistic` and `ksStatistic_le_iff` show that the statistic
  is the least bound for `|F_x(t) - F(t)|` over all real `t` (`ksStatistic_eq_iSup_real`).
* `ksStatistic_eq_kolmogorovDist` identifies it for nonempty samples with the Kolmogorov
  distance between the empirical distribution and `P` (`ksStatistic_eq_iSup_cdf`).
* `ksStatistic_nonneg`, `ksStatistic_le_one` and `ksStatistic_of_isEmpty` give the bounds
  and the empty-sample value.
* `measurable_ksStatistic` and `measurable_ksStatistic_comp` give measurability in the sample
  and for measurable observations.
* `abs_ksStatistic_update_sub_ksStatistic_le`: changing one observation changes the statistic by
  at most `1 / card κ`.
* `integrable_ksStatistic`: the statistic is integrable with respect to every finite measure on
  samples.

This development adapts `TauCeti.ksTwoSample` and its supporting lemmas in
`TauCeti/Statistics/Nonparametric/GoodnessOfFit.lean`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.1, p. 265.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (empiricalFiniteMeasure)

namespace MeasureTheory.Measure

open TauCeti

variable {κ : Type*} [Fintype κ]

/-- The **one-sample Kolmogorov–Smirnov statistic** `sup_t |F_x(t) - F(t)|` of a sample `x`, with
empirical distribution function `F_x`, against the distribution function `F = cdf P`, as a
supremum over the rationals. It is the supremum over the reals, see
`MeasureTheory.Measure.ksStatistic_eq_iSup_real`. -/
def ksStatistic (P : Measure ℝ) (x : κ → ℝ) : ℝ :=
  ⨆ t : ℚ, |empiricalCdf x t - cdf P t|

/-- The defining formula of the one-sample Kolmogorov–Smirnov statistic. -/
theorem ksStatistic_def (P : Measure ℝ) (x : κ → ℝ) :
    ksStatistic P x = ⨆ t : ℚ, |empiricalCdf x t - cdf P t| := (rfl)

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

/-- The Kolmogorov–Smirnov statistic of an empty sample is `1`: its empirical distribution
function is `0`, while `cdf P` tends to `1`. -/
@[simp]
theorem ksStatistic_of_isEmpty [IsEmpty κ] (P : Measure ℝ) (x : κ → ℝ) : ksStatistic P x = 1 := by
  refine le_antisymm (ksStatistic_le_one P x) (le_of_tendsto' ((tendsto_cdf_atTop P).comp
    tendsto_natCast_atTop_atTop) fun n ↦ ?_)
  rw [Function.comp_apply]
  have h : |empiricalCdf x (↑(n : ℚ)) - cdf P (↑(n : ℚ))| ≤ ksStatistic P x :=
    le_ciSup (bddAbove_range_abs_empiricalCdf_sub_cdf P x) (n : ℚ)
  simpa only [Rat.cast_natCast, empiricalCdf_of_isEmpty, zero_sub, abs_neg,
    abs_of_nonneg (cdf_nonneg P _)] using h

/-- For a nonempty sample, the statistic is the Kolmogorov distance from the empirical law
to `P`. -/
theorem ksStatistic_eq_kolmogorovDist [Nonempty κ] (P : Measure ℝ) (x : κ → ℝ) :
    ksStatistic P x = kolmogorovDist (empiricalFiniteMeasure x : Measure ℝ) P := by
  simp only [ksStatistic_def, kolmogorovDist_eq_iSup_rat, cdf_empiricalFiniteMeasure]

/-- The Kolmogorov–Smirnov statistic bounds `|F_x(t) - F(t)|` at every real point, not only at
the rational ones: both distribution functions are right continuous. -/
theorem abs_empiricalCdf_sub_cdf_le_ksStatistic (P : Measure ℝ) (x : κ → ℝ) (t : ℝ) :
    |empiricalCdf x t - cdf P t| ≤ ksStatistic P x := by
  rcases isEmpty_or_nonempty κ with h | h
  · rw [ksStatistic_of_isEmpty]
    exact abs_empiricalCdf_sub_cdf_le_one P x t
  rw [ksStatistic_eq_kolmogorovDist, ← cdf_empiricalFiniteMeasure]
  exact abs_cdf_sub_cdf_le_kolmogorovDist _ _ _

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
  rw [ksStatistic_eq_kolmogorovDist, kolmogorovDist_def]

/-- The Kolmogorov–Smirnov statistic is a measurable function of the sample. -/
theorem measurable_ksStatistic (P : Measure ℝ) : Measurable (ksStatistic P : (κ → ℝ) → ℝ) := by
  rcases isEmpty_or_nonempty κ with h | h
  · rw [funext (ksStatistic_of_isEmpty (κ := κ) P)]
    exact measurable_const
  rw [funext (ksStatistic_eq_kolmogorovDist (κ := κ) P)]
  refine measurable_kolmogorovDist (fun q ↦ ?_) (fun _ ↦ measurable_const)
  simp only [cdf_empiricalFiniteMeasure]
  exact measurable_empiricalCdf _

/-- The Kolmogorov–Smirnov statistic of measurable observations `X i` is a measurable function of
`ω`. -/
theorem measurable_ksStatistic_comp (P : Measure ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω ↦ ksStatistic P fun i ↦ X i ω :=
  (measurable_ksStatistic P).comp (measurable_pi_iff.2 hX)

private theorem ksStatistic_update_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Measure ℝ) (x : κ → ℝ) (i : κ) (b : ℝ) :
    ksStatistic P (Function.update x i b) ≤ ksStatistic P x + 1 / Fintype.card κ := by
  rw [ksStatistic_le_iff]
  intro s
  calc |empiricalCdf (Function.update x i b) s - cdf P s|
      ≤ |empiricalCdf (Function.update x i b) s - empiricalCdf x s| +
          |empiricalCdf x s - cdf P s| := abs_sub_le _ _ _
    _ ≤ 1 / Fintype.card κ + ksStatistic P x :=
        add_le_add (abs_empiricalCdf_update_sub_empiricalCdf_le x i b s)
          (abs_empiricalCdf_sub_cdf_le_ksStatistic P x s)
    _ = ksStatistic P x + 1 / Fintype.card κ := add_comm _ _

/-- Changing one observation changes the Kolmogorov–Smirnov statistic by at most the reciprocal of
the number of observations. -/
theorem abs_ksStatistic_update_sub_ksStatistic_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Measure ℝ) (x : κ → ℝ) (i : κ) (b : ℝ) :
    |ksStatistic P (Function.update x i b) - ksStatistic P x| ≤ 1 / Fintype.card κ := by
  have h1 := ksStatistic_update_le P x i b
  have h2 := ksStatistic_update_le P (Function.update x i b) i (x i)
  rw [Function.update_idem, Function.update_eq_self] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The Kolmogorov–Smirnov statistic is integrable with respect to every finite measure on
samples. -/
theorem integrable_ksStatistic (P : Measure ℝ) {κ : Type*} [Fintype κ]
    (μ : Measure (κ → ℝ)) [IsFiniteMeasure μ] :
    Integrable (ksStatistic P : (κ → ℝ) → ℝ) μ := by
  refine Integrable.of_bound (measurable_ksStatistic P).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ksStatistic_nonneg P x)]
  exact ksStatistic_le_one P x

end MeasureTheory.Measure
