/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Statistics.Completeness.Basic
public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood
public import TauCeti.Statistics.Sufficiency.Basic

import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gamma.Support
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Statistics.ExponentialFamily.Completeness
import TauCeti.Statistics.ExponentialFamily.Mean.Parametrization
import TauCeti.Statistics.ExponentialFamily.Sufficiency

/-!
# The Gamma natural exponential family with known shape

For a fixed positive shape `a` and a positive reference rate `r`, the Gamma law
`gammaMeasure a r` generates a minimal, regular one-parameter natural exponential family on `ℝ`.
Its natural parameter space is the proper open half-line `Iio r = (-∞, r)`, on which tilting by
`η` lowers the rate from `r` to `r - η`, with log partition function `-a * log (1 - η / r)`.
The mean map `η ↦ a / (r - η)` is a bijection from `Iio r` onto `Ioi 0`, the interior of the
convex hull of the support `[0, ∞)`, with inverse `t ↦ r - a / t`. Consequently, the
log likelihood `ζ ↦ ζ * t - logPartition (gammaMeasure a r) id ζ` attains its maximum on `Iio r`
if and only if `0 < t`, at the unique natural parameter `η = r - a / t` (corresponding to the
fitted rate `r - η = a / t`).

For a finite sample of independent Gamma observations with known positive shapes `a : ι → ℝ` and
a common unknown positive rate, the coordinate sum `x ↦ ∑ i, x i` is the canonical statistic:
tilting the product measure along the sum shifts every coordinate rate from `r` to `r - η`, the
sum is sufficient for every positive-rate parametrization, and it is complete whenever the image
of the rate parametrization has nonempty interior (when nonempty).

## Main results

* `TauCeti.isMinimalExponentialFamily_gammaMeasure`: `gammaMeasure a r` is minimal for `a > 0`
  and `r > 0`.
* `TauCeti.naturalParameterSpace_gammaMeasure`, `TauCeti.logPartition_gammaMeasure`, and
  `TauCeti.exponentialFamilyMeasure_gammaMeasure`: the natural parameter space `Iio r`, log
  partition function `-a * log (1 - η / r)`, and tilted law `gammaMeasure a (r - η)`.
* `TauCeti.integral_exponentialFamilyMeasure_gammaMeasure`,
  `TauCeti.interior_convexHull_support_gammaMeasure`,
  `TauCeti.bijOn_integral_exponentialFamilyMeasure_gammaMeasure`, and
  `TauCeti.invFunOn_integral_exponentialFamilyMeasure_gammaMeasure`: the classical mean map
  `η ↦ a / (r - η)` and its inverse `t ↦ r - a / t` between `Iio r` and `Ioi 0`.
* `TauCeti.isMaxOn_logLikelihood_gammaMeasure_iff` and
  `TauCeti.exists_isMaxOn_logLikelihood_gammaMeasure_iff`: maximum likelihood characterization
  and existence iff `0 < t`.
* `TauCeti.isCompleteStatistic_id_gammaMeasure`: completeness of the identity statistic for
  known-shape Gamma families whose rate set has nonempty interior.
* `TauCeti.exponentialFamilyMeasure_pi_gammaMeasure`,
  `TauCeti.naturalParameterSpace_pi_gammaMeasure`, `TauCeti.logPartition_pi_gammaMeasure`,
  `TauCeti.isMinimalExponentialFamily_pi_gammaMeasure`,
  `TauCeti.integral_sum_exponentialFamilyMeasure_pi_gammaMeasure`,
  `TauCeti.isMaxOn_logLikelihood_pi_gammaMeasure_iff`,
  `TauCeti.exists_isMaxOn_logLikelihood_pi_gammaMeasure_iff`,
  `TauCeti.isSufficientStatistic_sum_pi_gammaMeasure`, and
  `TauCeti.isCompleteStatistic_sum_pi_gammaMeasure`: the finite-sample Gamma family with known
  shapes and canonical statistic `x ↦ ∑ i, x i`.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Chapter 1 and Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti

open Probability

/-! ### Single observation -/

section Single

variable {a r η t : ℝ}

/-- A Gamma law with positive shape and rate generates a minimal exponential family. -/
theorem isMinimalExponentialFamily_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    IsMinimalExponentialFamily (gammaMeasure a r) id := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [isMinimalExponentialFamily_iff]
  intro u hu c hc
  have hsub : {x : ℝ | ⟪u, id x⟫ = c} ⊆ {c / u} := by
    intro x hx
    simp only [mem_ofPred_eq, id_eq, RCLike.inner_apply, conj_trivial, mem_singleton_iff] at hx ⊢
    exact eq_div_of_mul_eq hu hx
  have hnull : gammaMeasure a r {x : ℝ | ⟪u, id x⟫ = c} = 0 :=
    measure_mono_null hsub (withDensity_absolutelyContinuous volume (gammaPDF a r)
      (measure_singleton (c / u)))
  have hcompl : gammaMeasure a r {x : ℝ | ⟪u, id x⟫ = c}ᶜ = 0 := ae_iff.mp hc
  have huniv : gammaMeasure a r univ = 0 := by
    rw [← union_compl_self {x : ℝ | ⟪u, id x⟫ = c}]
    exact measure_union_null hnull hcompl
  exact one_ne_zero (measure_univ (μ := gammaMeasure a r) ▸ huniv)

/-- The natural parameter space of `gammaMeasure a r` is the open half-line `Iio r`, so the
known-shape Gamma family is regular. -/
@[simp]
theorem naturalParameterSpace_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    naturalParameterSpace (gammaMeasure a r) id = Iio r :=
  (naturalParameterSpace_eq_integrableExpSet _).trans (integrableExpSet_id_gammaMeasure ha hr)

/-- On its natural parameter space `Iio r`, the log partition function of `gammaMeasure a r` is
`η ↦ -a * log (1 - η / r)`. -/
@[simp]
theorem logPartition_gammaMeasure (ha : 0 < a) (hr : 0 < r) (hη : η < r) :
    logPartition (gammaMeasure a r) id η = -a * log (1 - η / r) := by
  rw [logPartition_eq_cgf, cgf_id_gammaMeasure ha hr hη]

/-- Tilting `gammaMeasure a r` by `η < r` yields `gammaMeasure a (r - η)`. -/
@[simp]
theorem exponentialFamilyMeasure_gammaMeasure (ha : 0 < a) (hr : 0 < r) (hη : η < r) :
    exponentialFamilyMeasure (gammaMeasure a r) id η = gammaMeasure a (r - η) := by
  simp only [exponentialFamilyMeasure_def, id_eq, RCLike.inner_apply, conj_trivial, mul_comm _ η]
  exact gammaMeasure_tilted_mul ha hr hη

/-- The mean map of the known-shape Gamma natural exponential family is `η ↦ a / (r - η)` for
`η < r`. -/
theorem integral_exponentialFamilyMeasure_gammaMeasure (ha : 0 < a) (hr : 0 < r) (hη : η < r) :
    ∫ x, x ∂exponentialFamilyMeasure (gammaMeasure a r) id η = a / (r - η) := by
  rw [exponentialFamilyMeasure_gammaMeasure ha hr hη, integral_id_gammaMeasure ha (sub_pos.mpr hη)]

/-- The interior of the convex hull of the support of a positive-parameter Gamma law is the open
positive half-line `Ioi 0`. -/
theorem interior_convexHull_support_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    interior (convexHull ℝ (gammaMeasure a r).support) = Ioi 0 := by
  rw [support_gammaMeasure ha hr, (convex_Ici (0 : ℝ)).convexHull_eq, interior_Ici]

/-- The mean map of `gammaMeasure a r` is a bijection from its natural parameter space `Iio r`
onto the open positive half-line `Ioi 0`. -/
theorem bijOn_integral_exponentialFamilyMeasure_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    BijOn (fun η ↦ ∫ x, x ∂exponentialFamilyMeasure (gammaMeasure a r) id η) (Iio r) (Ioi 0) := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  simpa [naturalParameterSpace_gammaMeasure ha hr,
    interior_convexHull_support_gammaMeasure ha hr] using
    bijOn_integral_exponentialFamilyMeasure (ν := gammaMeasure a r) (NeZero.ne _)
      (isMinimalExponentialFamily_gammaMeasure ha hr)
      (by rw [naturalParameterSpace_gammaMeasure ha hr]; exact isOpen_Iio)
      (by rw [naturalParameterSpace_gammaMeasure ha hr]; exact nonempty_Iio)

/-- The inverse of the Gamma mean map on `Ioi 0` sends a positive mean `t` to the natural
parameter `r - a / t` (corresponding to rate `a / t`). -/
theorem invFunOn_integral_exponentialFamilyMeasure_gammaMeasure (ha : 0 < a) (hr : 0 < r)
    (ht : 0 < t) :
    Function.invFunOn (fun η ↦ ∫ x, x ∂exponentialFamilyMeasure (gammaMeasure a r) id η)
      (Iio r) t = r - a / t := by
  have hη : r - a / t < r := sub_lt_self r (div_pos ha ht)
  have hmean : ∫ x, x ∂exponentialFamilyMeasure (gammaMeasure a r) id (r - a / t) = t := by
    rw [integral_exponentialFamilyMeasure_gammaMeasure ha hr hη, sub_sub_cancel,
      div_div_cancel₀ ha.ne']
  simpa only [hmean] using
    (bijOn_integral_exponentialFamilyMeasure_gammaMeasure ha hr).injOn.leftInvOn_invFunOn hη

/-- An interior natural parameter `η < r` maximizes the Gamma log likelihood of `t` on `Iio r`
if and only if `0 < t` and `η = r - a / t`. -/
theorem isMaxOn_logLikelihood_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (hη : η < r) :
    IsMaxOn (fun ζ ↦ ζ * t - logPartition (gammaMeasure a r) id ζ) (Iio r) η ↔
      0 < t ∧ η = r - a / t := by
  have hN := naturalParameterSpace_gammaMeasure ha hr
  have hη_int : η ∈ interior (naturalParameterSpace (gammaMeasure a r) id) := by
    rw [hN, isOpen_Iio.interior_eq]
    exact hη
  have he := isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq (t := t) hη_int
  simp only [hN, id_eq, RCLike.inner_apply, conj_trivial, mul_comm t,
    integral_exponentialFamilyMeasure_gammaMeasure ha hr hη] at he
  rw [he]
  constructor
  · rintro rfl
    have hrt : 0 < r - η := sub_pos.mpr hη
    exact ⟨div_pos ha hrt, by rw [div_div_cancel₀ ha.ne', sub_sub_cancel]⟩
  · rintro ⟨_, rfl⟩
    rw [sub_sub_cancel, div_div_cancel₀ ha.ne']

/-- The Gamma log likelihood of an observation `t` attains a maximum on the natural parameter
space `Iio r` if and only if `0 < t`. -/
theorem exists_isMaxOn_logLikelihood_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) :
    (∃ η ∈ Iio r, IsMaxOn (fun ζ ↦ ζ * t - logPartition (gammaMeasure a r) id ζ) (Iio r) η) ↔
      0 < t := by
  constructor
  · rintro ⟨η, hη, hmax⟩
    exact ((isMaxOn_logLikelihood_gammaMeasure_iff ha hr hη).mp hmax).1
  · intro ht
    have hη : r - a / t < r := sub_lt_self r (div_pos ha ht)
    exact ⟨r - a / t, hη, (isMaxOn_logLikelihood_gammaMeasure_iff ha hr hη).mpr ⟨ht, rfl⟩⟩

/-- The identity statistic is complete for any known-shape Gamma family of positive rates whose
range has nonempty interior whenever it is nonempty. -/
theorem isCompleteStatistic_id_gammaMeasure {Θ : Type*} (ha : 0 < a) (r : Θ → ℝ)
    (hr : ∀ θ, 0 < r θ) (hint : (range r).Nonempty → (interior (range r)).Nonempty) :
    IsCompleteStatistic (fun θ ↦ gammaMeasure a (r θ)) id := by
  let V : Set ℝ := (fun x ↦ 1 - x) '' range r
  have hV_int : V.Nonempty → (interior V).Nonempty := by
    intro hne
    have hU : (range r).Nonempty := hne.of_image
    have himg : interior V = (Homeomorph.subLeft (1 : ℝ)) '' interior (range r) := by
      simpa [V, Homeomorph.subLeft] using
        (Homeomorph.subLeft (1 : ℝ)).image_interior (range r) |>.symm
    rw [himg]
    exact (hint hU).image _
  have hVN : V ⊆ naturalParameterSpace (gammaMeasure a 1) id := by
    rw [naturalParameterSpace_gammaMeasure ha one_pos]
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact sub_lt_self 1 (hr θ)
  have hcomp := isCompleteStatistic_exponentialFamilyMeasure (ν := gammaMeasure a 1) id V hV_int hVN
  rw [isCompleteStatistic_iff] at hcomp ⊢
  intro g hg hzero θ
  have hzero' : ∀ η : V, Integrable (g ∘ id) (exponentialFamilyMeasure (gammaMeasure a 1) id η.val)
      ∧ ∫ x, g (id x) ∂exponentialFamilyMeasure (gammaMeasure a 1) id η.val = 0 := by
    rintro ⟨η, _, ⟨θ', rfl⟩, rfl⟩
    have hlt : 1 - r θ' < 1 := sub_lt_self 1 (hr θ')
    simpa [exponentialFamilyMeasure_gammaMeasure ha one_pos hlt] using hzero θ'
  have hmem : 1 - r θ ∈ V := ⟨r θ, ⟨θ, rfl⟩, rfl⟩
  have hlt : 1 - r θ < 1 := sub_lt_self 1 (hr θ)
  simpa [exponentialFamilyMeasure_gammaMeasure ha one_pos hlt] using
    hcomp g hg hzero' ⟨1 - r θ, hmem⟩

end Single

/-! ### Finite samples with known shapes -/

section Pi

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {r η t : ℝ}

/-- Tilting a finite product of positive-parameter Gamma laws along the coordinate sum by `η < r`
lowers every coordinate rate from `r` to `r - η`. -/
@[simp]
theorem exponentialFamilyMeasure_pi_gammaMeasure (ha : ∀ i, 0 < a i) (hr : 0 < r) (hη : η < r) :
    exponentialFamilyMeasure (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) η =
      Measure.pi fun i ↦ gammaMeasure (a i) (r - η) := by
  have hfun : (fun x : ι → ℝ ↦ ⟪η, ∑ i, x i⟫) = fun x ↦ ∑ i, η * x i := by
    funext x
    simp [RCLike.inner_apply, Finset.mul_sum, mul_comm]
  rw [exponentialFamilyMeasure_def, hfun, ← Measure.pi_tilted]
  congr 1
  funext i
  exact gammaMeasure_tilted_mul (ha i) hr hη

/-- For a nonempty finite sample of known-shape Gamma laws of rate `r`, the natural parameter
space of the coordinate sum is `Iio r`. -/
@[simp]
theorem naturalParameterSpace_pi_gammaMeasure [Nonempty ι] (ha : ∀ i, 0 < a i) (hr : 0 < r) :
    naturalParameterSpace (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) = Iio r := by
  rw [← naturalParameterSpace_map (by fun_prop), map_sum_pi_gammaMeasure ha hr,
    naturalParameterSpace_gammaMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty) hr]

/-- For a finite sample of known-shape Gamma laws of rate `r`, the log partition function of the
coordinate sum at `η < r` is `-(∑ i, a i) * log (1 - η / r)`. -/
@[simp]
theorem logPartition_pi_gammaMeasure (ha : ∀ i, 0 < a i) (hr : 0 < r) (hη : η < r) :
    logPartition (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) η =
      -(∑ i, a i) * log (1 - η / r) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have _ : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) r) :=
      fun i ↦ isProbabilityMeasure_gammaMeasure (ha i) hr
    simp [logPartition_def]
  · rw [← logPartition_map (by fun_prop), map_sum_pi_gammaMeasure ha hr,
      logPartition_gammaMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty) hr hη]

/-- A nonempty finite sample of known-shape Gamma laws with the coordinate sum as canonical
statistic forms a minimal exponential family. -/
theorem isMinimalExponentialFamily_pi_gammaMeasure [Nonempty ι] (ha : ∀ i, 0 < a i) (hr : 0 < r) :
    IsMinimalExponentialFamily (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) := by
  have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hmin := isMinimalExponentialFamily_gammaMeasure hsum hr
  rw [isMinimalExponentialFamily_iff] at hmin ⊢
  intro u hu c hc
  refine hmin u hu c ?_
  rw [← map_sum_pi_gammaMeasure ha hr,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact hc

/-- Under the tilted Gamma product at `η < r`, the expected coordinate sum is
`(∑ i, a i) / (r - η)`. -/
theorem integral_sum_exponentialFamilyMeasure_pi_gammaMeasure (ha : ∀ i, 0 < a i) (hr : 0 < r)
    (hη : η < r) :
    ∫ x, (∑ i, x i) ∂exponentialFamilyMeasure
        (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) η =
      (∑ i, a i) / (r - η) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
    rw [exponentialFamilyMeasure_pi_gammaMeasure ha hr hη]
    have hmap := integral_map (μ := Measure.pi fun i ↦ gammaMeasure (a i) (r - η))
      (φ := fun x : ι → ℝ ↦ ∑ i, x i) (f := fun y : ℝ ↦ y) (by fun_prop)
      measurable_id.aestronglyMeasurable
    rw [map_sum_pi_gammaMeasure ha (sub_pos.mpr hη), integral_id_gammaMeasure hsum (sub_pos.mpr hη)]
      at hmap
    exact hmap.symm

/-- For a nonempty finite sample of known-shape Gamma laws, an interior natural parameter `η < r`
maximizes the log likelihood of the total observation `t` on `Iio r` if and only if `0 < t` and
`η = r - (∑ i, a i) / t`. -/
theorem isMaxOn_logLikelihood_pi_gammaMeasure_iff [Nonempty ι] (ha : ∀ i, 0 < a i) (hr : 0 < r)
    (hη : η < r) :
    IsMaxOn (fun ζ ↦ ζ * t -
        logPartition (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) ζ) (Iio r) η ↔
      0 < t ∧ η = r - (∑ i, a i) / t := by
  have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hlp : logPartition (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) =
      logPartition (gammaMeasure (∑ i, a i) r) id := by
    rw [← logPartition_map (by fun_prop), map_sum_pi_gammaMeasure ha hr]
  rw [hlp]
  exact isMaxOn_logLikelihood_gammaMeasure_iff hsum hr hη

/-- For a nonempty finite sample of known-shape Gamma laws, the log likelihood of the total
observation `t` attains a maximum on `Iio r` if and only if `0 < t`. -/
theorem exists_isMaxOn_logLikelihood_pi_gammaMeasure_iff [Nonempty ι] (ha : ∀ i, 0 < a i)
    (hr : 0 < r) :
    (∃ η ∈ Iio r, IsMaxOn (fun ζ ↦ ζ * t -
        logPartition (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) ζ) (Iio r) η) ↔
      0 < t := by
  have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hlp : logPartition (Measure.pi fun i ↦ gammaMeasure (a i) r) (fun x ↦ ∑ i, x i) =
      logPartition (gammaMeasure (∑ i, a i) r) id := by
    rw [← logPartition_map (by fun_prop), map_sum_pi_gammaMeasure ha hr]
  rw [hlp]
  exact exists_isMaxOn_logLikelihood_gammaMeasure_iff hsum hr

/-- The coordinate sum is sufficient for any family of finite products of known-shape Gamma laws
with positive rates. -/
theorem isSufficientStatistic_sum_pi_gammaMeasure {Θ : Type*} (ha : ∀ i, 0 < a i) (r : Θ → ℝ)
    (hr : ∀ θ, 0 < r θ) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun i ↦ gammaMeasure (a i) (r θ))
      (fun x ↦ ∑ i, x i) := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · refine isSufficientStatistic_def.mpr
      ⟨by fun_prop, Kernel.const ℝ (Measure.dirac 0), inferInstance, fun θ ↦ hΘ.elim θ⟩
  · have _ (θ : Θ) : IsProbabilityMeasure (Measure.pi fun i ↦ gammaMeasure (a i) (r θ)) := by
      have _ (i : ι) : IsProbabilityMeasure (gammaMeasure (a i) (r θ)) :=
        isProbabilityMeasure_gammaMeasure (ha i) (hr θ)
      infer_instance
    refine Measure.isSufficientStatistic_exponentialFamilyMeasure
      (Measure.pi fun i ↦ gammaMeasure (a i) 1) (by fun_prop) (fun θ ↦ 1 - r θ) fun θ ↦ ?_
    have hlt : 1 - r θ < 1 := sub_lt_self 1 (hr θ)
    simp [exponentialFamilyMeasure_pi_gammaMeasure ha one_pos hlt]

/-- The coordinate sum is complete for any family of finite products of known-shape Gamma laws
whose positive rate set has nonempty interior whenever it is nonempty. -/
theorem isCompleteStatistic_sum_pi_gammaMeasure {Θ : Type*} (ha : ∀ i, 0 < a i) (r : Θ → ℝ)
    (hr : ∀ θ, 0 < r θ) (hint : (range r).Nonempty → (interior (range r)).Nonempty) :
    IsCompleteStatistic (fun θ ↦ Measure.pi fun i ↦ gammaMeasure (a i) (r θ))
      (fun x ↦ ∑ i, x i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [isCompleteStatistic_iff]
    intro g _ hzero θ
    have _ (i : ι) : IsProbabilityMeasure (gammaMeasure (a i) (r θ)) :=
      isProbabilityMeasure_gammaMeasure (ha i) (hr θ)
    have h0 : g 0 = 0 := by
      simpa using (hzero θ).2
    exact ae_of_all _ fun x ↦ by simpa using h0
  · refine (isCompleteStatistic_map_id_iff (by fun_prop)).mp ?_
    have hmap : (fun θ ↦ (Measure.pi fun i ↦ gammaMeasure (a i) (r θ)).map (fun x ↦ ∑ i, x i)) =
        fun θ ↦ gammaMeasure (∑ i, a i) (r θ) := by
      funext θ
      exact map_sum_pi_gammaMeasure ha (hr θ)
    rw [hmap]
    exact isCompleteStatistic_id_gammaMeasure
      (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty) r hr hint

end Pi

end TauCeti
