/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood
public import TauCeti.Statistics.ExponentialFamily.Mean

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The mean parametrization of a natural exponential family

Let `ν` be a nonzero measure on a finite-dimensional real inner product space `E`, and consider
the natural exponential family with base measure `ν` and statistic the identity, with natural
parameter space `N`. Its mean map `η ↦ ∫ x, x ∂exponentialFamilyMeasure ν id η` sends every
interior natural parameter of a minimal family into the interior of the convex hull of the support
of `ν`: the parameter `η` maximizes the log likelihood of its own mean, and the log likelihood of
an observation outside that interior has no maximizer.

When `N` is open and nonempty, every point `t` of the interior of the convex hull is a mean,
namely the mean at a maximizer of the log likelihood of `t`. In a minimal family the mean map is
therefore a bijection of `N` onto `interior (convexHull ℝ ν.support)`. Its inverse is analytic,
by the analytic inverse function theorem: the derivative of the mean map is the covariance of the
family, which minimality makes invertible. This is the mean-value parametrization of a regular
minimal family.

## Main results

* `TauCeti.integral_exponentialFamilyMeasure_mem_interior_convexHull_support`: the mean at an
  interior natural parameter lies in the interior of the convex hull of the support.
* `TauCeti.exists_integral_exponentialFamilyMeasure_eq`: for an open nonempty `N`, every point of
  that interior is a mean.
* `TauCeti.bijOn_integral_exponentialFamilyMeasure`: the mean map is a bijection of `N` onto the
  interior of the convex hull of the support.
* `TauCeti.analyticOnNhd_invFunOn_integral_exponentialFamilyMeasure`: its inverse is analytic.
* `TauCeti.exists_analytic_inverse_exponential_family_mean`: the mean parametrization, with
  analytic mean map and analytic inverse.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families* (1986), Theorem 3.6, and
  Corollary 2.5 for the injectivity.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E}

/-- **The mean lies in the interior of the convex hull of the support.** In a nonzero minimal
natural exponential family with statistic the identity, the mean at an interior natural parameter
lies in the interior of the convex hull of the support of the base measure. -/
theorem integral_exponentialFamilyMeasure_mem_interior_convexHull_support (hne : ν ≠ 0)
    (hmin : IsMinimalExponentialFamily ν id) {η : E}
    (hη : η ∈ interior (naturalParameterSpace ν id)) :
    ∫ x, x ∂exponentialFamilyMeasure ν id η ∈ interior (convexHull ℝ ν.support) :=
  mem_interior_convexHull_support_of_isMaxOn_logLikelihood hne hmin (interior_subset hη)
    ((isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq hη).2 rfl)

/-- **Every interior point of the convex hull of the support is a mean.** If the natural parameter
space `N` of a natural exponential family with statistic the identity is open and nonempty, then
every point of the interior of the convex hull of the support of the base measure is the mean at
some natural parameter. -/
theorem exists_integral_exponentialFamilyMeasure_eq
    (hN : IsOpen (naturalParameterSpace ν id)) (hNne : (naturalParameterSpace ν id).Nonempty)
    {t : E} (ht : t ∈ interior (convexHull ℝ ν.support)) :
    ∃ η ∈ naturalParameterSpace ν id, ∫ x, x ∂exponentialFamilyMeasure ν id η = t := by
  obtain ⟨η, hη, hmax⟩ := exists_isMaxOn_logLikelihood_of_mem_interior_convexHull_support hNne ht
  exact ⟨η, hη, integral_exponentialFamilyMeasure_eq_of_isMaxOn (hN.interior_eq.symm ▸ hη) hmax⟩

/-- **The mean map is a bijection.** For a nonzero minimal natural exponential family with
statistic the identity whose natural parameter space `N` is open and nonempty, the mean map is a
bijection of `N` onto the interior of the convex hull of the support of the base measure. -/
theorem bijOn_integral_exponentialFamilyMeasure (hne : ν ≠ 0)
    (hmin : IsMinimalExponentialFamily ν id) (hN : IsOpen (naturalParameterSpace ν id))
    (hNne : (naturalParameterSpace ν id).Nonempty) :
    BijOn (fun η ↦ ∫ x, x ∂exponentialFamilyMeasure ν id η) (naturalParameterSpace ν id)
      (interior (convexHull ℝ ν.support)) := by
  have hint := hN.interior_eq
  refine ⟨fun η hη ↦ ?_, ?_, fun t ht ↦ exists_integral_exponentialFamilyMeasure_eq hN hNne ht⟩
  · exact integral_exponentialFamilyMeasure_mem_interior_convexHull_support hne hmin
      (hint.symm ▸ hη)
  · simpa only [hint, id_eq] using hmin.injOn_integral

/-- **The inverse of the mean map is analytic.** For a nonzero minimal natural exponential family
with statistic the identity whose natural parameter space `N` is open and nonempty, the inverse of
the mean map on `N` is analytic on the interior of the convex hull of the support of the base
measure. -/
theorem analyticOnNhd_invFunOn_integral_exponentialFamilyMeasure (hne : ν ≠ 0)
    (hmin : IsMinimalExponentialFamily ν id) (hN : IsOpen (naturalParameterSpace ν id))
    (hNne : (naturalParameterSpace ν id).Nonempty) :
    AnalyticOnNhd ℝ
      (invFunOn (fun η ↦ ∫ x, x ∂exponentialFamilyMeasure ν id η) (naturalParameterSpace ν id))
      (interior (convexHull ℝ ν.support)) := by
  set M : E → E := fun η ↦ ∫ x, x ∂exponentialFamilyMeasure ν id η
  have hbij := bijOn_integral_exponentialFamilyMeasure hne hmin hN hNne
  intro t ht
  obtain ⟨η, hη, rfl⟩ := hbij.surjOn ht
  have hηi : η ∈ interior (naturalParameterSpace ν id) := hN.interior_eq.symm ▸ hη
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] E, HasStrictFDerivAt M (D : E →L[ℝ] E) η :=
    hmin.exists_hasStrictFDerivAt_integral hηi
  -- near `M η`, the inverse on `N` is the local inverse given by the inverse function theorem
  have hleft : ∀ᶠ ζ in 𝓝 η, invFunOn M (naturalParameterSpace ν id) (M ζ) = ζ := by
    filter_upwards [hN.mem_nhds hη] with ζ hζ
    exact hbij.injOn.leftInvOn_invFunOn hζ
  refine AnalyticAt.congr ?_ (EventuallyEq.symm (hD.localInverse_unique hleft))
  exact (hD.toOpenPartialHomeomorph M).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source
    (analyticOnNhd_integral_exponentialFamilyMeasure η hηi) hD.hasFDerivAt.fderiv

/-- **The mean parametrization of a regular minimal exponential family.** For a nonzero minimal
natural exponential family with statistic the identity whose natural parameter space `N` is open
and nonempty, the mean map is analytic on `N`, and it has an inverse that is analytic on the
interior of the convex hull of the support of the base measure: the mean map sends `N` into that
interior, and the inverse sends the interior back into `N`, inverting the mean map on both sides. -/
theorem exists_analytic_inverse_exponential_family_mean (hne : ν ≠ 0)
    (hmin : IsMinimalExponentialFamily ν id) (hN : IsOpen (naturalParameterSpace ν id))
    (hNne : (naturalParameterSpace ν id).Nonempty) :
    ∃ g : E → E,
      AnalyticOnNhd ℝ (fun η ↦ ∫ x, x ∂exponentialFamilyMeasure ν id η)
          (naturalParameterSpace ν id) ∧
        AnalyticOnNhd ℝ g (interior (convexHull ℝ ν.support)) ∧
        (∀ η ∈ naturalParameterSpace ν id,
          (∫ x, x ∂exponentialFamilyMeasure ν id η) ∈ interior (convexHull ℝ ν.support) ∧
            g (∫ x, x ∂exponentialFamilyMeasure ν id η) = η) ∧
        ∀ m ∈ interior (convexHull ℝ ν.support),
          g m ∈ naturalParameterSpace ν id ∧ (∫ x, x ∂exponentialFamilyMeasure ν id (g m)) = m := by
  have hbij := bijOn_integral_exponentialFamilyMeasure hne hmin hN hNne
  refine ⟨_, ?_, analyticOnNhd_invFunOn_integral_exponentialFamilyMeasure hne hmin hN hNne,
    fun η hη ↦ ⟨hbij.mapsTo hη, hbij.injOn.leftInvOn_invFunOn hη⟩,
    fun m hm ↦ ⟨invFunOn_mem (hbij.surjOn hm), invFunOn_eq (hbij.surjOn hm)⟩⟩
  simpa only [hN.interior_eq, id_eq] using
    (analyticOnNhd_integral_exponentialFamilyMeasure (ν := ν) (T := id))

end TauCeti
