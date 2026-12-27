/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Statistics.ExponentialFamily.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Moments.Pi

/-!
# Finite products and i.i.d. samples of natural exponential families

Tilting a finite product of σ-finite reference measures `Measure.pi ν` along the sum of coordinate
statistics `x ↦ ∑ i, T i (x i)` tilts each factor independently, and for nonzero reference measures
its natural parameter space is the intersection of the coordinate natural parameter spaces. For a
finite i.i.d. sample `Measure.pi fun _ : ι ↦ ν` with canonical statistic `x ↦ ∑ i, T (x i)`:

* `TauCeti.exponentialFamilyMeasure_pi_sum`: exponential tilting commutes with taking finite
  products of σ-finite reference measures.
* `TauCeti.naturalParameterSpace_pi_sum_of_neZero` and `TauCeti.naturalParameterSpace_pi_sum`: the
  natural parameter space of a finite product of nonzero reference measures is the intersection of
  the coordinate natural parameter spaces; for a nonempty finite i.i.d. sample it coincides with
  the single-observation natural parameter space.
* `TauCeti.logPartition_pi_sum`: the log partition function multiplies by `Fintype.card ι`.
* `TauCeti.isMinimalExponentialFamily_pi_sum_iff`: for nonempty `ι`, the sample family is minimal
  if and only if the single-observation family is minimal.
* `TauCeti.integral_sum_exponentialFamilyMeasure_pi`: the mean of the sample sum is
  `Fintype.card ι` times the single-observation mean.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tilting a finite product of σ-finite reference measures along the sum of coordinate statistics
produces the product of the tilted coordinate measures. Neither measurability nor integrability is
needed: off the natural parameter space of any factor both sides vanish. -/
theorem exponentialFamilyMeasure_pi_sum {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (T : ∀ i, X i → E) (η : E) :
    exponentialFamilyMeasure (Measure.pi ν) (fun x ↦ ∑ i, T i (x i)) η =
      Measure.pi fun i ↦ exponentialFamilyMeasure (ν i) (T i) η := by
  simp_rw [exponentialFamilyMeasure_def, inner_sum]
  exact (Measure.pi_tilted ν (fun i y ↦ ⟪η, T i y⟫)).symm

/-- For a finite product of nonzero reference measures, the natural parameter space of the sum of
coordinate statistics is the intersection of the coordinate natural parameter spaces. No
σ-finiteness hypothesis is needed: if any factor is not σ-finite, neither it nor the product has
any integrable exponential weight, so both sides are empty. -/
theorem naturalParameterSpace_pi_sum_of_neZero {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, NeZero (ν i)] (T : ∀ i, X i → E) :
    naturalParameterSpace (Measure.pi ν) (fun x ↦ ∑ i, T i (x i)) =
      ⋂ i, naturalParameterSpace (ν i) (T i) := by
  by_cases hsf : ∀ i, SigmaFinite (ν i)
  · ext η
    have h := congrArg ((1 : ℝ) ∈ ·) (integrableExpSet_sum_pi (μ := ν) fun i y ↦ ⟪η, T i y⟫)
    simpa [mem_naturalParameterSpace, ProbabilityTheory.integrableExpSet, inner_sum] using h
  · push Not at hsf
    obtain ⟨i₀, hi₀⟩ := hsf
    ext η
    simp only [Set.mem_iInter]
    exact iff_of_false
      (fun h ↦
        have := Measure.sigmaFinite_of_integrable_exp (mem_naturalParameterSpace.1 h)
        hi₀ (Measure.sigmaFinite_of_pi i₀))
      (fun h ↦ hi₀ (Measure.sigmaFinite_of_integrable_exp (mem_naturalParameterSpace.1 (h i₀))))

variable {X : Type*} [MeasurableSpace X]

/-- For a nonempty finite i.i.d. sample with canonical statistic `x ↦ ∑ i, T (x i)`, the natural
parameter space coincides with that of a single observation. -/
@[simp]
theorem naturalParameterSpace_pi_sum [Nonempty ι] (ν : Measure X) (T : X → E) :
    naturalParameterSpace (Measure.pi fun _ : ι ↦ ν) (fun x ↦ ∑ i, T (x i)) =
      naturalParameterSpace ν T := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases eq_zero_or_neZero ν with rfl | _
  · rw [Measure.pi_eq_zero_of_eq_zero (k := i₀) rfl]
    ext
    simp [mem_naturalParameterSpace]
  · simpa [Set.iInter_const] using
      naturalParameterSpace_pi_sum_of_neZero (fun _ : ι ↦ ν) (fun _ ↦ T)

/-- The log partition function of a finite i.i.d. sample with canonical statistic
`x ↦ ∑ i, T (x i)` is `Fintype.card ι` times the single-observation log partition function. -/
@[simp]
theorem logPartition_pi_sum (ν : Measure X) [SigmaFinite ν] (T : X → E) (η : E) :
    logPartition (Measure.pi fun _ : ι ↦ ν) (fun x ↦ ∑ i, T (x i)) η =
      Fintype.card ι * logPartition ν T η := by
  simp_rw [logPartition_def, inner_sum, exp_sum,
    integral_fintype_prod_eq_pow (fun y ↦ exp ⟪η, T y⟫), log_pow]

/-- A nonempty finite i.i.d. sample from a σ-finite reference measure `ν` with canonical statistic
`x ↦ ∑ i, T (x i)` is minimal if and only if the single-observation family `(ν, T)` is minimal. -/
@[simp]
theorem isMinimalExponentialFamily_pi_sum_iff [Nonempty ι] (ν : Measure X) [SigmaFinite ν]
    (T : X → E) :
    IsMinimalExponentialFamily (Measure.pi fun _ : ι ↦ ν) (fun x ↦ ∑ i, T (x i)) ↔
      IsMinimalExponentialFamily ν T := by
  classical
  rcases eq_zero_or_neZero ν with rfl | _
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [Measure.pi_eq_zero_of_eq_zero (k := i₀) rfl]
    simp [isMinimalExponentialFamily_iff]
  rw [isMinimalExponentialFamily_iff, isMinimalExponentialFamily_iff]
  constructor
  · intro h u hu c hc
    refine h u hu (Fintype.card ι * c) ?_
    filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : ι ↦ ν) fun _ ↦ hc] with x hx
    simp [inner_sum, hx]
  · intro h u hu c hc
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨x, hx⟩ := (ae_ae_pi_update (fun _ : ι ↦ ν) i₀ hc).exists
    refine h u hu (c - ∑ j : {j // j ≠ i₀}, ⟪u, T (x j)⟫) ?_
    filter_upwards [hx] with y hy
    rw [inner_sum, Fintype.sum_eq_add_sum_subtype_ne _ i₀, Function.update_self] at hy
    simp only [fun j : {j // j ≠ i₀} ↦ Function.update_of_ne j.property y x] at hy
    linarith

/-- The mean of the sample sum `x ↦ ∑ i, T (x i)` under a finite i.i.d. exponential-family law is
`Fintype.card ι` times the single-observation mean. -/
theorem integral_sum_exponentialFamilyMeasure_pi {ν : Measure X} [SigmaFinite ν] {T : X → E}
    {η : E} (hT : Integrable T (exponentialFamilyMeasure ν T η)) :
    ∫ x, (∑ i, T (x i)) ∂exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ ν)
        (fun x ↦ ∑ i, T (x i)) η =
      Fintype.card ι • ∫ y, T y ∂exponentialFamilyMeasure ν T η := by
  rw [exponentialFamilyMeasure_pi_sum (fun _ : ι ↦ ν) (fun _ ↦ T)]
  rcases eq_zero_or_isProbabilityMeasure (exponentialFamilyMeasure ν T η) with h0 | _
  · rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · simp
    · rw [h0, Measure.pi_eq_zero_of_eq_zero (k := i₀) rfl]
      simp
  · rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval hT]
    simp [integral_comp_eval (μ := fun _ : ι ↦ exponentialFamilyMeasure ν T η)
      hT.aestronglyMeasurable]

end TauCeti
