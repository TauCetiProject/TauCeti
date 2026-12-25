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
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Finite products and i.i.d. samples of natural exponential families

Tilting a finite product of σ-finite reference measures `Measure.pi ν` along the sum of coordinate
statistics `x ↦ ∑ i, T i (x i)` tilts each factor independently. For a finite i.i.d. sample
`Measure.pi fun _ : ι ↦ ν` with canonical statistic `x ↦ ∑ i, T (x i)`:

* `TauCeti.exponentialFamilyMeasure_pi_sum`: exponential tilting commutes with taking finite
  products of σ-finite reference measures.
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

variable {X : Type*} [MeasurableSpace X]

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
    let e := MeasurableEquiv.piSplitAt i₀ fun _ : ι ↦ X
    have hmp := (measurePreserving_piSplitAt (fun _ : ι ↦ ν) i₀).symm e
    have hprod : ∀ᵐ p ∂(ν.prod (Measure.pi fun _ : {j // j ≠ i₀} ↦ ν)),
        ⟪u, ∑ i, T (e.symm p i)⟫ = c := hmp.quasiMeasurePreserving.ae hc
    have hswap : ∀ᵐ z ∂(Measure.pi fun _ : {j // j ≠ i₀} ↦ ν), ∀ᵐ y ∂ν,
        ⟪u, T y⟫ = c - ∑ i ∈ (Finset.univ.erase i₀).attach,
          ⟪u, T (z ⟨i.val, Finset.ne_of_mem_erase i.property⟩)⟫ := by
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)] with z hz
      filter_upwards [hz] with y hy
      rw [Prod.swap_prod_mk, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hy
      have h0 : e.symm (y, z) i₀ = y := by simp [e]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, ⟪u, T (e.symm (y, z) i)⟫ =
          ∑ i ∈ (Finset.univ.erase i₀).attach,
            ⟪u, T (z ⟨i.val, Finset.ne_of_mem_erase i.property⟩)⟫ := by
        rw [← Finset.sum_attach (Finset.univ.erase i₀)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasurableEquiv.piSplitAt_symm_apply_ne _ _ i.val (Finset.ne_of_mem_erase i.property)]
      rw [h0, hrest] at hy
      linarith
    obtain ⟨z₀, hz₀⟩ := hswap.exists
    exact h u hu _ hz₀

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
