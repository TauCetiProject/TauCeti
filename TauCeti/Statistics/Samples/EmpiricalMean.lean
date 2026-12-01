/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Empirical means of functions over a sample

For a real function `g : Z → ℝ` and a sample `z : Fin n → Z`, the empirical mean
`empiricalMean g z = (∑ i, g (z i)) / n` is the average of `g` over the sample points, the mean
`TauCeti.finiteMean ℝ (g ∘ z)` of the observed values. It is the finite average `𝔼 i, g (z i)`
and, for strongly measurable `g`, the integral of `g` against the
empirical measure of `z`; both identities hold for every `n`, the empty sample included. For the
empty sample (`n = 0`) the empirical mean is `0`, the junk value of division by zero, so the
unbiasedness identity assumes `n ≠ 0`.

Through `empiricalMean_eq_expect`, Mathlib's `Finset.expect` API gives the algebra of the
empirical mean: its value on the empty sample and on constants, linearity in the function,
monotonicity in the values at the sample points and symmetry in the sample. Replacing one sample
point changes it by the change of `g` divided by `n`, which is the bounded-differences input of
McDiarmid's inequality. For a measurable `g` it is a measurable function of the sample. For a
finite measure `P` and a `P`-integrable `g` it is integrable under the product measure
`Measure.pi fun _ ↦ P`. When `P` is a probability measure this product is the law of an i.i.d.
sample, and for `n ≠ 0` and a `P`-integrable `g` the empirical mean is unbiased: its integral is
`∫ g ∂P`. For `n ≠ 0` the same integral identity holds, with both sides `0`, for `P = 0`.

## Main definitions

* `TauCeti.empiricalMean g z`: the mean `TauCeti.finiteMean ℝ (g ∘ z) = n⁻¹ ∑ i, g (z i)` of `g`
  over the sample `z`.

## Main results

* `TauCeti.empiricalMean_eq_expect`, `TauCeti.empiricalMean_def`: the empirical mean as the finite
  average `𝔼 i, g (z i)` and as `(∑ i, g (z i)) / n`.
* `TauCeti.empiricalMean_eq_integral`: the empirical mean of a strongly measurable function as
  an integral against `TauCeti.Probability.empiricalFiniteMeasure z`.
* `TauCeti.empiricalMean_update_sub`: the effect of replacing one sample point.
* `TauCeti.measurable_empiricalMean`: measurability in the sample for a measurable `g`.
* `TauCeti.integrable_empiricalMean`, `TauCeti.integral_empiricalMean`: for a `P`-integrable `g`,
  integrability under `Measure.pi fun _ ↦ P` for a finite measure `P`, and, for `n ≠ 0`, the
  integral identity `∫ empiricalMean g ∂(Measure.pi fun _ ↦ P) = ∫ g ∂P` when `P` is a
  probability measure (unbiasedness) or `P = 0`.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace TauCeti

variable {Z : Type*} {n : ℕ}

/-- The empirical mean `n⁻¹ ∑ i, g (z i)` of a real function `g` over a sample `z : Fin n → Z`:
the mean `TauCeti.finiteMean ℝ (g ∘ z)` of the observed values, which is the finite average
`𝔼 i, g (z i)`. For the empty sample (`n = 0`) it is `0`. -/
def empiricalMean (g : Z → ℝ) (z : Fin n → Z) : ℝ :=
  finiteMean ℝ (g ∘ z)

/-- The empirical mean is the mean of the observed values `g (z i)`. -/
theorem empiricalMean_eq_finiteMean (g : Z → ℝ) (z : Fin n → Z) :
    empiricalMean g z = finiteMean ℝ (g ∘ z) :=
  (rfl)

/-- The empirical mean as the sum of the values of `g` at the sample points divided by `n`. -/
theorem empiricalMean_def (g : Z → ℝ) (z : Fin n → Z) :
    empiricalMean g z = (∑ i, g (z i)) / n := by
  rw [empiricalMean_eq_finiteMean, finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
    inv_mul_eq_div, Function.comp_def]

/-- The empirical mean is the finite average of the values of `g` at the sample points. -/
theorem empiricalMean_eq_expect (g : Z → ℝ) (z : Fin n → Z) :
    empiricalMean g z = 𝔼 i, g (z i) := by
  rw [empiricalMean_def, Fintype.expect_eq_sum_div_card, Fintype.card_fin]

/-- The empirical mean over the empty sample is `0`. -/
@[simp]
theorem empiricalMean_fin_zero (g : Z → ℝ) (z : Fin 0 → Z) : empiricalMean g z = 0 :=
  finiteMean_of_isEmpty _

/-- Replacing the `i`-th sample point by `w` changes the empirical mean by
`(g w - g (z i)) / n`. -/
theorem empiricalMean_update_sub (g : Z → ℝ) (z : Fin n → Z) (i : Fin n) (w : Z) :
    empiricalMean g (Function.update z i w) - empiricalMean g z = (g w - g (z i)) / n := by
  rw [empiricalMean_def, empiricalMean_def, ← sub_div]
  have hu : (fun j ↦ g (Function.update z i w j)) = Function.update (g ∘ z) i (g w) :=
    Function.comp_update g z i w
  rw [hu, sum_update_of_mem (mem_univ i), sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i)]
  exact congrArg (· / (n : ℝ)) (add_sub_add_right_eq_sub _ _ _)

variable [MeasurableSpace Z]

/-- The empirical mean of a strongly measurable function is its integral against the empirical
measure of the sample. -/
theorem empiricalMean_eq_integral {g : Z → ℝ} (hg : StronglyMeasurable g) (z : Fin n → Z) :
    empiricalMean g z = ∫ w, g w ∂(Probability.empiricalFiniteMeasure z : Measure Z) := by
  rw [Probability.integral_empiricalFiniteMeasure hg, Fintype.card_fin, smul_eq_mul,
    empiricalMean_def, inv_mul_eq_div]

/-- The empirical mean of a measurable function is a measurable function of the sample. -/
@[fun_prop]
theorem measurable_empiricalMean {g : Z → ℝ} (hg : Measurable g) :
    Measurable fun z : Fin n → Z ↦ empiricalMean g z := by
  simp only [empiricalMean_def]
  fun_prop

/-- For a finite measure `P`, the empirical mean of a `P`-integrable function is integrable
under the product measure `Measure.pi fun _ ↦ P`. -/
theorem integrable_empiricalMean (P : Measure Z) [IsFiniteMeasure P] {g : Z → ℝ}
    (hg : Integrable g P) :
    Integrable (fun z : Fin n → Z ↦ empiricalMean g z) (Measure.pi fun _ ↦ P) := by
  simp only [empiricalMean_def]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_comp_eval hg).div_const _

/-- The empirical mean is unbiased: under an i.i.d. sample of size `n ≠ 0` from a probability
measure `P`, the mean of the empirical mean of a `P`-integrable function `g` is `∫ g ∂P`. For
`n ≠ 0` the same integral identity holds, with both sides `0`, when `P` is the zero measure. -/
theorem integral_empiricalMean [NeZero n] (P : Measure Z) [IsZeroOrProbabilityMeasure P]
    {g : Z → ℝ} (hg : Integrable g P) :
    ∫ z, empiricalMean g z ∂(Measure.pi fun _ : Fin n ↦ P) = ∫ w, g w ∂P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hP
  · have h0 : Measure.pi (fun _ : Fin n ↦ (0 : Measure Z)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [NeZero.ne n]
    simp [h0]
  have heq (i : Fin n) : ∫ z, g (z i) ∂(Measure.pi fun _ : Fin n ↦ P) = ∫ w, g w ∂P :=
    integral_comp_eval hg.aestronglyMeasurable
  simp only [empiricalMean_def]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ integrable_comp_eval hg]
  simp only [heq]
  -- the average of the constant `∫ g ∂P` over the sample indices
  simpa only [Fintype.expect_const, Fintype.card_fin] using
    (Fintype.expect_eq_sum_div_card fun _ : Fin n ↦ ∫ w, g w ∂P).symm

end TauCeti
