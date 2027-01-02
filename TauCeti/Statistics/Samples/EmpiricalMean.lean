/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Sample.Mean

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

* `TauCeti.empiricalMean_eq_expect`, `TauCeti.empiricalMean_def`,
  `TauCeti.empiricalMean_fin_eq_inv_mul_sum_range`: the empirical mean as the finite average
  `𝔼 i, g (z i)`, as `(∑ i, g (z i)) / n`, and over the first `n` terms of a sequence as
  `n⁻¹ * ∑ i ∈ range n, g (ω i)`.
* `TauCeti.empiricalMean_eq_integral`: the empirical mean of a strongly measurable function as
  an integral against `TauCeti.Probability.empiricalFiniteMeasure z`.
* `TauCeti.empiricalMean_update_sub`: the effect of replacing one sample point.
* `TauCeti.abs_empiricalMean_le_of_abs_le`, `TauCeti.abs_empiricalMean_sub_empiricalMean_le`: on a
  nonempty sample the empirical mean of a function bounded by `M` at the sample points is bounded
  by `M`, and for a function with values in `[a, b]` changing one sample point moves it by at most
  `(b - a) / n`.
* `TauCeti.abs_empiricalMean_sub_integral_le`: the empirical mean of a function bounded by `M`
  differs from its mean under a probability measure by at most `2 M`.
* `TauCeti.abs_empiricalMean_sub_integral_le_of_le_of_le`: for `lo ≤ g ≤ up` all `P`-integrable,
  the deviation of the empirical mean of `g` from `∫ g ∂P` is bounded by the maximum of the
  endpoint deviations plus `∫ up ∂P - ∫ lo ∂P`.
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

/-- The empirical mean of `g` over the first `n` terms of a sequence `ω : ℕ → Z` is
`n⁻¹ * ∑ i ∈ range n, g (ω i)`. -/
theorem empiricalMean_fin_eq_inv_mul_sum_range (g : Z → ℝ) (ω : ℕ → Z) (n : ℕ) :
    empiricalMean g (fun i : Fin n ↦ ω i) = (n : ℝ)⁻¹ * ∑ i ∈ range n, g (ω i) := by
  rw [empiricalMean_def, Fin.sum_univ_eq_sum_range (f := fun i ↦ g (ω i)), div_eq_inv_mul]

/-- Replacing the `i`-th sample point by `w` changes the empirical mean by
`(g w - g (z i)) / n`. -/
theorem empiricalMean_update_sub (g : Z → ℝ) (z : Fin n → Z) (i : Fin n) (w : Z) :
    empiricalMean g (Function.update z i w) - empiricalMean g z = (g w - g (z i)) / n := by
  rw [empiricalMean_eq_finiteMean, empiricalMean_eq_finiteMean, Function.comp_update,
    finiteMean_update_sub, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div, Function.comp_apply]

/-- On a nonempty sample, the empirical mean of a function bounded by `M` at the sample points is
bounded by `M`. -/
theorem abs_empiricalMean_le_of_abs_le [NeZero n] {g : Z → ℝ} {M : ℝ} (z : Fin n → Z)
    (hg : ∀ i, |g (z i)| ≤ M) : |empiricalMean g z| ≤ M := by
  rw [empiricalMean_eq_expect]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ ↦ hg i)

/-- Changing the coordinate `i` of the sample changes the empirical mean of a function with values
in `[a, b]` by at most `(b - a) / n`. -/
theorem abs_empiricalMean_sub_empiricalMean_le {g : Z → ℝ} {a b : ℝ}
    (hg : ∀ w, g w ∈ Set.Icc a b) {i : Fin n} {x x' : Fin n → Z}
    (hx : ∀ l, l ≠ i → x l = x' l) :
    |empiricalMean g x - empiricalMean g x'| ≤ (b - a) / n := by
  have hu : x = Function.update x' i (x i) := Function.eq_update_iff.2 ⟨rfl, hx⟩
  rw [hu, empiricalMean_update_sub, abs_div, Nat.abs_cast]
  gcongr
  exact abs_sub_le_of_le_of_le (hg (x i)).1 (hg (x i)).2 (hg (x' i)).1 (hg (x' i)).2

/-- The squared empirical norm `n⁻¹ ∑ i, g (x i) ^ 2` on a fixed design. -/
def empiricalNormSq (x : Fin n → Z) (g : Z → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2

/-- The defining formula of `empiricalNormSq`. -/
theorem empiricalNormSq_def (x : Fin n → Z) (g : Z → ℝ) :
    empiricalNormSq x g = (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 :=
  (rfl)

/-- The squared empirical norm is the empirical mean of the squared function. -/
theorem empiricalNormSq_eq_empiricalMean (x : Fin n → Z) (g : Z → ℝ) :
    empiricalNormSq x g = empiricalMean (fun t ↦ g t ^ 2) x := by
  rw [empiricalNormSq_def, empiricalMean_def, inv_mul_eq_div]

/-- The squared empirical norm depends only on the values at the sample points. -/
theorem empiricalNormSq_congr {x : Fin n → Z} {g h : Z → ℝ} (heq : ∀ i, g (x i) = h (x i)) :
    empiricalNormSq x g = empiricalNormSq x h := by
  simp only [empiricalNormSq_def, heq]

/-- The squared empirical norm on the empty sample is zero. -/
@[simp]
theorem empiricalNormSq_fin_zero (x : Fin 0 → Z) (g : Z → ℝ) : empiricalNormSq x g = 0 := by
  rw [empiricalNormSq_eq_empiricalMean, empiricalMean_fin_zero]

/-- The squared empirical norm is nonnegative. -/
@[simp]
theorem empiricalNormSq_nonneg (x : Fin n → Z) (g : Z → ℝ) : 0 ≤ empiricalNormSq x g := by
  rw [empiricalNormSq_def]
  positivity

/-- The squared empirical norm of `g` is zero exactly when `g` vanishes on the design. -/
@[simp]
theorem empiricalNormSq_eq_zero_iff (x : Fin n → Z) (g : Z → ℝ) :
    empiricalNormSq x g = 0 ↔ ∀ i, g (x i) = 0 := by
  rw [empiricalNormSq_eq_empiricalMean, empiricalMean_eq_expect,
    Finset.expect_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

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

/-- The empirical mean of a function bounded by `M` differs from its mean under a probability
measure by at most `2 M`. -/
theorem abs_empiricalMean_sub_integral_le {g : Z → ℝ} {M : ℝ} (hg : ∀ w, |g w| ≤ M)
    (P : Measure Z) [IsProbabilityMeasure P] (z : Fin n → Z) :
    |empiricalMean g z - ∫ w, g w ∂P| ≤ 2 * M := by
  have hP : |∫ w, g w ∂P| ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P)
      (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hg w))
  have hz : |empiricalMean g z| ≤ M := by
    rcases n with _ | n
    · simpa using (abs_nonneg _).trans hP
    · exact abs_empiricalMean_le_of_abs_le z fun i ↦ hg (z i)
  linarith [abs_sub (empiricalMean g z) (∫ w, g w ∂P)]

/-- If `lo ≤ g ≤ up` pointwise and all three functions are `P`-integrable, then the deviation
of the empirical mean of `g` from `∫ g ∂P` is bounded by the larger of the endpoint deviations
plus the integral gap `∫ up ∂P - ∫ lo ∂P`. -/
theorem abs_empiricalMean_sub_integral_le_of_le_of_le {P : Measure Z} {lo up g : Z → ℝ}
    (hlg : lo ≤ g) (hgu : g ≤ up) (hlo : Integrable lo P) (hup : Integrable up P)
    (hg : Integrable g P) (z : Fin n → Z) :
    |empiricalMean g z - ∫ w, g w ∂P| ≤
      max |empiricalMean up z - ∫ w, up w ∂P| |empiricalMean lo z - ∫ w, lo w ∂P| +
        (∫ w, up w ∂P - ∫ w, lo w ∂P) := by
  have hmean_lo : empiricalMean lo z ≤ empiricalMean g z := by
    rw [empiricalMean_eq_finiteMean, empiricalMean_eq_finiteMean]
    exact finiteMean_mono fun i ↦ hlg (z i)
  have hmean_up : empiricalMean g z ≤ empiricalMean up z := by
    rw [empiricalMean_eq_finiteMean, empiricalMean_eq_finiteMean]
    exact finiteMean_mono fun i ↦ hgu (z i)
  have hint_lo : ∫ w, lo w ∂P ≤ ∫ w, g w ∂P := integral_mono hlo hg hlg
  have hint_up : ∫ w, g w ∂P ≤ ∫ w, up w ∂P := integral_mono hg hup hgu
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (empiricalMean lo z - ∫ w, lo w ∂P),
      le_max_right |empiricalMean up z - ∫ w, up w ∂P| |empiricalMean lo z - ∫ w, lo w ∂P|]
  · linarith [le_abs_self (empiricalMean up z - ∫ w, up w ∂P),
      le_max_left |empiricalMean up z - ∫ w, up w ∂P| |empiricalMean lo z - ∫ w, lo w ∂P|]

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
  exact integral_finiteMean_pi (ι := Fin n) hg

end TauCeti
