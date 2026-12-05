/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Statistics.Experiments.Tests
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import TauCeti.Probability.Kernel.Integral

/-!
# The testing affinity

For probability measures `P` and `Q`, the least sum of the two error probabilities
`∫ φ dP + ∫ (1 - φ) dQ` of a randomized test `φ` between `P` and `Q` is the overlap
`∫ min (dP/dν) (dQ/dν) dν = 1 - tvDist P Q / 2`, `ν = P + Q` (Scheffé's identity), attained by the
indicator of `{dP/dν < dQ/dν}`. The same number is the least value of
`(ψ ∘ₘ P) {true} + (ψ ∘ₘ Q) {false}` over Markov kernels `ψ : Kernel X Bool`.

## Main results

* `TauCeti.one_sub_tvDist_eq_integral_min`: Scheffé's identity and its attainment by the
  indicator test of `{dP/dν < dQ/dν}`.
* `TauCeti.one_sub_tvDist_div_two_le_integral_add_integral`: every test has total error at least
  `1 - tvDist P Q / 2`.
* `TauCeti.iInf_test_eq_one_sub_tvDist`: the testing affinity over randomized tests.
* `TauCeti.isStatisticalTest_toReal_kernel_apply`,
  `TauCeti.measureReal_comp_true_add_measureReal_comp_false`: a Markov kernel `ψ` to `Bool` is
  the randomized test `x ↦ ψ x {true}`, with the same total error.
* `TauCeti.iInf_kernel_test_eq_one_sub_tvDist`: the testing affinity over Markov kernels to
  `Bool`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.1, p. 84,
  and the proof of Theorem 2.2, pp. 90–91.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- **Scheffé's identity for the testing affinity.** For probability measures `P` and `Q`, with
`ν = P + Q`, `1 - tvDist P Q / 2 = ∫ min (dP/dν) (dQ/dν) dν`, and the indicator test of
`{dP/dν < dQ/dν}` has total error `1 - tvDist P Q / 2`. -/
theorem one_sub_tvDist_eq_integral_min (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    1 - tvDist P Q / 2 =
        ∫ x, min (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal ∂(P + Q) ∧
      (∫ x, {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}.indicator 1 x ∂P +
        ∫ x, (1 - {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}.indicator 1 x) ∂Q) =
        1 - tvDist P Q / 2 := by
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  have hmin := integral_min_rnDeriv_eq_one_sub_tvDist_div_two hP hQ
  refine ⟨hmin.symm, ?_⟩
  set A := {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}
  have hA : MeasurableSet A := Measure.measurableSet_rnDeriv_lt_rnDeriv P Q (P + Q)
  have hint : Integrable (fun x ↦ min (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal)
      (P + Q) := Measure.integrable_toReal_rnDeriv.inf Measure.integrable_toReal_rnDeriv
  have hcompl : (fun x ↦ 1 - A.indicator (1 : X → ℝ) x) = Aᶜ.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← hmin, hcompl, integral_indicator_one hA, integral_indicator_one hA.compl,
    ← Measure.setIntegral_toReal_rnDeriv hP, ← Measure.setIntegral_toReal_rnDeriv hQ,
    ← integral_add_compl hA hint]
  -- On `A` the minimum is `dP/dν`, on `Aᶜ` it is `dQ/dν`, where the densities are finite.
  congr 1
  · refine setIntegral_congr_ae hA ?_
    filter_upwards [Measure.rnDeriv_lt_top Q (P + Q)] with x hx hxA
    exact (min_eq_left (ENNReal.toReal_mono hx.ne (le_of_lt hxA))).symm
  · refine setIntegral_congr_ae hA.compl ?_
    filter_upwards [Measure.rnDeriv_lt_top P (P + Q)] with x hx hxA
    exact (min_eq_right (ENNReal.toReal_mono hx.ne (not_lt.1 hxA))).symm

/-- **Lower bound for the errors of a test.** For probability measures `P` and `Q`, every test
`φ` has total error `∫ φ dP + ∫ (1 - φ) dQ` at least `1 - tvDist P Q / 2`. -/
theorem one_sub_tvDist_div_two_le_integral_add_integral (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ : X → ℝ} (hφ : IsStatisticalTest φ) :
    1 - tvDist P Q / 2 ≤ ∫ x, φ x ∂P + ∫ x, (1 - φ x) ∂Q := by
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  have hp : Integrable (fun x ↦ (P.rnDeriv (P + Q) x).toReal) (P + Q) :=
    Measure.integrable_toReal_rnDeriv
  have hq : Integrable (fun x ↦ (Q.rnDeriv (P + Q) x).toReal) (P + Q) :=
    Measure.integrable_toReal_rnDeriv
  rw [← integral_min_rnDeriv_eq_one_sub_tvDist_div_two hP hQ, ← integral_rnDeriv_smul hP,
    ← integral_rnDeriv_smul hQ, ← integral_add]
  · refine integral_mono (hp.inf hq) ?_ fun x ↦ ?_
    · simp only [smul_eq_mul, mul_comm (ENNReal.toReal _)]
      exact (hφ.integrable_mul hp).add (hφ.one_sub.integrable_mul hq)
    · -- The total error integrand is a convex combination of the two densities.
      simp only [smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (P.rnDeriv (P + Q) x).toReal
          (Q.rnDeriv (P + Q) x).toReal) (hφ.nonneg x),
        mul_le_mul_of_nonneg_left (min_le_right (P.rnDeriv (P + Q) x).toReal
          (Q.rnDeriv (P + Q) x).toReal) (sub_nonneg.2 (hφ.le_one x))]
  · simpa only [smul_eq_mul, mul_comm (ENNReal.toReal _)] using hφ.integrable_mul hp
  · simpa only [smul_eq_mul, mul_comm (ENNReal.toReal _)] using hφ.one_sub.integrable_mul hq

/-- **The testing affinity.** For probability measures `P` and `Q`, the least total error
`∫ φ dP + ∫ (1 - φ) dQ` of a test `φ` is `1 - tvDist P Q / 2`. -/
theorem iInf_test_eq_one_sub_tvDist (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ⨅ φ : {φ : X → ℝ // IsStatisticalTest φ}, (∫ x, φ.val x ∂P + ∫ x, (1 - φ.val x) ∂Q) =
      1 - tvDist P Q / 2 := by
  have htest := isStatisticalTest_indicator_one_iff.2
    (Measure.measurableSet_rnDeriv_lt_rnDeriv P Q (P + Q))
  have hlb (φ : {φ : X → ℝ // IsStatisticalTest φ}) :
      1 - tvDist P Q / 2 ≤ ∫ x, φ.val x ∂P + ∫ x, (1 - φ.val x) ∂Q :=
    one_sub_tvDist_div_two_le_integral_add_integral P Q φ.property
  have : Nonempty {φ : X → ℝ // IsStatisticalTest φ} := ⟨⟨_, htest⟩⟩
  exact le_antisymm ((ciInf_le ⟨_, forall_mem_range.2 hlb⟩ ⟨_, htest⟩).trans
    (one_sub_tvDist_eq_integral_min P Q).2.le) (le_ciInf hlb)

/-- A Markov kernel `ψ`, or the zero kernel, gives the randomized test `x ↦ ψ x s` for every
measurable set `s`. -/
theorem isStatisticalTest_toReal_kernel_apply {Y : Type*} [MeasurableSpace Y] {ψ : Kernel X Y}
    [IsZeroOrMarkovKernel ψ] {s : Set Y} (hs : MeasurableSet s) :
    IsStatisticalTest fun x ↦ (ψ x s).toReal :=
  .mk (ψ.measurable_coe hs).ennreal_toReal fun x ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])⟩

/-- For a Markov kernel `ψ : Kernel X Bool`, the total error
`(ψ ∘ₘ P) {true} + (ψ ∘ₘ Q) {false}` is that of the randomized test `x ↦ ψ x {true}`. -/
theorem measureReal_comp_true_add_measureReal_comp_false {ψ : Kernel X Bool} [IsMarkovKernel ψ]
    {P Q : Measure X} :
    (ψ ∘ₘ P).real {true} + (ψ ∘ₘ Q).real {false} =
      ∫ x, (ψ x {true}).toReal ∂P + ∫ x, (1 - (ψ x {true}).toReal) ∂Q := by
  rw [ψ.measureReal_comp_eq_integral P (measurableSet_singleton true),
    ψ.measureReal_comp_eq_integral Q (measurableSet_singleton false)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- `{true}ᶜ = {false}`, so `ψ x {false} = 1 - ψ x {true}`.
  have h := measureReal_compl (μ := ψ x) (measurableSet_singleton true)
  rw [show ({true}ᶜ : Set Bool) = {false} by ext b; simp, probReal_univ] at h
  simpa [measureReal_def] using h

/-- **The testing affinity over Markov kernels.** For probability measures `P` and `Q`, the least
value of `(ψ ∘ₘ P) {true} + (ψ ∘ₘ Q) {false}` over Markov kernels `ψ : Kernel X Bool` is
`1 - tvDist P Q / 2`. -/
theorem iInf_kernel_test_eq_one_sub_tvDist (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ⨅ ψ : {ψ : Kernel X Bool // IsMarkovKernel ψ},
        ((ψ.val ∘ₘ P).real {true} + (ψ.val ∘ₘ Q).real {false}) = 1 - tvDist P Q / 2 := by
  set A := {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}
  have hA : MeasurableSet A := Measure.measurableSet_rnDeriv_lt_rnDeriv P Q (P + Q)
  have hlb (ψ : {ψ : Kernel X Bool // IsMarkovKernel ψ}) :
      1 - tvDist P Q / 2 ≤ (ψ.val ∘ₘ P).real {true} + (ψ.val ∘ₘ Q).real {false} := by
    have := ψ.property
    rw [measureReal_comp_true_add_measureReal_comp_false]
    exact one_sub_tvDist_div_two_le_integral_add_integral P Q
      (isStatisticalTest_toReal_kernel_apply (measurableSet_singleton true))
  classical
  -- The indicator test of `A` as a deterministic kernel.
  set ψA : Kernel X Bool :=
    Kernel.piecewise hA (Kernel.const X (Measure.dirac true)) (Kernel.const X (Measure.dirac false))
  have hψA (x : X) : (ψA x {true}).toReal = A.indicator 1 x := by
    by_cases hx : x ∈ A <;> simp [ψA, Kernel.piecewise_apply, hx]
  have : Nonempty {ψ : Kernel X Bool // IsMarkovKernel ψ} := ⟨⟨ψA, inferInstance⟩⟩
  refine le_antisymm ((ciInf_le ⟨_, forall_mem_range.2 hlb⟩ ⟨ψA, inferInstance⟩).trans ?_)
    (le_ciInf hlb)
  simp only [measureReal_comp_true_add_measureReal_comp_false, hψA]
  exact (one_sub_tvDist_eq_integral_min P Q).2.le

end TauCeti
