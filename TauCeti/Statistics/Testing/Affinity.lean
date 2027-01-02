/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Statistics.Experiments.Tests
public import TauCeti.Statistics.Testing.BayesRisk
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import TauCeti.MeasureTheory.Integral.Bind

/-!
# The testing affinity

For probability measures `P` and `Q`, the least sum of the two error probabilities
`∫ φ dP + ∫ (1 - φ) dQ` of a randomized test `φ` between `P` and `Q` is the overlap
`∫ min (dP/dν) (dQ/dν) dν = 1 - tvDist P Q / 2`, `ν = P + Q` (Scheffé's identity), attained by the
indicator of `{dP/dν < dQ/dν}`. The same number is the least value of
`(ψ ∘ₘ P) {true} + (ψ ∘ₘ Q) {false}` over Markov kernels `ψ : Kernel X Bool`. It is thus the Bayes
risk of the test between `P` and `Q` for the weights `(1, 1)`.

More generally, for any two measures `μ` and `ν`, the total variation distance plus twice the Bayes
risk of the test for the weights `(1, 1)` is the sum of the total masses.

## Main results

* `TauCeti.one_sub_tvDist_eq_integral_min`: Scheffé's identity and its attainment by the
  indicator test of `{dP/dν < dQ/dν}`.
* `TauCeti.one_sub_tvDist_div_two_le_integral_add_integral`: every test has total error at least
  `1 - tvDist P Q / 2`.
* `TauCeti.iInf_test_eq_one_sub_tvDist`: the testing affinity over randomized tests.
* `ProbabilityTheory.Kernel.measureReal_comp_true_add_measureReal_comp_false`: the total error
  of a Boolean Markov kernel equals the integral form of its associated test.
* `TauCeti.iInf_kernel_test_eq_one_sub_tvDist`: the testing affinity over Markov kernels to
  `Bool`.
* `MeasureTheory.Measure.etvDist_add_two_mul_bayesBinaryRisk_one_one`,
  `MeasureTheory.Measure.toReal_bayesBinaryRisk_one_one_eq_sub_tvDist`: the Bayes risk for the
  weights `(1, 1)` through total variation, for any two measures and in real form for finite ones.
* `MeasureTheory.Measure.toReal_bayesBinaryRisk_one_one_eq_one_sub_tvDist`: the testing affinity as
  a Bayes risk.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.1, p. 84,
  and the proof of Theorem 2.2, pp. 90–91.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory.Kernel

/-- For a Markov kernel `ψ : Kernel α Bool` and measures `P`, `Q`, the sum
`(ψ ∘ₘ P).real {true} + (ψ ∘ₘ Q).real {false}` is
`∫ (ψ x {true}).toReal dP + ∫ (1 - (ψ x {true}).toReal) dQ`. -/
theorem measureReal_comp_true_add_measureReal_comp_false {α : Type*} [MeasurableSpace α]
    {ψ : Kernel α Bool} [IsMarkovKernel ψ]
    {P Q : Measure α} :
    (ψ ∘ₘ P).real {true} + (ψ ∘ₘ Q).real {false} =
      ∫ x, (ψ x {true}).toReal ∂P + ∫ x, (1 - (ψ x {true}).toReal) ∂Q := by
  rw [Measure.bind_apply_real ψ.aemeasurable (measurableSet_singleton true)
    (ae_of_all _ fun _ ↦ measure_ne_top _ _),
    Measure.bind_apply_real ψ.aemeasurable (measurableSet_singleton false)
      (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  simp only [measureReal_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- `{true}ᶜ = {false}`, so `ψ x {false} = 1 - ψ x {true}`.
  have h := probReal_compl_eq_one_sub (μ := ψ x) (measurableSet_singleton true)
  rw [Bool.compl_singleton, Bool.not_true] at h
  simpa [measureReal_def] using h


end ProbabilityTheory.Kernel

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
  refine ⟨(integral_min_rnDeriv_eq_one_sub_tvDist_div_two hP).symm, ?_⟩
  set A := {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}
  have hA : MeasurableSet A :=
    measurableSet_lt (P.measurable_rnDeriv (P + Q)) (Q.measurable_rnDeriv (P + Q))
  have hcompl : (fun x ↦ 1 - A.indicator (1 : X → ℝ) x) = Aᶜ.indicator 1 :=
    (Set.indicator_compl A (1 : X → ℝ)).symm
  rw [hcompl, integral_indicator_one hA, integral_indicator_one hA.compl,
    probReal_compl_eq_one_sub hA]
  have hatt := measureReal_setOf_rnDeriv_lt_sub_eq_tvDist_div_two (P := Q) (Q := P)
    (μ := P + Q) (by simp) hQ hP
  rw [tvDist_comm] at hatt
  linarith

/-- **Lower bound for the errors of a test.** For probability measures `P` and `Q`, every test
`φ` has total error `∫ φ dP + ∫ (1 - φ) dQ` at least `1 - tvDist P Q / 2`. -/
theorem one_sub_tvDist_div_two_le_integral_add_integral (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ : X → ℝ} (hφ : IsStatisticalTest φ) :
    1 - tvDist P Q / 2 ≤ ∫ x, φ x ∂P + ∫ x, (1 - φ x) ∂Q := by
  -- A test takes values in `[0, 1]`, so its integrals differ by at most `tvDist P Q / 2`.
  have h := abs_integral_sub_integral_le_mul_tvDist_div_two (a := 0) (b := 1) (by simp)
    hφ.measurable.aestronglyMeasurable hφ.measurable.aestronglyMeasurable
    (ae_of_all P hφ.mem_Icc) (ae_of_all Q hφ.mem_Icc)
  rw [hφ.integral_one_sub Q]
  linarith [(abs_le.1 h).1]

/-- **The testing affinity.** For probability measures `P` and `Q`, the least total error
`∫ φ dP + ∫ (1 - φ) dQ` of a test `φ` is `1 - tvDist P Q / 2`. -/
theorem iInf_test_eq_one_sub_tvDist (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ⨅ φ : {φ : X → ℝ // IsStatisticalTest φ}, (∫ x, φ.val x ∂P + ∫ x, (1 - φ.val x) ∂Q) =
      1 - tvDist P Q / 2 := by
  have htest := isStatisticalTest_indicator_one_iff.2
    (measurableSet_lt (P.measurable_rnDeriv (P + Q)) (Q.measurable_rnDeriv (P + Q)))
  have hlb (φ : {φ : X → ℝ // IsStatisticalTest φ}) :
      1 - tvDist P Q / 2 ≤ ∫ x, φ.val x ∂P + ∫ x, (1 - φ.val x) ∂Q :=
    one_sub_tvDist_div_two_le_integral_add_integral P Q φ.property
  have : Nonempty {φ : X → ℝ // IsStatisticalTest φ} := ⟨⟨_, htest⟩⟩
  exact le_antisymm ((ciInf_le ⟨_, forall_mem_range.2 hlb⟩ ⟨_, htest⟩).trans
    (one_sub_tvDist_eq_integral_min P Q).2.le) (le_ciInf hlb)

/-- **The testing affinity over Markov kernels.** For probability measures `P` and `Q`, the least
value of `(ψ ∘ₘ P) {true} + (ψ ∘ₘ Q) {false}` over Markov kernels `ψ : Kernel X Bool` is
`1 - tvDist P Q / 2`. -/
theorem iInf_kernel_test_eq_one_sub_tvDist (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ⨅ ψ : {ψ : Kernel X Bool // IsMarkovKernel ψ},
        ((ψ.val ∘ₘ P).real {true} + (ψ.val ∘ₘ Q).real {false}) = 1 - tvDist P Q / 2 := by
  set A := {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}
  have hA : MeasurableSet A :=
    measurableSet_lt (P.measurable_rnDeriv (P + Q)) (Q.measurable_rnDeriv (P + Q))
  have hlb (ψ : {ψ : Kernel X Bool // IsMarkovKernel ψ}) :
      1 - tvDist P Q / 2 ≤ (ψ.val ∘ₘ P).real {true} + (ψ.val ∘ₘ Q).real {false} := by
    have := ψ.property
    rw [Kernel.measureReal_comp_true_add_measureReal_comp_false]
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
  simp only [Kernel.measureReal_comp_true_add_measureReal_comp_false, hψA]
  exact (one_sub_tvDist_eq_integral_min P Q).2.le

/-- For any two measures, the total variation distance plus twice the Bayes risk of the test for
the weights `(1, 1)` is the sum of the total masses. -/
theorem _root_.MeasureTheory.Measure.etvDist_add_two_mul_bayesBinaryRisk_one_one
    (μ ν : Measure X) :
    etvDist μ ν + 2 * μ.bayesBinaryRisk ν (boolMeasure 1 1) = μ univ + ν univ := by
  simpa [Measure.bayesBinaryRisk_eq_inf_apply_univ] using etvDist_add_two_mul_measure_univ_inf μ ν

/-- For finite measures, the Bayes risk of the test between `μ` and `ν` for the weights `(1, 1)`
is `(μ univ + ν univ - tvDist μ ν) / 2`. -/
theorem _root_.MeasureTheory.Measure.toReal_bayesBinaryRisk_one_one_eq_sub_tvDist
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.bayesBinaryRisk ν (boolMeasure 1 1)).toReal =
      (μ.real univ + ν.real univ - tvDist μ ν) / 2 := by
  rw [Measure.bayesBinaryRisk_eq_inf_apply_univ,
    tvDist_eq_measureReal_univ_add_sub_two_mul_measureReal_inf]
  simp [measureReal_def]

/-- **The testing affinity as a Bayes risk.** For probability measures `P` and `Q` and the weights
`(1, 1)`, the Bayes risk of the test between `P` and `Q` is `1 - tvDist P Q / 2`. -/
theorem _root_.MeasureTheory.Measure.toReal_bayesBinaryRisk_one_one_eq_one_sub_tvDist
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (P.bayesBinaryRisk Q (boolMeasure 1 1)).toReal = 1 - tvDist P Q / 2 := by
  rw [P.toReal_bayesBinaryRisk_one_one_eq_sub_tvDist Q, probReal_univ, probReal_univ]
  ring

end TauCeti
