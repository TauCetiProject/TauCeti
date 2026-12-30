/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.BayesEstimator
public import TauCeti.MeasureTheory.Measure.Bool.BoolMeasure
public import TauCeti.Statistics.Decision.ZeroOneLoss
import Mathlib.Probability.Decision.Risk.Basic
import TauCeti.MeasureTheory.MeasurableSpace.BoolIndicator
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Inf
import TauCeti.MeasureTheory.Measure.WithDensity.Min

/-!
# The Bayes risk of the test between two measures

Consider the test between two measures `μ` and `ν` on `X`, for a prior `π` on `Bool`: the point
`false` stands for `μ` and `true` for `ν`. This is the estimation problem with parameter space
`Bool`, observation kernel `Kernel.boolKernel μ ν` and the 0–1 loss. Its Bayes risk
`MeasureTheory.Measure.bayesBinaryRisk μ ν π` is the infimum over randomized tests of the weighted
sum `π {false} * α + π {true} * β` of the error masses `α` under `μ` and `β` under `ν`. It is also
the least value of `π {false} * μ E + π {true} * ν Eᶜ`, where `E` is the event on which a
nonrandomized test answers `true`. The measures and the prior are arbitrary; the error masses are
probabilities if `μ` and `ν` are probability measures.

If `ζ` is a measure with `ν ≪ ζ`, and `μ` and `ν` have Lebesgue decompositions with respect to `ζ`,
the Bayes risk is the integral
`∫⁻ x, min (π {false} * μ.rnDeriv ζ x) (π {true} * ν.rnDeriv ζ x) ∂ζ`. The part of `μ` which is
singular with respect to `ζ` does not contribute. For `ζ = ν` the integrand is
`min (π {false} * μ.rnDeriv ν x) (π {true})`, and only the Lebesgue decomposition of `μ` with
respect to `ν` is needed.

## Main definitions

* `MeasureTheory.Measure.bayesBinaryRisk μ ν π`: the Bayes risk of the test between `μ` and `ν` for
  the prior `π`.
* `MeasureTheory.Measure.binaryArgminEstimator μ ν π`: the test that answers `true` where the
  weighted density of `ν` is at least that of `μ`.

## Main statements

* `MeasureTheory.Measure.bayesBinaryRisk_eq_iInf_kernel`,
  `MeasureTheory.Measure.bayesBinaryRisk_eq_iInf_measurableSet`: the Bayes risk as an infimum over
  randomized tests and over events.
* `MeasureTheory.Measure.exists_measurableSet_eq_bayesBinaryRisk`: some event attains the Bayes
  risk.
* `MeasureTheory.Measure.MutuallySingular.bayesBinaryRisk_add_withDensity`: the integral formula for
  two measures given by densities, up to a singular part of the first one. Its cases are
  `MeasureTheory.Measure.bayesBinaryRisk_withDensity`,
  `MeasureTheory.Measure.AbsolutelyContinuous.bayesBinaryRisk_eq_lintegral_min` and
  `MeasureTheory.Measure.bayesBinaryRisk_eq_lintegral_min_rnDeriv`.
* `MeasureTheory.Measure.bayesBinaryRisk_boolMeasure`: the Bayes risk of the test between two
  measures on `Bool`.
* `MeasureTheory.Measure.isArgminEstimator_binaryArgminEstimator`,
  `MeasureTheory.Measure.avgRisk_binaryArgminEstimator`: for finite `μ`, `ν` and `π`, the test
  `binaryArgminEstimator μ ν π` attains the Bayes risk.
* `MeasureTheory.Measure.bayesBinaryRisk_smul_smul`,
  `MeasureTheory.Measure.bayesBinaryRisk_smul_prior`,
  `MeasureTheory.Measure.bayesBinaryRisk_map_not`: weights and exchange of the two hypotheses.
* `MeasureTheory.Measure.bayesBinaryRisk_le_min`, `MeasureTheory.Measure.bayesBinaryRisk_self`,
  `MeasureTheory.Measure.bayesBinaryRisk_eq_zero_iff_mutuallySingular`: bounds and extreme cases.
* `MeasureTheory.Measure.bayesBinaryRisk_le_bayesBinaryRisk_comp`: the data processing inequality.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Testing/Binary.lean` by Rémy Degenne and Lorenzo Luccioli; that file is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) by the same authors.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti

open scoped ENNReal

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X} {π : Measure Bool}

/-- The Bayes risk of the test between `μ` (hypothesis `false`) and `ν` (hypothesis `true`), for
the prior `π` and the 0–1 loss. -/
noncomputable def bayesBinaryRisk (μ ν : Measure X) (π : Measure Bool) : ℝ≥0∞ :=
  bayesRisk zeroOneLoss (Kernel.boolKernel μ ν) π

theorem bayesBinaryRisk_def (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = bayesRisk zeroOneLoss (Kernel.boolKernel μ ν) π := (rfl)

/-! ### Randomized tests -/

/-- The average risk of a randomized test `κ` between `μ` and `ν` is the sum of its two error
masses weighted by the prior. -/
theorem avgRisk_zeroOneLoss_boolKernel (μ ν : Measure X) (κ : Kernel X Bool) (π : Measure Bool) :
    avgRisk zeroOneLoss (Kernel.boolKernel μ ν) κ π =
      π {false} * (κ ∘ₘ μ) {true} + π {true} * (κ ∘ₘ ν) {false} := by
  rw [avgRisk, Kernel.comp_boolKernel, ← boolMeasure_measure_singleton π, lintegral_boolMeasure]
  simp

/-- The average risk of the nonrandomized test `f`, which answers `f x` when `x` is observed. -/
theorem avgRisk_zeroOneLoss_boolKernel_deterministic (μ ν : Measure X) (π : Measure Bool)
    {f : X → Bool} (hf : Measurable f) :
    avgRisk zeroOneLoss (Kernel.boolKernel μ ν) (Kernel.deterministic f hf) π =
      π {false} * μ {x | f x = true} + π {true} * ν {x | f x = true}ᶜ := by
  rw [avgRisk_zeroOneLoss_boolKernel, Measure.deterministic_comp_eq_map,
    Measure.deterministic_comp_eq_map, Measure.map_apply hf (measurableSet_singleton _),
    Measure.map_apply hf (measurableSet_singleton _)]
  simp [preimage, compl_def]

/-- The Bayes risk is the infimum over randomized tests of the weighted sum of the two error
masses. -/
theorem bayesBinaryRisk_eq_iInf_kernel (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = ⨅ (κ : Kernel X Bool) (_ : IsMarkovKernel κ),
      π {false} * (κ ∘ₘ μ) {true} + π {true} * (κ ∘ₘ ν) {false} := by
  simp_rw [bayesBinaryRisk, bayesRisk, avgRisk_zeroOneLoss_boolKernel]

/-- The Bayes risk is at most the risk of the randomized test `κ`. -/
theorem bayesBinaryRisk_le_kernel (μ ν : Measure X) (π : Measure Bool) (κ : Kernel X Bool)
    [IsMarkovKernel κ] :
    bayesBinaryRisk μ ν π ≤ π {false} * (κ ∘ₘ μ) {true} + π {true} * (κ ∘ₘ ν) {false} :=
  (bayesBinaryRisk_eq_iInf_kernel μ ν π).trans_le (iInf₂_le κ ‹_›)

/-- The Bayes risk is at most the risk of the test that answers `true` on the event `E`. -/
theorem bayesBinaryRisk_le_measurableSet (μ ν : Measure X) (π : Measure Bool) {E : Set X}
    (hE : MeasurableSet E) : bayesBinaryRisk μ ν π ≤ π {false} * μ E + π {true} * ν Eᶜ := by
  classical
  simpa [avgRisk_zeroOneLoss_boolKernel_deterministic, bayesBinaryRisk] using
    bayesRisk_le_avgRisk zeroOneLoss (Kernel.boolKernel μ ν)
      (Kernel.deterministic _ hE.measurable_decide_mem) π

/-! ### Weights and symmetry -/

/-- Weights on the measures can be moved to the prior. -/
@[simp]
theorem bayesBinaryRisk_smul_smul (μ ν : Measure X) (π : Measure Bool) (a b : ℝ≥0∞) :
    bayesBinaryRisk (a • μ) (b • ν) π =
      bayesBinaryRisk μ ν (boolMeasure (π {false} * a) (π {true} * b)) := by
  simp [bayesBinaryRisk_eq_iInf_kernel, mul_assoc]

/-- The Bayes risk for the prior `π` is the Bayes risk for the prior `boolMeasure 1 1` of the
measures weighted by `π`. -/
theorem bayesBinaryRisk_eq_bayesBinaryRisk_one_one (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      bayesBinaryRisk (π {false} • μ) (π {true} • ν) (boolMeasure 1 1) := by
  simp

/-- Exchanging the two points of `Bool` in the prior amounts to exchanging the two measures. -/
@[simp]
theorem bayesBinaryRisk_map_not (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν (π.map not) = bayesBinaryRisk ν μ π := by
  -- a randomized test for one problem, followed by `not`, is a test for the other one
  have h (μ ν : Measure X) (π : Measure Bool) :
      bayesBinaryRisk μ ν (π.map not) ≤ bayesBinaryRisk ν μ π := by
    rw [bayesBinaryRisk_eq_iInf_kernel ν μ π]
    refine le_iInf₂ fun κ _ ↦ ?_
    have hn : Measurable not := .of_discrete
    have : IsMarkovKernel (κ.map not) := Kernel.IsMarkovKernel.map κ hn
    refine (bayesBinaryRisk_le_kernel μ ν _ (κ.map not)).trans_eq ?_
    rw [← Measure.map_comp _ _ hn, ← Measure.map_comp _ _ hn, add_comm]
    simp [Measure.map_apply hn, preimage]
  refine (h μ ν π).antisymm ?_
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Function.comp_def] using
    h ν μ (π.map not)

/-- Exchanging the two measures together with their weights does not change the Bayes risk. -/
theorem bayesBinaryRisk_comm (μ ν : Measure X) (a b : ℝ≥0∞) :
    bayesBinaryRisk μ ν (boolMeasure a b) = bayesBinaryRisk ν μ (boolMeasure b a) := by
  rw [← map_not_boolMeasure, bayesBinaryRisk_map_not]

/-! ### Bounds and data processing -/

/-- The Bayes risk is at most the risks of the two constant tests. -/
theorem bayesBinaryRisk_le_min (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π ≤ min (π {false} * μ univ) (π {true} * ν univ) :=
  le_min (by simpa using bayesBinaryRisk_le_measurableSet μ ν π .univ)
    (by simpa using bayesBinaryRisk_le_measurableSet μ ν π .empty)

@[simp]
theorem bayesBinaryRisk_zero_left (ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk 0 ν π = 0 := by
  simpa using bayesBinaryRisk_le_min 0 ν π

@[simp]
theorem bayesBinaryRisk_zero_right (μ : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ 0 π = 0 := by
  simpa using bayesBinaryRisk_le_min μ 0 π

theorem bayesBinaryRisk_zero_prior (μ ν : Measure X) : bayesBinaryRisk μ ν 0 = 0 := by
  simpa using bayesBinaryRisk_le_min μ ν 0

@[simp]
theorem bayesBinaryRisk_of_measure_false_eq_zero (μ ν : Measure X) (h : π {false} = 0) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa [h] using bayesBinaryRisk_le_min μ ν π

@[simp]
theorem bayesBinaryRisk_of_measure_true_eq_zero (μ ν : Measure X) (h : π {true} = 0) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa [h] using bayesBinaryRisk_le_min μ ν π

theorem bayesBinaryRisk_ne_top (μ ν : Measure X) [IsFiniteMeasure μ] (π : Measure Bool)
    [IsFiniteMeasure π] : bayesBinaryRisk μ ν π ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness) ((bayesBinaryRisk_le_min μ ν π).trans (min_le_left _ _))

/-- **Data processing inequality** for the test between two measures: applying a Markov kernel to
the observation does not decrease the Bayes risk. -/
theorem bayesBinaryRisk_le_bayesBinaryRisk_comp (μ ν : Measure X) (π : Measure Bool)
    (η : Kernel X Y) [IsMarkovKernel η] :
    bayesBinaryRisk μ ν π ≤ bayesBinaryRisk (η ∘ₘ μ) (η ∘ₘ ν) π := by
  simpa [bayesBinaryRisk, Kernel.comp_boolKernel] using
    bayesRisk_le_bayesRisk_comp zeroOneLoss (Kernel.boolKernel μ ν) π η

/-! ### Events and densities -/

/-- If `μ` and `ν` have at least the densities `p` and `q` with respect to `ζ`, then the Bayes risk
is at least the integral of the least weighted density. -/
theorem lintegral_min_le_bayesBinaryRisk {ζ : Measure X} {p q : X → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (hμ : ζ.withDensity p ≤ μ) (hν : ζ.withDensity q ≤ ν) (π : Measure Bool) :
    ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ ≤ bayesBinaryRisk μ ν π := by
  rw [bayesBinaryRisk_eq_iInf_kernel]
  refine le_iInf₂ fun κ _ ↦ ?_
  have hκ (b : Bool) : Measurable fun x ↦ κ x {b} := κ.measurable_coe (measurableSet_singleton b)
  have h_comp {f : X → ℝ≥0∞} (hf : Measurable f) (b : Bool) :
      (κ ∘ₘ ζ.withDensity f) {b} = ∫⁻ x, f x * κ x {b} ∂ζ := by
    rw [Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hf (hκ b)]
    simp
  have h_mono {ρ ρ' : Measure X} (h : ρ ≤ ρ') (b : Bool) : (κ ∘ₘ ρ) {b} ≤ (κ ∘ₘ ρ') {b} :=
    Measure.bind_mono_left κ.aemeasurable h {b}
  grw [← h_mono hμ, ← h_mono hν]
  rw [h_comp hp, h_comp hq, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun x ↦ ?_
  have h1 : κ x {true} + κ x {false} = 1 := by
    simpa using prob_add_prob_compl (μ := κ x) (measurableSet_singleton true)
  calc min (π {false} * p x) (π {true} * q x)
      = min (π {false} * p x) (π {true} * q x) * κ x {true}
        + min (π {false} * p x) (π {true} * q x) * κ x {false} := by rw [← mul_add, h1, mul_one]
    _ ≤ π {false} * p x * κ x {true} + π {true} * q x * κ x {false} := by
        gcongr
        exacts [min_le_left _ _, min_le_right _ _]
    _ = _ := by simp only [mul_assoc]

/-- The Bayes risk of the test between two measures given by densities with respect to `ζ`, where
the first one may have in addition a part `ρ` which is singular with respect to `ζ`. This part does
not contribute. -/
theorem MutuallySingular.bayesBinaryRisk_add_withDensity {ρ ζ : Measure X} (hρ : ρ ⟂ₘ ζ)
    {p q : X → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q) (π : Measure Bool) :
    bayesBinaryRisk (ρ + ζ.withDensity p) (ζ.withDensity q) π =
      ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ := by
  refine le_antisymm ?_
    (lintegral_min_le_bayesBinaryRisk hp hq (Measure.le_add_left le_rfl) le_rfl π)
  obtain ⟨E, hE, h_eq⟩ := hρ.exists_measurableSet_eq_lintegral_min hp hq (π {false}) (π {true})
  exact (bayesBinaryRisk_le_measurableSet _ _ π hE).trans_eq h_eq

/-- The Bayes risk of the test between two measures given by densities with respect to `ζ`. -/
theorem bayesBinaryRisk_withDensity (ζ : Measure X) {p q : X → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (π : Measure Bool) :
    bayesBinaryRisk (ζ.withDensity p) (ζ.withDensity q) π =
      ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ := by
  simpa using (MutuallySingular.zero_left (μ := ζ)).bayesBinaryRisk_add_withDensity hp hq π

/-- The Bayes risk of the test between two measures on `Bool`, with arbitrary masses: at each point,
the best test pays the least weighted mass. -/
theorem bayesBinaryRisk_boolMeasure (c d c' d' : ℝ≥0∞) (π : Measure Bool) :
    bayesBinaryRisk (boolMeasure c d) (boolMeasure c' d') π =
      min (π {false} * c) (π {true} * c') + min (π {false} * d) (π {true} * d') := by
  have h (a b : ℝ≥0∞) :
      boolMeasure a b = (boolMeasure 1 1).withDensity fun x ↦ if x then b else a := by simp
  rw [h c, h c', bayesBinaryRisk_withDensity _ .of_discrete .of_discrete]
  simp

/-- When the two measures are equal, the best test ignores the observation. -/
@[simp]
theorem bayesBinaryRisk_self (μ : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ μ π = min (π {false}) (π {true}) * μ univ := by
  simpa using bayesBinaryRisk_withDensity μ (p := fun _ ↦ 1) (q := fun _ ↦ 1) measurable_const
    measurable_const π

/-- If `ν ≪ ζ`, and `μ` and `ν` have Lebesgue decompositions with respect to `ζ`, the Bayes risk is
the integral of the least weighted density with respect to `ζ`. The part of `μ` which is singular
with respect to `ζ` does not contribute. If `μ ≪ ζ` instead, under the same two decomposition
hypotheses, exchange the measures with `MeasureTheory.Measure.bayesBinaryRisk_comm`. -/
theorem AbsolutelyContinuous.bayesBinaryRisk_eq_lintegral_min {ζ : Measure X}
    [μ.HaveLebesgueDecomposition ζ] [ν.HaveLebesgueDecomposition ζ] (hν : ν ≪ ζ)
    (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      ∫⁻ x, min (π {false} * μ.rnDeriv ζ x) (π {true} * ν.rnDeriv ζ x) ∂ζ := by
  have h := (μ.mutuallySingular_singularPart ζ).bayesBinaryRisk_add_withDensity
    (μ.measurable_rnDeriv ζ) (ν.measurable_rnDeriv ζ) π
  rwa [singularPart_add_rnDeriv, withDensity_rnDeriv_eq _ _ hν] at h

/-- The Bayes risk as an integral with respect to `ν`, if `μ` has a Lebesgue decomposition with
respect to `ν`. -/
theorem bayesBinaryRisk_eq_lintegral_min_rnDeriv (μ ν : Measure X)
    [μ.HaveLebesgueDecomposition ν] (π : Measure Bool) :
    bayesBinaryRisk μ ν π = ∫⁻ x, min (π {false} * μ.rnDeriv ν x) (π {true}) ∂ν := by
  have h := (μ.mutuallySingular_singularPart ν).bayesBinaryRisk_add_withDensity
    (μ.measurable_rnDeriv ν) measurable_one π
  simpa [singularPart_add_rnDeriv, withDensity_one] using h

/-- Some nonrandomized test, which answers `true` on the event `E`, attains the Bayes risk. -/
theorem exists_measurableSet_eq_bayesBinaryRisk (μ ν : Measure X) (π : Measure Bool) :
    ∃ E, MeasurableSet E ∧ π {false} * μ E + π {true} * ν Eᶜ = bayesBinaryRisk μ ν π := by
  obtain ⟨E, hE, h_eq⟩ :=
    Measure.exists_measurableSet_add_compl_eq_inf_apply_univ (π {false} • μ) (π {true} • ν)
  refine ⟨E, hE, le_antisymm ?_ (bayesBinaryRisk_le_measurableSet μ ν π hE)⟩
  -- the infimum `ρ` of the weighted measures is at most both of them, with density `1`
  set ρ := π {false} • μ ⊓ π {true} • ν
  have h_one : ρ.withDensity (fun _ ↦ 1) = ρ := withDensity_one
  rw [bayesBinaryRisk_eq_bayesBinaryRisk_one_one]
  calc π {false} * μ E + π {true} * ν Eᶜ = ρ univ := by simpa using h_eq
    _ ≤ _ := by
      simpa using lintegral_min_le_bayesBinaryRisk measurable_const measurable_const
        (h_one.trans_le inf_le_left) (h_one.trans_le inf_le_right) (boolMeasure 1 1)

/-- The Bayes risk is the least weighted sum of the two error masses of a nonrandomized test,
which answers `true` on the event `E`. -/
theorem bayesBinaryRisk_eq_iInf_measurableSet (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      ⨅ (E : Set X) (_ : MeasurableSet E), π {false} * μ E + π {true} * ν Eᶜ := by
  obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
  exact le_antisymm (le_iInf₂ fun _ ↦ bayesBinaryRisk_le_measurableSet μ ν π)
    ((iInf₂_le E hE).trans_eq h_eq)

/-- The Bayes risk is homogeneous in the prior, also for the factor `∞`. -/
@[simp]
theorem bayesBinaryRisk_smul_prior (μ ν : Measure X) (π : Measure Bool) (c : ℝ≥0∞) :
    bayesBinaryRisk μ ν (c • π) = c * bayesBinaryRisk μ ν π := by
  have h_smul (E : Set X) : (c • π) {false} * μ E + (c • π) {true} * ν Eᶜ =
      c * (π {false} * μ E + π {true} * ν Eᶜ) := by
    simp [mul_add, mul_assoc]
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
    rw [← h_eq, ← h_smul]
    exact bayesBinaryRisk_le_measurableSet μ ν _ hE
  · obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν (c • π)
    rw [← h_eq, h_smul]
    gcongr
    exact bayesBinaryRisk_le_measurableSet μ ν π hE

/-- Two mutually singular measures can be told apart without error. -/
theorem MutuallySingular.bayesBinaryRisk_eq_zero (h : μ ⟂ₘ ν) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa using bayesBinaryRisk_le_measurableSet μ ν π h.measurableSet_nullSet

/-- If both hypotheses have positive weight, the Bayes risk vanishes if and only if the two
measures are mutually singular. -/
theorem bayesBinaryRisk_eq_zero_iff_mutuallySingular (h_false : π {false} ≠ 0)
    (h_true : π {true} ≠ 0) :
    bayesBinaryRisk μ ν π = 0 ↔ μ ⟂ₘ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.bayesBinaryRisk_eq_zero π⟩
  obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
  simp only [h, add_eq_zero, mul_eq_zero, h_false, h_true, false_or] at h_eq
  exact ⟨E, hE, h_eq⟩

/-! ### The optimal test -/

/-- The test between `μ` and `ν` that answers `true` where
`π {false} * dμ/dξ ≤ π {true} * dν/dξ`, for the law `ξ = π {true} • ν + π {false} • μ` of the
observation (`ProbabilityTheory.boolKernel_comp_measure`). For finite `μ`, `ν` and `π`, it maximizes
the posterior probability of the answer at `ξ`-almost every observation, and it attains the Bayes
risk (`MeasureTheory.Measure.avgRisk_binaryArgminEstimator`). -/
noncomputable def binaryArgminEstimator (μ ν : Measure X) (π : Measure Bool) (x : X) : Bool :=
  decide (π {false} * μ.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x ≤
    π {true} * ν.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x)

theorem binaryArgminEstimator_apply (μ ν : Measure X) (π : Measure Bool) (x : X) :
    binaryArgminEstimator μ ν π x =
      decide (π {false} * μ.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x ≤
        π {true} * ν.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x) := (rfl)

@[simp]
theorem binaryArgminEstimator_eq_true_iff {x : X} :
    binaryArgminEstimator μ ν π x = true ↔
      π {false} * μ.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x ≤
        π {true} * ν.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x := by
  simp [binaryArgminEstimator]

@[simp]
theorem binaryArgminEstimator_eq_false_iff {x : X} :
    binaryArgminEstimator μ ν π x = false ↔
      π {true} * ν.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x <
        π {false} * μ.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x := by
  simp [binaryArgminEstimator]

@[fun_prop]
theorem measurable_binaryArgminEstimator (μ ν : Measure X) (π : Measure Bool) :
    Measurable (binaryArgminEstimator μ ν π) := by
  refine measurable_to_bool ?_
  simp only [preimage, mem_singleton_iff, binaryArgminEstimator_eq_true_iff]
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- For finite `μ`, `ν` and `π`, the test `binaryArgminEstimator μ ν π` minimizes the posterior
expected loss at almost every observation, for the measure `Kernel.boolKernel μ ν ∘ₘ π`. Hence it is
a Bayes estimator (`ProbabilityTheory.IsArgminEstimator.isBayesEstimator`). -/
theorem isArgminEstimator_binaryArgminEstimator (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (π : Measure Bool) [IsFiniteMeasure π] :
    IsArgminEstimator zeroOneLoss (Kernel.boolKernel μ ν) π (binaryArgminEstimator μ ν π) := by
  refine ⟨measurable_binaryArgminEstimator μ ν π, ?_⟩
  filter_upwards [posterior_boolKernel_apply_false μ ν π, posterior_boolKernel_apply_true μ ν π]
    with x h_false h_true
  simp only [lintegral_zeroOneLoss_left, iInf_bool_eq, Bool.compl_singleton, Bool.not_true,
    Bool.not_false, h_false, h_true]
  by_cases h : binaryArgminEstimator μ ν π x = true
  · rw [h]
    simpa [h_false] using binaryArgminEstimator_eq_true_iff.1 h
  · rw [Bool.not_eq_true] at h
    rw [h]
    simpa [h_true] using (binaryArgminEstimator_eq_false_iff.1 h).le

/-- For finite `μ`, `ν` and `π`, the risk of the test `binaryArgminEstimator μ ν π` is the Bayes
risk. -/
theorem avgRisk_binaryArgminEstimator (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure Bool) [IsFiniteMeasure π] :
    avgRisk zeroOneLoss (Kernel.boolKernel μ ν)
      (Kernel.deterministic _ (measurable_binaryArgminEstimator μ ν π)) π =
        bayesBinaryRisk μ ν π :=
  (isArgminEstimator_binaryArgminEstimator μ ν π).isBayesEstimator measurable_uncurry_zeroOneLoss

end MeasureTheory.Measure
