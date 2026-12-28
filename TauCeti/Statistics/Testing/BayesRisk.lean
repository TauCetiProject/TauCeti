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

/-!
# The Bayes risk of the test between two measures

Consider the test between two measures `μ` and `ν` on `X`, for a prior `π` on `Bool`: the point
`false` stands for `μ` and `true` for `ν`. This is the estimation problem with parameter space
`Bool`, observation kernel `Kernel.boolKernel μ ν` and the 0–1 loss. Its Bayes risk
`TauCeti.bayesBinaryRisk μ ν π` is the least weighted sum `π {false} * α + π {true} * β` of the
error probabilities `α` under `μ` and `β` under `ν` of a randomized test. For s-finite measures it
is the least value of `π {false} * μ E + π {true} * ν Eᶜ`, where `E` is the event on which the test
answers `true`. The measures and the prior need not have mass `1`.

If `ζ` is a measure with `ν ≪ ζ`, the Bayes risk is the integral
`∫⁻ x, min (π {false} * μ.rnDeriv ζ x) (π {true} * ν.rnDeriv ζ x) ∂ζ`. The part of `μ` which is
singular with respect to `ζ` does not contribute. In particular one may take `ζ = ν`.

## Main definitions

* `TauCeti.bayesBinaryRisk μ ν π`: the Bayes risk of the test between `μ` and `ν` for the
  prior `π`.
* `TauCeti.binaryArgminEstimator μ ν π`: the test that answers `true` where the weighted density
  of `ν` is at least that of `μ`.

## Main statements

* `TauCeti.bayesBinaryRisk_eq_iInf_kernel`, `TauCeti.bayesBinaryRisk_eq_iInf_measurableSet`: the
  Bayes risk as an infimum over randomized tests and over events.
* `TauCeti.bayesBinaryRisk_withDensity`, `TauCeti.bayesBinaryRisk_eq_lintegral_min`,
  `TauCeti.bayesBinaryRisk_eq_lintegral_min_rnDeriv`: the integral formulas.
* `TauCeti.isArgminEstimator_binaryArgminEstimator`,
  `TauCeti.avgRisk_binaryArgminEstimator`: the test `binaryArgminEstimator μ ν π` attains the
  Bayes risk.
* `TauCeti.bayesBinaryRisk_smul_smul`, `TauCeti.bayesBinaryRisk_smul_prior`,
  `TauCeti.bayesBinaryRisk_map_not`: weights and exchange of the two hypotheses.
* `TauCeti.bayesBinaryRisk_le_min`, `TauCeti.bayesBinaryRisk_self`,
  `TauCeti.bayesBinaryRisk_eq_zero_iff_mutuallySingular`: bounds and extreme cases.
* `TauCeti.bayesBinaryRisk_le_bayesBinaryRisk_comp`: the data processing inequality.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Testing/Binary.lean` by Rémy Degenne and Lorenzo Luccioli; that file is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) by the same authors.
-/

public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X} {π : Measure Bool}

/-- The Bayes risk of the test between `μ` (hypothesis `false`) and `ν` (hypothesis `true`), for
the prior `π` and the 0–1 loss. -/
noncomputable def bayesBinaryRisk (μ ν : Measure X) (π : Measure Bool) : ℝ≥0∞ :=
  bayesRisk zeroOneLoss (Kernel.boolKernel μ ν) π

theorem bayesBinaryRisk_def (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = bayesRisk zeroOneLoss (Kernel.boolKernel μ ν) π := (rfl)

/-! ### Randomized tests -/

/-- The average risk of a randomized test `κ` between `μ` and `ν` is the sum of its two error
probabilities weighted by the prior. -/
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

/-- The Bayes risk is the least weighted sum of the two error probabilities of a randomized
test. -/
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

/-- The Bayes risk is homogeneous in the prior. -/
theorem bayesBinaryRisk_smul_prior (μ ν : Measure X) (π : Measure Bool) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    bayesBinaryRisk μ ν (c • π) = c * bayesBinaryRisk μ ν π :=
  bayesRisk_smul_prior _ _ _ hc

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

@[simp]
theorem bayesBinaryRisk_zero_prior (μ ν : Measure X) : bayesBinaryRisk μ ν 0 = 0 := by
  simpa using bayesBinaryRisk_le_min μ ν 0

theorem bayesBinaryRisk_of_measure_false_eq_zero (μ ν : Measure X) (h : π {false} = 0) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa [h] using bayesBinaryRisk_le_min μ ν π

theorem bayesBinaryRisk_of_measure_true_eq_zero (μ ν : Measure X) (h : π {true} = 0) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa [h] using bayesBinaryRisk_le_min μ ν π

theorem bayesBinaryRisk_ne_top (μ ν : Measure X) [IsFiniteMeasure μ] (π : Measure Bool)
    [IsFiniteMeasure π] : bayesBinaryRisk μ ν π ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness) ((bayesBinaryRisk_le_min μ ν π).trans (min_le_left _ _))

/-- When the two measures are equal, the best test ignores the observation. -/
@[simp]
theorem bayesBinaryRisk_self (μ : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ μ π = min (π {false}) (π {true}) * μ univ := by
  refine le_antisymm (by simpa [min_mul_mul_right] using bayesBinaryRisk_le_min μ μ π) ?_
  rw [bayesBinaryRisk_eq_iInf_kernel]
  refine le_iInf₂ fun κ _ ↦ ?_
  have h : μ univ = (κ ∘ₘ μ) {true} + (κ ∘ₘ μ) {false} := by
    rw [← Measure.comp_apply_univ (κ := κ),
      ← measure_add_measure_compl (measurableSet_singleton true)]
    simp
  rw [h, mul_add]
  gcongr
  exacts [min_le_left _ _, min_le_right _ _]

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
  have h_mono {ρ ρ' : Measure X} (h : ρ ≤ ρ') (b : Bool) : (κ ∘ₘ ρ) {b} ≤ (κ ∘ₘ ρ') {b} := by
    rw [Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable,
      Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable]
    exact lintegral_mono' h le_rfl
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

/-- If `ν` has density `q` with respect to `ζ`, and the part of `μ` which is not singular with
respect to `ζ` has density `p`, then some event attains the integral of the least weighted
density. -/
private theorem exists_measurableSet_le_lintegral_min {ζ s : Measure X} {p q : X → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) (hs : s ⟂ₘ ζ) (π : Measure Bool) :
    ∃ E, MeasurableSet E ∧
      π {false} * (s + ζ.withDensity p) E + π {true} * (ζ.withDensity q) Eᶜ ≤
        ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ := by
  -- the event where the weighted density of `ν` is the larger one, without a `ζ`-null set that
  -- carries `s`
  set F := {x | π {false} * p x ≤ π {true} * q x}
  have hF : MeasurableSet F := measurableSet_le (hp.const_mul _) (hq.const_mul _)
  have hE := hF.inter hs.measurableSet_nullSet
  have h_null : ζ.withDensity q hs.nullSetᶜ = 0 :=
    withDensity_absolutelyContinuous ζ q hs.measure_compl_nullSet
  refine ⟨F ∩ hs.nullSet, hE, ?_⟩
  have h_false : (s + ζ.withDensity p) (F ∩ hs.nullSet) ≤ ∫⁻ x in F, p x ∂ζ := by
    rw [add_apply, measure_mono_null inter_subset_right hs.measure_nullSet, zero_add,
      withDensity_apply _ hE]
    exact lintegral_mono_set inter_subset_left
  have h_true : ζ.withDensity q (F ∩ hs.nullSet)ᶜ ≤ ∫⁻ x in Fᶜ, q x ∂ζ := by
    rw [compl_inter, ← withDensity_apply _ hF.compl]
    simpa [h_null] using measure_union_le (μ := ζ.withDensity q) Fᶜ hs.nullSetᶜ
  grw [h_false, h_true]
  rw [← lintegral_const_mul _ hp, ← lintegral_const_mul _ hq,
    ← lintegral_add_compl (fun x ↦ min _ _) hF]
  refine add_le_add (setLIntegral_mono' hF fun x hx ↦ le_min le_rfl hx)
    (setLIntegral_mono' hF.compl fun x hx ↦ le_min (not_le.1 hx).le le_rfl)

/-- The Bayes risk of the test between two measures given by densities with respect to `ζ`. -/
theorem bayesBinaryRisk_withDensity (ζ : Measure X) {p q : X → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (π : Measure Bool) :
    bayesBinaryRisk (ζ.withDensity p) (ζ.withDensity q) π =
      ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ := by
  refine le_antisymm ?_ (lintegral_min_le_bayesBinaryRisk hp hq le_rfl le_rfl π)
  obtain ⟨E, hE, h_le⟩ := exists_measurableSet_le_lintegral_min hp hq
    (Measure.MutuallySingular.zero_left (μ := ζ)) π
  rw [zero_add] at h_le
  exact (bayesBinaryRisk_le_measurableSet _ _ π hE).trans h_le

/-- The Bayes risk is the integral of the least weighted density with respect to any measure `ζ`
with `ν ≪ ζ`. The part of `μ` which is singular with respect to `ζ` does not contribute. For
`μ ≪ ζ` and `ν` arbitrary, use `TauCeti.bayesBinaryRisk_comm`. -/
theorem bayesBinaryRisk_eq_lintegral_min {ζ : Measure X} [μ.HaveLebesgueDecomposition ζ]
    [ν.HaveLebesgueDecomposition ζ] (hν : ν ≪ ζ) (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      ∫⁻ x, min (π {false} * μ.rnDeriv ζ x) (π {true} * ν.rnDeriv ζ x) ∂ζ := by
  refine le_antisymm ?_ (lintegral_min_le_bayesBinaryRisk (μ.measurable_rnDeriv ζ)
    (ν.measurable_rnDeriv ζ) (μ.withDensity_rnDeriv_le ζ) (ν.withDensity_rnDeriv_le ζ) π)
  obtain ⟨E, hE, h_le⟩ := exists_measurableSet_le_lintegral_min (μ.measurable_rnDeriv ζ)
    (ν.measurable_rnDeriv ζ) (μ.mutuallySingular_singularPart ζ) π
  rw [Measure.singularPart_add_rnDeriv, Measure.withDensity_rnDeriv_eq _ _ hν] at h_le
  exact (bayesBinaryRisk_le_measurableSet μ ν π hE).trans h_le

/-- The Bayes risk as an integral with respect to `ν`. -/
theorem bayesBinaryRisk_eq_lintegral_min_rnDeriv (μ ν : Measure X)
    [μ.HaveLebesgueDecomposition ν] (π : Measure Bool) :
    bayesBinaryRisk μ ν π = ∫⁻ x, min (π {false} * μ.rnDeriv ν x) (π {true}) ∂ν := by
  have h_one : ν.withDensity (fun _ ↦ 1) = ν := withDensity_one
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE, h_le⟩ := exists_measurableSet_le_lintegral_min (μ.measurable_rnDeriv ν)
      measurable_const (μ.mutuallySingular_singularPart ν) (q := fun _ ↦ 1) π
    rw [Measure.singularPart_add_rnDeriv, h_one] at h_le
    simpa using (bayesBinaryRisk_le_measurableSet μ ν π hE).trans h_le
  · simpa using lintegral_min_le_bayesBinaryRisk (μ.measurable_rnDeriv ν) measurable_const
      (μ.withDensity_rnDeriv_le ν) h_one.le π

/-- Some nonrandomized test attains the Bayes risk between two s-finite measures. -/
theorem exists_measurableSet_eq_bayesBinaryRisk (μ ν : Measure X) [SFinite μ] [SFinite ν]
    (π : Measure Bool) :
    ∃ E, MeasurableSet E ∧ π {false} * μ E + π {true} * ν Eᶜ = bayesBinaryRisk μ ν π := by
  obtain ⟨ζ, _, hζ, -⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  obtain ⟨E, hE, h_le⟩ := exists_measurableSet_le_lintegral_min (μ.measurable_rnDeriv ζ)
    (ν.measurable_rnDeriv ζ) (μ.mutuallySingular_singularPart ζ) π
  rw [Measure.singularPart_add_rnDeriv, Measure.withDensity_rnDeriv_eq _ _ hζ,
    ← bayesBinaryRisk_eq_lintegral_min hζ] at h_le
  exact ⟨E, hE, h_le.antisymm (bayesBinaryRisk_le_measurableSet μ ν π hE)⟩

/-- The Bayes risk is the least weighted sum of the two error probabilities of a nonrandomized
test, which answers `true` on the event `E`. -/
theorem bayesBinaryRisk_eq_iInf_measurableSet (μ ν : Measure X) [SFinite μ] [SFinite ν]
    (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      ⨅ (E : Set X) (_ : MeasurableSet E), π {false} * μ E + π {true} * ν Eᶜ := by
  obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
  exact le_antisymm (le_iInf₂ fun _ ↦ bayesBinaryRisk_le_measurableSet μ ν π)
    ((iInf₂_le E hE).trans_eq h_eq)

/-- Two mutually singular measures can be told apart without error. -/
theorem bayesBinaryRisk_of_mutuallySingular (h : μ ⟂ₘ ν) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa using bayesBinaryRisk_le_measurableSet μ ν π h.measurableSet_nullSet

/-- If both hypotheses have positive weight, the Bayes risk vanishes if and only if the two
measures are mutually singular. -/
theorem bayesBinaryRisk_eq_zero_iff_mutuallySingular [SFinite μ] [SFinite ν]
    (h_false : π {false} ≠ 0) (h_true : π {true} ≠ 0) :
    bayesBinaryRisk μ ν π = 0 ↔ μ ⟂ₘ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ bayesBinaryRisk_of_mutuallySingular h π⟩
  obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
  simp only [h, add_eq_zero, mul_eq_zero, h_false, h_true, false_or] at h_eq
  exact ⟨E, hE, h_eq⟩

/-! ### The optimal test -/

open Classical in
/-- The test between `μ` and `ν` that answers `true` where
`π {false} * dμ/dξ ≤ π {true} * dν/dξ`, for the law `ξ = π {true} • ν + π {false} • μ` of the
observation (`ProbabilityTheory.boolKernel_comp_measure`). It maximizes the posterior
probability of the answer. -/
noncomputable def binaryArgminEstimator (μ ν : Measure X) (π : Measure Bool) (x : X) : Bool :=
  decide (π {false} * μ.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x ≤
    π {true} * ν.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x)

@[simp]
theorem binaryArgminEstimator_eq_true_iff {x : X} :
    binaryArgminEstimator μ ν π x = true ↔
      π {false} * μ.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x ≤
        π {true} * ν.rnDeriv (Kernel.boolKernel μ ν ∘ₘ π) x := by
  simp [binaryArgminEstimator]

@[fun_prop]
theorem measurable_binaryArgminEstimator (μ ν : Measure X) (π : Measure Bool) :
    Measurable (binaryArgminEstimator μ ν π) := by
  refine measurable_to_bool ?_
  simp only [preimage, mem_singleton_iff, binaryArgminEstimator_eq_true_iff]
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- `binaryArgminEstimator μ ν π` minimizes the posterior expected loss, hence it is a Bayes
estimator (`ProbabilityTheory.IsArgminEstimator.isBayesEstimator`). -/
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
  · have h' := (not_le.1 (binaryArgminEstimator_eq_true_iff.not.1 h)).le
    rw [Bool.eq_false_of_not_eq_true h]
    simpa [h_true] using h'

/-- The risk of the test `binaryArgminEstimator μ ν π` is the Bayes risk. -/
theorem avgRisk_binaryArgminEstimator (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure Bool) [IsFiniteMeasure π] :
    avgRisk zeroOneLoss (Kernel.boolKernel μ ν)
      (Kernel.deterministic _ (measurable_binaryArgminEstimator μ ν π)) π =
        bayesBinaryRisk μ ν π :=
  (isArgminEstimator_binaryArgminEstimator μ ν π).isBayesEstimator measurable_uncurry_zeroOneLoss

end TauCeti
