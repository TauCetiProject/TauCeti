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
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Inf
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Lattice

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

The Bayes risk is the total mass of the infimum `π {false} • μ ⊓ π {true} • ν` of the two weighted
measures. The formulas over events and with densities come from this one.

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

* `MeasureTheory.Measure.bayesBinaryRisk_eq_inf_apply_univ`: the Bayes risk is the total mass of the
  infimum of the weighted measures.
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
* `MeasureTheory.Measure.isArgminEstimator_binaryArgminEstimator`: for finite `μ`, `ν` and `π`,
  the test `binaryArgminEstimator μ ν π` minimizes the posterior expected loss.
* `MeasureTheory.Measure.avgRisk_binaryArgminEstimator_of_haveLebesgueDecomposition`: it attains
  the Bayes risk if `μ` and `ν` have Lebesgue decompositions with respect to the law of the
  observation. `MeasureTheory.Measure.avgRisk_binaryArgminEstimator` is the case of σ-finite `μ`,
  `ν` and a finite `π`.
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
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) by the same authors. The
formula with the infimum of the two measures, and the proofs that use it, are not from there.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti

open scoped ENNReal NNReal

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

/-- The Bayes risk is at most `π {false} * μ E + π {true} * ν Eᶜ` for every set `E`. For a
measurable `E`, this is the risk of the test that answers `true` on `E`. -/
theorem bayesBinaryRisk_le_add_compl (μ ν : Measure X) (π : Measure Bool) (E : Set X) :
    bayesBinaryRisk μ ν π ≤ π {false} * μ E + π {true} * ν Eᶜ := by
  have h {F : Set X} (hF : MeasurableSet F) :
      bayesBinaryRisk μ ν π ≤ π {false} * μ F + π {true} * ν Fᶜ := by
    simpa [avgRisk_zeroOneLoss_boolKernel_deterministic, bayesBinaryRisk,
      ← mem_iff_boolIndicator] using bayesRisk_le_avgRisk zeroOneLoss (Kernel.boolKernel μ ν)
        (Kernel.deterministic _ hF.measurable_boolIndicator) π
  refine (h (measurableSet_toMeasurable μ E)).trans ?_
  rw [measure_toMeasurable]
  gcongr
  exact subset_toMeasurable μ E

/-! ### The infimum of the weighted measures -/

/-- The Bayes risk is the total mass of the infimum of the two measures weighted by the prior. -/
theorem bayesBinaryRisk_eq_inf_apply_univ (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = (π {false} • μ ⊓ π {true} • ν) univ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E, -, h_eq⟩ :=
      exists_measurableSet_add_compl_eq_inf_apply_univ (π {false} • μ) (π {true} • ν)
    exact (bayesBinaryRisk_le_add_compl μ ν π E).trans_eq (by simpa using h_eq)
  -- a randomized test `κ` keeps the mass of the infimum `ρ`, and errs at least as much as on `ρ`
  rw [bayesBinaryRisk_eq_iInf_kernel]
  refine le_iInf₂ fun κ _ ↦ ?_
  set ρ := π {false} • μ ⊓ π {true} • ν
  calc ρ univ = (κ ∘ₘ ρ) {true} + (κ ∘ₘ ρ) {false} := by
        rw [← Measure.comp_apply_univ (κ := κ), ← measure_add_measure_compl
          (measurableSet_singleton true), Bool.compl_singleton, Bool.not_true]
    _ ≤ (κ ∘ₘ (π {false} • μ)) {true} + (κ ∘ₘ (π {true} • ν)) {false} :=
        add_le_add (bind_mono_left κ.aemeasurable inf_le_left _)
          (bind_mono_left κ.aemeasurable inf_le_right _)
    _ = _ := by simp

/-- Some nonrandomized test, which answers `true` on the event `E`, attains the Bayes risk. -/
theorem exists_measurableSet_eq_bayesBinaryRisk (μ ν : Measure X) (π : Measure Bool) :
    ∃ E, MeasurableSet E ∧ π {false} * μ E + π {true} * ν Eᶜ = bayesBinaryRisk μ ν π := by
  simpa [bayesBinaryRisk_eq_inf_apply_univ] using
    exists_measurableSet_add_compl_eq_inf_apply_univ (π {false} • μ) (π {true} • ν)

/-- The Bayes risk is the least weighted sum of the two error masses of a nonrandomized test,
which answers `true` on the event `E`. -/
theorem bayesBinaryRisk_eq_iInf_measurableSet (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      ⨅ (E : Set X) (_ : MeasurableSet E), π {false} * μ E + π {true} * ν Eᶜ := by
  obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
  exact le_antisymm (le_iInf₂ fun E _ ↦ bayesBinaryRisk_le_add_compl μ ν π E)
    ((iInf₂_le E hE).trans_eq h_eq)

/-! ### Weights and symmetry -/

/-- Weights on the measures can be moved to the prior. -/
@[simp]
theorem bayesBinaryRisk_smul_smul (μ ν : Measure X) (π : Measure Bool) (a b : ℝ≥0∞) :
    bayesBinaryRisk (a • μ) (b • ν) π =
      bayesBinaryRisk μ ν (boolMeasure (π {false} * a) (π {true} * b)) := by
  simp [bayesBinaryRisk_eq_inf_apply_univ, smul_smul]

/-- The Bayes risk for the prior `π` is the Bayes risk for the prior `boolMeasure 1 1` of the
measures weighted by `π`. -/
theorem bayesBinaryRisk_eq_bayesBinaryRisk_one_one (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      bayesBinaryRisk (π {false} • μ) (π {true} • ν) (boolMeasure 1 1) := by
  simp

/-- The Bayes risk is homogeneous in the prior, also for the factor `∞`. -/
@[simp]
theorem bayesBinaryRisk_smul_prior (μ ν : Measure X) (π : Measure Bool) (c : ℝ≥0∞) :
    bayesBinaryRisk μ ν (c • π) = c * bayesBinaryRisk μ ν π := by
  have h_smul (E : Set X) : (c • π) {false} * μ E + (c • π) {true} * ν Eᶜ =
      c * (π {false} * μ E + π {true} * ν Eᶜ) := by
    simp [mul_add, mul_assoc]
  refine le_antisymm ?_ ?_
  · obtain ⟨E, -, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
    rw [← h_eq, ← h_smul]
    exact bayesBinaryRisk_le_add_compl μ ν _ E
  · obtain ⟨E, -, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν (c • π)
    rw [← h_eq, h_smul]
    gcongr
    exact bayesBinaryRisk_le_add_compl μ ν π E

/-- Exchanging the two points of `Bool` in the prior amounts to exchanging the two measures. -/
@[simp]
theorem bayesBinaryRisk_map_not (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν (π.map not) = bayesBinaryRisk ν μ π := by
  simp [bayesBinaryRisk_eq_inf_apply_univ, inf_comm]

/-- Exchanging the two measures together with their weights does not change the Bayes risk. -/
theorem bayesBinaryRisk_comm (μ ν : Measure X) (a b : ℝ≥0∞) :
    bayesBinaryRisk μ ν (boolMeasure a b) = bayesBinaryRisk ν μ (boolMeasure b a) := by
  rw [← map_not_boolMeasure, bayesBinaryRisk_map_not]

/-! ### Bounds and data processing -/

/-- The Bayes risk is at most the risks of the two constant tests. -/
theorem bayesBinaryRisk_le_min (μ ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ ν π ≤ min (π {false} * μ univ) (π {true} * ν univ) :=
  le_min (by simpa using bayesBinaryRisk_le_add_compl μ ν π univ)
    (by simpa using bayesBinaryRisk_le_add_compl μ ν π ∅)

@[simp]
theorem bayesBinaryRisk_zero_left (ν : Measure X) (π : Measure Bool) :
    bayesBinaryRisk 0 ν π = 0 := by
  simpa using bayesBinaryRisk_le_min 0 ν π

@[simp]
theorem bayesBinaryRisk_zero_right (μ : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ 0 π = 0 := by
  simpa using bayesBinaryRisk_le_min μ 0 π

@[simp]
theorem bayesBinaryRisk_of_measure_false_eq_zero (μ ν : Measure X) (h : π {false} = 0) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa [h] using bayesBinaryRisk_le_min μ ν π

@[simp]
theorem bayesBinaryRisk_of_measure_true_eq_zero (μ ν : Measure X) (h : π {true} = 0) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa [h] using bayesBinaryRisk_le_min μ ν π

@[simp, aesop (rule_sets := [finiteness]) 95% apply]
theorem bayesBinaryRisk_ne_top_left (μ ν : Measure X) [IsFiniteMeasure μ] (π : Measure Bool)
    (h : π {false} ≠ ∞ := by finiteness) : bayesBinaryRisk μ ν π ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness) ((bayesBinaryRisk_le_min μ ν π).trans (min_le_left _ _))

@[simp, aesop (rule_sets := [finiteness]) 95% apply]
theorem bayesBinaryRisk_ne_top_right (μ ν : Measure X) [IsFiniteMeasure ν] (π : Measure Bool)
    (h : π {true} ≠ ∞ := by finiteness) : bayesBinaryRisk μ ν π ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness) ((bayesBinaryRisk_le_min μ ν π).trans (min_le_right _ _))

/-- Two mutually singular measures can be told apart without error. -/
theorem MutuallySingular.bayesBinaryRisk_eq_zero (h : μ ⟂ₘ ν) (π : Measure Bool) :
    bayesBinaryRisk μ ν π = 0 := by
  simpa using bayesBinaryRisk_le_add_compl μ ν π h.nullSet

/-- If both hypotheses have positive weight, the Bayes risk vanishes if and only if the two
measures are mutually singular. -/
theorem bayesBinaryRisk_eq_zero_iff_mutuallySingular (h_false : π {false} ≠ 0)
    (h_true : π {true} ≠ 0) :
    bayesBinaryRisk μ ν π = 0 ↔ μ ⟂ₘ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.bayesBinaryRisk_eq_zero π⟩
  obtain ⟨E, hE, h_eq⟩ := exists_measurableSet_eq_bayesBinaryRisk μ ν π
  simp only [h, add_eq_zero, mul_eq_zero, h_false, h_true, false_or] at h_eq
  exact ⟨E, hE, h_eq⟩

/-- **Data processing inequality** for the test between two measures: applying a Markov kernel to
the observation does not decrease the Bayes risk. -/
theorem bayesBinaryRisk_le_bayesBinaryRisk_comp (μ ν : Measure X) (π : Measure Bool)
    (η : Kernel X Y) [IsMarkovKernel η] :
    bayesBinaryRisk μ ν π ≤ bayesBinaryRisk (η ∘ₘ μ) (η ∘ₘ ν) π := by
  simpa [bayesBinaryRisk, Kernel.comp_boolKernel] using
    bayesRisk_le_bayesRisk_comp zeroOneLoss (Kernel.boolKernel μ ν) π η

/-! ### Densities -/

/-- The Bayes risk of the test between two measures given by densities with respect to `ζ`, where
the first one may have in addition a part `ρ` which is singular with respect to the second one. This
part does not contribute. -/
theorem MutuallySingular.bayesBinaryRisk_add_withDensity {ρ ζ : Measure X} {p q : X → ℝ≥0∞}
    (hρ : ρ ⟂ₘ ζ.withDensity q) (hp : AEMeasurable p ζ) (hq : AEMeasurable q ζ)
    (π : Measure Bool) :
    bayesBinaryRisk (ρ + ζ.withDensity p) (ζ.withDensity q) π =
      ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ := by
  have hρ' : π {false} • ρ ⟂ₘ ζ.withDensity (π {true} • q) := by
    rw [withDensity_smul₀ _ hq]
    exact ((hρ.smul _).symm.smul _).symm
  rw [bayesBinaryRisk_eq_inf_apply_univ, smul_add, ← withDensity_smul₀ _ hp,
    ← withDensity_smul₀ _ hq, inf_comm, hρ'.inf_add_eq_inf,
    ← withDensity_inf (hq.const_smul _) (hp.const_smul _),
    withDensity_apply _ .univ, setLIntegral_univ]
  exact lintegral_congr fun x ↦ min_comm _ _

/-- The Bayes risk of the test between two measures given by densities with respect to `ζ`. -/
theorem bayesBinaryRisk_withDensity (ζ : Measure X) {p q : X → ℝ≥0∞} (hp : AEMeasurable p ζ)
    (hq : AEMeasurable q ζ) (π : Measure Bool) :
    bayesBinaryRisk (ζ.withDensity p) (ζ.withDensity q) π =
      ∫⁻ x, min (π {false} * p x) (π {true} * q x) ∂ζ := by
  simpa using (MutuallySingular.zero_left (μ := ζ.withDensity q)).bayesBinaryRisk_add_withDensity
    hp hq π

/-- The Bayes risk of the test between two measures on `Bool`, with arbitrary masses: at each point,
the best test pays the least weighted mass. -/
theorem bayesBinaryRisk_boolMeasure (π : Measure Bool) (c d c' d' : ℝ≥0∞) :
    bayesBinaryRisk (boolMeasure c d) (boolMeasure c' d') π =
      min (π {false} * c) (π {true} * c') + min (π {false} * d) (π {true} * d') := by
  have h (a b : ℝ≥0∞) :
      boolMeasure a b = (boolMeasure 1 1).withDensity fun x ↦ if x then b else a := by simp
  rw [h c, h c', bayesBinaryRisk_withDensity _ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  simp

/-- When the two measures are equal, the best test ignores the observation. -/
@[simp]
theorem bayesBinaryRisk_self (μ : Measure X) (π : Measure Bool) :
    bayesBinaryRisk μ μ π = min (π {false}) (π {true}) * μ univ := by
  simpa using bayesBinaryRisk_withDensity μ (p := fun _ ↦ 1) (q := fun _ ↦ 1) aemeasurable_const
    aemeasurable_const π

/-- If `ν ≪ ζ`, and `μ` and `ν` have Lebesgue decompositions with respect to `ζ`, the Bayes risk is
the integral of the least weighted density with respect to `ζ`. The part of `μ` which is singular
with respect to `ζ` does not contribute. If `μ ≪ ζ` instead, under the same two decomposition
hypotheses, exchange the measures with `MeasureTheory.Measure.bayesBinaryRisk_comm`. -/
theorem AbsolutelyContinuous.bayesBinaryRisk_eq_lintegral_min {ζ : Measure X}
    [μ.HaveLebesgueDecomposition ζ] [ν.HaveLebesgueDecomposition ζ] (hν : ν ≪ ζ)
    (π : Measure Bool) :
    bayesBinaryRisk μ ν π =
      ∫⁻ x, min (π {false} * μ.rnDeriv ζ x) (π {true} * ν.rnDeriv ζ x) ∂ζ := by
  have h := ((μ.mutuallySingular_singularPart ζ).mono_ac .rfl
    (withDensity_absolutelyContinuous ζ (ν.rnDeriv ζ))).bayesBinaryRisk_add_withDensity
    (μ.measurable_rnDeriv ζ).aemeasurable (ν.measurable_rnDeriv ζ).aemeasurable π
  rwa [singularPart_add_rnDeriv, withDensity_rnDeriv_eq _ _ hν] at h

/-- The Bayes risk as an integral with respect to `ν`, if `μ` has a Lebesgue decomposition with
respect to `ν`. -/
theorem bayesBinaryRisk_eq_lintegral_min_rnDeriv (μ ν : Measure X)
    [μ.HaveLebesgueDecomposition ν] (π : Measure Bool) :
    bayesBinaryRisk μ ν π = ∫⁻ x, min (π {false} * μ.rnDeriv ν x) (π {true}) ∂ν := by
  have h := ((μ.mutuallySingular_singularPart ν).mono_ac .rfl
    (withDensity_absolutelyContinuous ν 1)).bayesBinaryRisk_add_withDensity
    (μ.measurable_rnDeriv ν).aemeasurable aemeasurable_one π
  simpa [singularPart_add_rnDeriv, withDensity_one] using h

/-! ### The optimal test -/

/-- The test between `μ` and `ν` that answers `true` where
`π {false} * dμ/dξ ≤ π {true} * dν/dξ`, for the law `ξ = π {true} • ν + π {false} • μ` of the
observation (`ProbabilityTheory.boolKernel_comp_measure`). For finite `μ`, `ν` and `π`, it maximizes
the posterior probability of the answer at `ξ`-almost every observation
(`MeasureTheory.Measure.isArgminEstimator_binaryArgminEstimator`). If `μ` and `ν` have Lebesgue
decompositions with respect to `ξ`, it attains the Bayes risk
(`MeasureTheory.Measure.avgRisk_binaryArgminEstimator_of_haveLebesgueDecomposition`). -/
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

/-- If `μ` and `ν` have Lebesgue decompositions with respect to the law
`Kernel.boolKernel μ ν ∘ₘ π` of the observation, the risk of the test
`binaryArgminEstimator μ ν π` is the Bayes risk. -/
theorem avgRisk_binaryArgminEstimator_of_haveLebesgueDecomposition (μ ν : Measure X)
    (π : Measure Bool) [μ.HaveLebesgueDecomposition (Kernel.boolKernel μ ν ∘ₘ π)]
    [ν.HaveLebesgueDecomposition (Kernel.boolKernel μ ν ∘ₘ π)] :
    avgRisk zeroOneLoss (Kernel.boolKernel μ ν)
      (Kernel.deterministic _ (measurable_binaryArgminEstimator μ ν π)) π =
        bayesBinaryRisk μ ν π := by
  set ξ := Kernel.boolKernel μ ν ∘ₘ π with hξ
  rw [boolKernel_comp_measure] at hξ
  -- each weighted measure has a density with respect to the law `ξ` of the observation
  have hμ : ξ.withDensity (fun x ↦ π {false} * μ.rnDeriv ξ x) = π {false} • μ :=
    withDensity_const_mul_rnDeriv_eq μ ξ
      (absolutelyContinuous_of_le (hξ ▸ Measure.le_add_left le_rfl))
  have hν : ξ.withDensity (fun x ↦ π {true} * ν.rnDeriv ξ x) = π {true} • ν :=
    withDensity_const_mul_rnDeriv_eq ν ξ
      (absolutelyContinuous_of_le (hξ ▸ Measure.le_add_right le_rfl))
  set E := {x | binaryArgminEstimator μ ν π x = true} with hE
  have hEm : MeasurableSet E :=
    measurable_binaryArgminEstimator μ ν π (measurableSet_singleton true)
  -- the two weighted error masses are integrals of the weighted densities
  have h_false : π {false} * μ E = ∫⁻ x in E, π {false} * μ.rnDeriv ξ x ∂ξ := by
    rw [← withDensity_apply _ hEm, hμ, smul_apply, smul_eq_mul]
  have h_true : π {true} * ν Eᶜ = ∫⁻ x in Eᶜ, π {true} * ν.rnDeriv ξ x ∂ξ := by
    rw [← withDensity_apply _ hEm.compl, hν, smul_apply, smul_eq_mul]
  have h_risk : bayesBinaryRisk μ ν π =
      ∫⁻ x, min (π {false} * μ.rnDeriv ξ x) (π {true} * ν.rnDeriv ξ x) ∂ξ := by
    rw [bayesBinaryRisk_eq_bayesBinaryRisk_one_one, ← hμ, ← hν,
      bayesBinaryRisk_withDensity _ (by fun_prop) (by fun_prop)]
    simp
  rw [avgRisk_zeroOneLoss_boolKernel_deterministic, ← hE, h_false, h_true, h_risk]
  conv_rhs => rw [← lintegral_add_compl _ hEm]
  congr 1
  · refine setLIntegral_congr_fun hEm fun x hx ↦ (min_eq_left ?_).symm
    exact binaryArgminEstimator_eq_true_iff.1 hx
  · refine setLIntegral_congr_fun hEm.compl fun x hx ↦ (min_eq_right ?_).symm
    exact (binaryArgminEstimator_eq_false_iff.1 (Bool.eq_false_iff.2 hx)).le

/-- For σ-finite `μ`, `ν` and a finite prior `π`, the risk of the test
`binaryArgminEstimator μ ν π` is the Bayes risk. -/
theorem avgRisk_binaryArgminEstimator (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (π : Measure Bool) [IsFiniteMeasure π] :
    avgRisk zeroOneLoss (Kernel.boolKernel μ ν)
      (Kernel.deterministic _ (measurable_binaryArgminEstimator μ ν π)) π =
        bayesBinaryRisk μ ν π := by
  have : SigmaFinite (Kernel.boolKernel μ ν ∘ₘ π) := by
    rw [boolKernel_comp_measure]
    lift π {true} to ℝ≥0 using measure_ne_top π _ with a
    lift π {false} to ℝ≥0 using measure_ne_top π _ with b
    rw [coe_nnreal_smul, coe_nnreal_smul]
    infer_instance
  exact avgRisk_binaryArgminEstimator_of_haveLebesgueDecomposition μ ν π

end MeasureTheory.Measure
