/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Rémy Degenne, Gaëtan Serré
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Basic
public import TauCeti.Statistics.EValue.EffectiveNull
public import TauCeti.Statistics.EValue.Utility.Log
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.EReal.Bind
import TauCeti.MeasureTheory.Integral.EReal.Jensen
import TauCeti.MeasureTheory.Integral.EReal.Measure
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The maximal expected utility of an e-variable

Let `S` be a set of measures, the null hypothesis, let `P` be a measure, the alternative, and let
`U` be a utility of an e-value. The *maximal expected utility* is the supremum of `∫ U(X) dP` over
the e-variables `X` for `S`. For the logarithm it is the greatest expected growth rate of the
evidence against `S` under `P`. The integral is the extended one, so the supremum is defined for all
`P`, `S` and `U`, with values in `[-∞, ∞]`.

Utilities are concave, so drawing the e-value at random after seeing the data does not improve on
e-variables. It follows that a Markov kernel, applied to the alternative and to the null, does not
increase the maximal expected utility.

## Main definitions

* `MeasureTheory.Measure.maxEVarUtility P S U`: the supremum of the expected utilities under
  `P` of the e-variables for `S`.
* `MeasureTheory.Measure.maxRandEVarUtility P S U`: the same for randomized e-variables.

## Main statements

* `MeasureTheory.Measure.isLUB_maxEVarUtility`, `MeasureTheory.Measure.isLUB_maxEVarUtility_log`:
  the maximal expected utility is the least upper bound of the set of the expected utilities. So it
  is equal to the greatest expected utility, if there is one.
* `MeasureTheory.Measure.maxRandEVarUtility_eq_maxEVarUtility`: randomization does not
  increase the maximal expected utility.
* `MeasureTheory.Measure.maxEVarUtility_comp_le`, `MeasureTheory.Measure.maxEVarUtility_map_le`:
  data processing for Markov kernels and for measurable maps.
* `MeasurableEmbedding.maxEVarUtility_map`: equality for measurable embeddings.
* `MeasurableEquiv.maxEVarUtility_map`, `Function.Involutive.maxEVarUtility_map`: a measurable
  equivalence can be moved from the alternative to the null.
* `MeasureTheory.Measure.maxEVarUtility_anti`, `MeasureTheory.Measure.maxEVarUtility_empty`,
  `MeasureTheory.Measure.maxEVarUtility_log_nonneg`: order properties.
* `TauCeti.isGreatest_erealIntegral_of_mem_effectiveSet`,
  `MeasureTheory.Measure.maxEVarUtility_eq_of_mem_effectiveSet`: if the alternative is a probability
  measure in the effective null, and the measures of the null have mass at most `1`, the greatest
  expected utility of an e-variable is `U 1`. For the logarithm and a probability measure in such a
  null, this is `TauCeti.isGreatest_erealIntegral_log_of_mem`, with value `0`.
* `MeasureTheory.Measure.maxEVarUtility_bind_le`, `MeasureTheory.Measure.convexOn_maxEVarUtility`:
  the maximal expected utility for a mixture of alternatives is at most the mean of the maximal
  expected utilities. In particular it is a convex function of the alternative.
* `MeasureTheory.Measure.maxEVarUtility_zero_measure`,
  `MeasureTheory.Measure.maxEVarUtility_smul_measure`: it vanishes for the zero alternative and is
  homogeneous in the alternative.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/DPI.lean` by Rémy Degenne and Gaëtan Serré, declarations `maxUtility`,
`maxRandUtility`, `IsEVar.eintegral_le_maxUtility`, `maxUtility_empty`, `maxUtility_anti`,
`maxRandUtility_eq_maxUtility`, `maxUtility_comp_le`, `maxUtility_map_le`,
`MeasurableEmbedding.maxUtility_map_eq`, `maxUtility_nonneg`, `convexOn_maxUtility` and
`maxUtility_involutive`.
-/

public section

open ProbabilityTheory Set TauCeti unitInterval
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {X : 𝓧 → ℝ≥0∞} {κ : Kernel 𝓧 ℝ≥0∞} {S T : Set (Measure 𝓧)} {U : EVarUtility} {c : EReal}

/-- The *maximal expected utility* under `P` of an e-variable for `S`: the supremum of the extended
integrals `∫ U(X) dP` over the e-variables `X` for `S`. -/
noncomputable def maxEVarUtility (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) : EReal :=
  ⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun ω ↦ U (X ω))

/-- The *maximal expected utility* under `P` of a randomized e-variable for `S`: the supremum of the
extended integrals of `U` against the law `κ ∘ₘ P` of the e-value, over the randomized e-variables
`κ` for `S`. It is equal to `MeasureTheory.Measure.maxEVarUtility P S U`, see
`MeasureTheory.Measure.maxRandEVarUtility_eq_maxEVarUtility`. -/
noncomputable def maxRandEVarUtility (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    EReal :=
  ⨆ (κ : Kernel 𝓧 ℝ≥0∞) (_ : IsRandEVar κ S), erealIntegral (κ ∘ₘ P) U

/-- The definition of the maximal expected utility. -/
theorem maxEVarUtility_def (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxEVarUtility P S U =
      ⨆ (X : 𝓧 → ℝ≥0∞) (_ : IsEVar X S), erealIntegral P (fun ω ↦ U (X ω)) := (rfl)

/-- The definition of the maximal expected utility for randomized e-variables. -/
theorem maxRandEVarUtility_def (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxRandEVarUtility P S U =
      ⨆ (κ : Kernel 𝓧 ℝ≥0∞) (_ : IsRandEVar κ S), erealIntegral (κ ∘ₘ P) U := (rfl)

/-- The expected utility of an e-variable is at most the maximal expected utility. -/
theorem _root_.TauCeti.IsEVar.erealIntegral_le_maxEVarUtility (hX : IsEVar X S) (P : Measure 𝓧)
    (U : EVarUtility) : erealIntegral P (fun ω ↦ U (X ω)) ≤ maxEVarUtility P S U :=
  le_iSup₂ (f := fun X (_ : IsEVar X S) ↦ erealIntegral P (fun ω ↦ U (X ω))) X hX

/-- An upper bound for the maximal expected utility is an upper bound for the expected utilities of
all e-variables. -/
theorem maxEVarUtility_le_iff {P : Measure 𝓧} :
    maxEVarUtility P S U ≤ c ↔ ∀ X, IsEVar X S → erealIntegral P (fun ω ↦ U (X ω)) ≤ c :=
  iSup₂_le_iff

/-- The maximal expected utility is the least upper bound of the set of the expected utilities of
the e-variables. -/
theorem isLUB_maxEVarUtility (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    IsLUB ((fun X ↦ erealIntegral P fun ω ↦ U (X ω)) '' {X | IsEVar X S})
      (maxEVarUtility P S U) :=
  ⟨forall_mem_image.2 fun _ hX ↦ hX.erealIntegral_le_maxEVarUtility P U,
    fun _ hc ↦ maxEVarUtility_le_iff.2 fun _ hX ↦ hc (mem_image_of_mem _ hX)⟩

/-- The maximal expected logarithm is the least upper bound of the set of the expected logarithms of
the e-variables. -/
theorem isLUB_maxEVarUtility_log (P : Measure 𝓧) (S : Set (Measure 𝓧)) :
    IsLUB ((fun X ↦ erealIntegral P fun ω ↦ ENNReal.log (X ω)) '' {X | IsEVar X S})
      (maxEVarUtility P S .log) := by
  simpa only [EVarUtility.log_apply] using isLUB_maxEVarUtility P S .log

/-- The expected utility of a randomized e-variable is at most the maximal expected utility for
randomized e-variables. -/
theorem _root_.TauCeti.IsRandEVar.erealIntegral_le_maxRandEVarUtility (hκ : IsRandEVar κ S)
    (P : Measure 𝓧) (U : EVarUtility) : erealIntegral (κ ∘ₘ P) U ≤ maxRandEVarUtility P S U :=
  le_iSup₂ (f := fun κ (_ : IsRandEVar κ S) ↦ erealIntegral (κ ∘ₘ P) U) κ hκ

/-- An upper bound for the maximal expected utility for randomized e-variables is an upper bound for
the expected utilities of all randomized e-variables. -/
theorem maxRandEVarUtility_le_iff {P : Measure 𝓧} :
    maxRandEVarUtility P S U ≤ c ↔ ∀ κ, IsRandEVar κ S → erealIntegral (κ ∘ₘ P) U ≤ c :=
  iSup₂_le_iff

/-! ### Randomization -/

/-- **Randomization does not increase the maximal expected utility.** -/
@[simp]
theorem maxRandEVarUtility_eq_maxEVarUtility (P : Measure 𝓧) (S : Set (Measure 𝓧))
    (U : EVarUtility) : maxRandEVarUtility P S U = maxEVarUtility P S U := by
  have h (κ : Kernel 𝓧 ℝ≥0∞) : IsRandEVar κ S ↔
      IsMarkovKernel κ ∧ (fun ω ↦ ∫⁻ x, x ∂κ ω) ∈ {X | IsEVar X S} :=
    ⟨fun hκ ↦ ⟨hκ.markov, hκ.isEVar⟩, fun hκ ↦ have := hκ.1; isRandEVar_iff_isEVar.2 hκ.2⟩
  simp only [maxRandEVarUtility_def, h, iSup_and]
  exact U.concaveOn_real.iSup_erealIntegral_kernel_eq (map_continuous U).lowerSemicontinuous
    (map_continuous U).continuousAt (fun _ ↦ U.apply_ofReal) P fun _ hX ↦ hX.measurable

/-- The expected utility of a randomized e-variable is at most the maximal expected utility over
the e-variables which are not randomized. -/
theorem _root_.TauCeti.IsRandEVar.erealIntegral_le_maxEVarUtility (hκ : IsRandEVar κ S)
    (P : Measure 𝓧) (U : EVarUtility) : erealIntegral (κ ∘ₘ P) U ≤ maxEVarUtility P S U :=
  (hκ.erealIntegral_le_maxRandEVarUtility P U).trans_eq
    (maxRandEVarUtility_eq_maxEVarUtility P S U)

/-! ### Order properties -/

/-- The maximal expected utility is antitone in the null: a larger null has fewer e-variables. -/
@[gcongr]
theorem maxEVarUtility_anti (P : Measure 𝓧) (U : EVarUtility) (hST : S ⊆ T) :
    maxEVarUtility P T U ≤ maxEVarUtility P S U :=
  maxEVarUtility_le_iff.2 fun _ hX ↦ (hX.anti hST).erealIntegral_le_maxEVarUtility P U

/-- For the empty null, the constant `∞` is an e-variable, and the maximal expected utility is the
mass of the alternative times `U ∞`. -/
@[simp]
theorem maxEVarUtility_empty (P : Measure 𝓧) (U : EVarUtility) :
    maxEVarUtility P ∅ U = (P univ : EReal) * U ∞ := by
  rw [← erealIntegral_const_eq_measure_univ_mul]
  exact le_antisymm (maxEVarUtility_le_iff.2 fun X _ ↦
      erealIntegral_mono fun ω ↦ OrderHomClass.mono U le_top)
    ((isEVar_empty_iff.2 (measurable_const (a := (∞ : ℝ≥0∞)))).erealIntegral_le_maxEVarUtility P U)

/-- For the zero alternative, the maximal expected utility is `0`. -/
@[simp]
theorem maxEVarUtility_zero_left (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxEVarUtility 0 S U = 0 :=
  le_antisymm (maxEVarUtility_le_iff.2 fun _ _ ↦ (erealIntegral_zero_measure _).le)
    ((erealIntegral_zero_measure _).ge.trans (isEVar_zero.erealIntegral_le_maxEVarUtility 0 U))

/-- If the measures of the null have mass at most `1`, the constant `1` is an e-variable, and the
maximal expected utility is at least the mass of the alternative times `U 1`. -/
theorem measure_univ_mul_le_maxEVarUtility (P : Measure 𝓧) (U : EVarUtility)
    (hS : ∀ μ ∈ S, μ univ ≤ 1) : (P univ : EReal) * U 1 ≤ maxEVarUtility P S U :=
  (erealIntegral_const_eq_measure_univ_mul P (U 1)).ge.trans
    ((isEVar_one_iff.2 hS).erealIntegral_le_maxEVarUtility P U)

/-- The maximal expected logarithm is nonnegative if the measures of the null have mass at most
`1`. -/
theorem maxEVarUtility_log_nonneg (P : Measure 𝓧) (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    0 ≤ maxEVarUtility P S .log := by
  simpa using measure_univ_mul_le_maxEVarUtility P .log hS

/-- If a probability measure `P` is in the effective null of `S`, and the measures of `S` have mass
at most `1`, then the greatest expected utility under `P` of an e-variable for `S` is `U 1`. It is
attained by the constant `1`. -/
theorem _root_.TauCeti.isGreatest_erealIntegral_of_mem_effectiveSet {P : Measure 𝓧}
    [IsProbabilityMeasure P] (U : EVarUtility) (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hP : P ∈ effectiveSet S) :
    IsGreatest ((fun X ↦ erealIntegral P fun ω ↦ U (X ω)) '' {X | IsEVar X S}) (U 1) := by
  refine ⟨⟨1, isEVar_one_iff.2 hS, by simp⟩, forall_mem_image.2 fun X hX ↦ ?_⟩
  exact (U.concaveOn_real.erealIntegral_le_map_lintegral (map_continuous U).lowerSemicontinuous
    (map_continuous U).continuousAt (fun _ ↦ U.apply_ofReal) hX.measurable.aemeasurable).trans
      (OrderHomClass.mono U (mem_effectiveSet_iff.1 hP X hX))

/-- If a probability measure `P` is in the effective null of `S`, and the measures of `S` have mass
at most `1`, then the maximal expected utility under `P` is `U 1`. -/
theorem maxEVarUtility_eq_of_mem_effectiveSet {P : Measure 𝓧} [IsProbabilityMeasure P]
    (U : EVarUtility) (hS : ∀ μ ∈ S, μ univ ≤ 1) (hP : P ∈ effectiveSet S) :
    maxEVarUtility P S U = U 1 :=
  (isLUB_maxEVarUtility P S U).unique (isGreatest_erealIntegral_of_mem_effectiveSet U hS hP).isLUB

/-- If a probability measure `P` is in the null `S`, and the measures of `S` have mass at most `1`,
then the greatest expected logarithm under `P` of an e-variable for `S` is `0`. It is attained by
the constant `1`. -/
theorem _root_.TauCeti.isGreatest_erealIntegral_log_of_mem {P : Measure 𝓧} [IsProbabilityMeasure P]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hP : P ∈ S) :
    IsGreatest ((fun X ↦ erealIntegral P fun ω ↦ ENNReal.log (X ω)) '' {X | IsEVar X S}) 0 := by
  simpa using isGreatest_erealIntegral_of_mem_effectiveSet .log hS (subset_effectiveSet hP)

/-- For a null of measures of mass at most `1` which contains the Dirac masses, no e-variable does
better than the constant `1`. -/
theorem maxEVarUtility_eq_of_dirac_mem (P : Measure 𝓧) (U : EVarUtility)
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hS_dirac : ∀ ω, Measure.dirac ω ∈ S) :
    maxEVarUtility P S U = (P univ : EReal) * U 1 := by
  refine le_antisymm (maxEVarUtility_le_iff.2 fun X hX ↦ ?_)
    (measure_univ_mul_le_maxEVarUtility P U hS)
  rw [← erealIntegral_const_eq_measure_univ_mul]
  exact erealIntegral_mono fun ω ↦
    OrderHomClass.mono U (((isEVar_iff_le_one_of_dirac_mem hS hS_dirac).1 hX).2 ω)

/-! ### Data processing -/

/-- **Data processing for the maximal expected utility.** A Markov kernel, applied to the
alternative and to the measures of the null, does not increase the maximal expected utility. -/
theorem maxEVarUtility_comp_le (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility)
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    maxEVarUtility (κ ∘ₘ P) ((fun μ ↦ κ ∘ₘ μ) '' S) U ≤ maxEVarUtility P S U :=
  U.concaveOn_real.iSup_erealIntegral_comp_le (map_continuous U).lowerSemicontinuous
    (map_continuous U).continuousAt (fun _ ↦ U.apply_ofReal)
    (𝓔 := {X | IsEVar X S}) (𝓕 := {Y | IsEVar Y ((fun μ ↦ κ ∘ₘ μ) '' S)})
    (fun _ hY ↦ hY.measurable.aemeasurable) fun _ hY ↦ (isEVar_image_comp_iff hY.measurable).1 hY

/-- **Data processing for the maximal expected utility**, for a measurable map. -/
theorem maxEVarUtility_map_le (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility)
    {φ : 𝓧 → 𝓨} (hφ : Measurable φ) :
    maxEVarUtility (P.map φ) (Measure.map φ '' S) U ≤ maxEVarUtility P S U := by
  simpa only [Measure.deterministic_comp_eq_map] using
    maxEVarUtility_comp_le P S U (Kernel.deterministic φ hφ)

/-- A measurable embedding, applied to the alternative and to the measures of the null, does not
change the maximal expected utility. -/
theorem _root_.MeasurableEmbedding.maxEVarUtility_map {φ : 𝓧 → 𝓨} (hφ : MeasurableEmbedding φ)
    (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxEVarUtility (P.map φ) (Measure.map φ '' S) U = maxEVarUtility P S U := by
  refine (maxEVarUtility_map_le P S U hφ.measurable).antisymm
    (maxEVarUtility_le_iff.2 fun X hX ↦ ?_)
  -- Extend the e-variable by `0` outside the range of the embedding.
  have hY : IsEVar (Function.extend φ X 0) (Measure.map φ '' S) := by
    rwa [isEVar_image_map_iff (hφ.measurable_extend hX.measurable measurable_zero) hφ.measurable,
      Function.extend_comp hφ.injective]
  simpa [hφ.erealIntegral_map, hφ.injective.extend_apply] using
    hY.erealIntegral_le_maxEVarUtility (P.map φ) U

/-- The maximal expected utility for the image of the alternative by a measurable equivalence is
the one for the image of the null by its inverse. -/
theorem _root_.MeasurableEquiv.maxEVarUtility_map (e : 𝓧 ≃ᵐ 𝓨) (P : Measure 𝓧)
    (S : Set (Measure 𝓨)) (U : EVarUtility) :
    maxEVarUtility (P.map e) S U = maxEVarUtility P (Measure.map e.symm '' S) U := by
  rw [← e.symm.measurableEmbedding.maxEVarUtility_map (P.map e) S U, e.map_symm_map]

/-- The maximal expected utility for the image of the alternative by a measurable involution is the
one for the image of the null. -/
theorem _root_.Function.Involutive.maxEVarUtility_map {φ : 𝓧 → 𝓧} (hφ : φ.Involutive)
    (hφ_meas : Measurable φ) (P : Measure 𝓧) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxEVarUtility (P.map φ) S U = maxEVarUtility P (Measure.map φ '' S) U :=
  (MeasurableEquiv.ofInvolutive φ hφ hφ_meas).maxEVarUtility_map P S U

/-! ### Dependence on the alternative -/

/-- The maximal expected utility for the zero measure as alternative is `0`. -/
@[simp]
theorem maxEVarUtility_zero_measure (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxEVarUtility (0 : Measure 𝓧) S U = 0 := by
  simpa [maxEVarUtility_def] using
    biSup_const (α := EReal) (a := 0) (s := {X | IsEVar X S}) ⟨0, isEVar_zero⟩

/-- The maximal expected utility for a finite multiple `c • P` of the alternative is `c` times the
one for `P`. -/
@[simp]
theorem maxEVarUtility_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (P : Measure 𝓧) (S : Set (Measure 𝓧))
    (U : EVarUtility) : maxEVarUtility (c • P) S U = c * maxEVarUtility P S U := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hc0' : (0 : EReal) < c := by exact_mod_cast pos_iff_ne_zero.2 hc0
  simp_rw [maxEVarUtility_def, erealIntegral_smul_measure hc,
    EReal.mul_iSup hc0' (EReal.coe_ennreal_eq_top_iff.not.2 hc)]

/-- The maximal expected utility for a mixture of alternatives is at most the mean of the maximal
expected utilities: an e-variable for the mixture cannot be adapted to the component. The integral
on the right side is of a function which is not assumed to be measurable. -/
theorem maxEVarUtility_bind_le {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} {P : Θ → Measure 𝓧}
    (hP : AEMeasurable P ρ) (S : Set (Measure 𝓧)) (U : EVarUtility) :
    maxEVarUtility (ρ.bind P) S U ≤ erealIntegral ρ fun θ ↦ maxEVarUtility (P θ) S U :=
  maxEVarUtility_le_iff.2 fun _ hX ↦ erealIntegral_bind_le_of_ae_le hP
    ((map_continuous U).measurable.comp hX.measurable).aemeasurable <|
    ae_of_all _ fun θ ↦ hX.erealIntegral_le_maxEVarUtility (P θ) U

/-- The maximal expected utility is a convex function of the alternative. -/
theorem convexOn_maxEVarUtility (S : Set (Measure 𝓧)) (U : EVarUtility) :
    ConvexOn ℝ≥0 univ fun P ↦ maxEVarUtility P S U := by
  refine ⟨convex_univ, fun P _ Q _ a b _ _ hab ↦ ?_⟩
  -- The convex combination is the mixture of `P` and `Q` by a Bernoulli law with parameter `a`.
  have hab' : (a : ℝ) + b = 1 := mod_cast hab
  let p : I := ⟨a, a.coe_nonneg, by linarith [b.coe_nonneg]⟩
  have hp : toNNReal p = a := by ext; simp [p]
  have hp' : toNNReal (σ p) = b := by ext; simp [p, ← hab']
  have hbind : Kernel.boolKernel Q P ∘ₘ Ber(true, false, p) = a • P + b • Q := by
    simp [boolKernel_comp_measure, bernoulliMeasure_def, hp, hp']
  refine (hbind ▸ maxEVarUtility_bind_le (Kernel.boolKernel Q P).aemeasurable S U).trans_eq ?_
  simp [Probability.erealIntegral_bernoulliMeasure, EReal.nnreal_smul_def, p, ← hab']

end MeasureTheory.Measure
