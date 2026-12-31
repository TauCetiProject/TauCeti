/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.EValue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation

/-!
# The effective null of a set of measures

Let `S` be a set of measures, the null hypothesis. Its *effective null* is the set of the measures
`μ` such that every e-variable for `S` has integral at most `1` for `μ`. It is the largest set of
measures with the same e-variables as `S`: evidence measured by e-variables cannot distinguish `S`
from its effective null. The reverse information projection of an alternative on `S` is an element
of the effective null, and in general not of `S`.

A measure is in the effective null of `S` exactly when it satisfies all the bounds on integrals of
nonnegative functions that hold for the measures of `S`. So the effective null of `S` is a convex
set, which contains the measures dominated by one of its elements and the mixtures of its elements.
For one measure `Q`, it is the set of the measures `μ ≤ Q`.

## Main definitions

* `TauCeti.effectiveSet S`: the effective null of `S`.

## Main results

* `TauCeti.subset_effectiveSet`, `TauCeti.isEVar_effectiveSet_iff`,
  `TauCeti.effectiveSet_effectiveSet`: the effective null of `S` contains `S`, has the same
  e-variables, and is its own effective null.
* `TauCeti.effectiveSet_eq_effectiveSet_iff`: two sets of measures have the same effective null if
  and only if they have the same e-variables.
* `TauCeti.mem_effectiveSet_iff_forall_lintegral_le_iSup`: `μ` is in the effective null of `S` if
  and only if `∫⁻ f dμ ≤ ⨆ ν ∈ S, ∫⁻ f dν` for every measurable `f` with values in `[0, ∞]`.
* `TauCeti.mem_effectiveSet_iff_forall_test`: `μ` is in the effective null of `S` if and only if
  every randomized test of level `α` for `S` has level `α` for `μ`.
* `TauCeti.convex_effectiveSet`, `TauCeti.isLowerSet_effectiveSet`,
  `TauCeti.bind_mem_effectiveSet`, `TauCeti.comp_mem_effectiveSet`: closure under convex
  combinations, dominated measures and mixtures, and images by a kernel.
* `TauCeti.effectiveSet_singleton`: the effective null of `{Q}` is the set of the measures `μ ≤ Q`.
* `MeasureTheory.Measure.restrict_mem_effectiveSet`: the restriction of `Q` to a set is in the
  effective null of `{Q}`.
* `TauCeti.withDensity_inv_mem_effectiveSet_iff`: the measure with density `X⁻¹` with respect to `P`
  is in the effective null if and only if `∫⁻ Y / X dP ≤ 1` for every e-variable `Y`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations `effectiveSet`,
`mem_effectiveSet_iff`, `subset_effectiveSet`, `isEVar_effectiveSet_iff`,
`effectiveSet_effectiveSet`, `measure_univ_le_one_of_mem_effectiveSet` and `ripr_mem_effectiveSet`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {X f : 𝓧 → ℝ≥0∞} {μ ν : Measure 𝓧} {S T : Set (Measure 𝓧)}

/-- The *effective null* of a set `S` of measures: the measures for which every e-variable for `S`
has integral at most `1`. It is the largest set of measures with the same e-variables as `S`
(`TauCeti.isEVar_effectiveSet_iff`, `TauCeti.subset_effectiveSet_iff`). -/
def effectiveSet (S : Set (Measure 𝓧)) : Set (Measure 𝓧) :=
  {μ | ∀ X, IsEVar X S → ∫⁻ ω, X ω ∂μ ≤ 1}

/-- A measure is in the effective null of `S` if and only if every e-variable for `S` has integral
at most `1` for it. -/
theorem mem_effectiveSet_iff : μ ∈ effectiveSet S ↔ ∀ X, IsEVar X S → ∫⁻ ω, X ω ∂μ ≤ 1 :=
  Iff.rfl

/-! ### The effective null and e-variables -/

/-- A set of measures is contained in its effective null. -/
theorem subset_effectiveSet : S ⊆ effectiveSet S :=
  fun _ hμ _ hX ↦ hX.lintegral_le_one hμ

/-- The e-variables for the effective null of `S` are the e-variables for `S`. -/
@[simp]
theorem isEVar_effectiveSet_iff : IsEVar X (effectiveSet S) ↔ IsEVar X S :=
  ⟨fun hX ↦ hX.anti subset_effectiveSet, fun hX ↦ ⟨hX.measurable, fun _ hμ ↦ hμ X hX⟩⟩

/-- The measures of `S` are in the effective null of `T` if and only if every e-variable for `T` is
an e-variable for `S`. -/
theorem subset_effectiveSet_iff : S ⊆ effectiveSet T ↔ ∀ X, IsEVar X T → IsEVar X S :=
  ⟨fun h _ hX ↦ (isEVar_effectiveSet_iff.2 hX).anti h,
    fun h _ hμ X hX ↦ (h X hX).lintegral_le_one hμ⟩

/-- The effective null of `S` is contained in the one of `T` if and only if `S` is. -/
@[simp]
theorem effectiveSet_subset_effectiveSet_iff :
    effectiveSet S ⊆ effectiveSet T ↔ S ⊆ effectiveSet T := by
  simp [subset_effectiveSet_iff]

/-- The effective null is monotone. -/
theorem effectiveSet_mono (h : S ⊆ T) : effectiveSet S ⊆ effectiveSet T :=
  effectiveSet_subset_effectiveSet_iff.2 (h.trans subset_effectiveSet)

/-- An effective null is its own effective null. -/
@[simp]
theorem effectiveSet_effectiveSet : effectiveSet (effectiveSet S) = effectiveSet S :=
  (effectiveSet_subset_effectiveSet_iff.2 subset_rfl).antisymm subset_effectiveSet

/-- Two sets of measures have the same effective null if and only if they have the same
e-variables. -/
theorem effectiveSet_eq_effectiveSet_iff :
    effectiveSet S = effectiveSet T ↔ ∀ X, IsEVar X S ↔ IsEVar X T := by
  rw [subset_antisymm_iff, effectiveSet_subset_effectiveSet_iff,
    effectiveSet_subset_effectiveSet_iff, subset_effectiveSet_iff, subset_effectiveSet_iff,
    ← forall_and]
  exact forall_congr' fun _ ↦ and_comm.trans iff_def.symm

/-! ### Bounds on integrals -/

/-- A bound on the integral of a function which holds for all the measures of `S` holds for the
measures of its effective null. The function need not be measurable. -/
theorem lintegral_le_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {c : ℝ≥0∞}
    (h : ∀ ν ∈ S, ∫⁻ ω, f ω ∂ν ≤ c) : ∫⁻ ω, f ω ∂μ ≤ c := by
  -- replace `f` by a measurable minorant with the same integral for `μ`
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
  rw [hfg]
  exact (isEVar_div_const_iff hg c).1 (isEVar_effectiveSet_iff.2
    ((isEVar_div_const_iff hg c).2 fun ν hν ↦ (lintegral_mono hgf).trans (h ν hν))) μ hμ

/-- A bound on the measure of a set which holds for all the measures of `S` holds for the measures
of its effective null for which the set is null-measurable. In particular a measurable set which is
null for all the measures of `S` is null for those of the effective null. -/
theorem measure_le_of_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {A : Set 𝓧}
    (hA : NullMeasurableSet A μ) {c : ℝ≥0∞} (h : ∀ ν ∈ S, ν A ≤ c) : μ A ≤ c := by
  rw [← lintegral_indicator_one₀ hA]
  exact lintegral_le_of_mem_effectiveSet hμ fun ν hν ↦
    (lintegral_indicator_one_le A).trans (h ν hν)

/-- If the measures of `S` have mass at most `1`, those of its effective null too. -/
theorem measure_univ_le_one_of_mem_effectiveSet (hS : ∀ ν ∈ S, ν univ ≤ 1)
    (hμ : μ ∈ effectiveSet S) : μ univ ≤ 1 :=
  measure_le_of_mem_effectiveSet hμ nullMeasurableSet_univ hS

/-- A measure `μ` is in the effective null of `S` if and only if the integral for `μ` of every
measurable function with values in `[0, ∞]` is at most the supremum of its integrals for the
measures of `S`. -/
theorem mem_effectiveSet_iff_forall_lintegral_le_iSup :
    μ ∈ effectiveSet S ↔
      ∀ f : 𝓧 → ℝ≥0∞, Measurable f → ∫⁻ ω, f ω ∂μ ≤ ⨆ ν ∈ S, ∫⁻ ω, f ω ∂ν :=
  ⟨fun hμ f _ ↦ lintegral_le_of_mem_effectiveSet hμ fun ν hν ↦
      le_iSup₂ (f := fun ν (_ : ν ∈ S) ↦ ∫⁻ ω, f ω ∂ν) ν hν,
    fun h X hX ↦ (h X hX.measurable).trans (iSup₂_le fun _ hν ↦ hX.lintegral_le_one hν)⟩

/-- A measure `μ` is in the effective null of `S` if and only if every randomized test, that is,
every measurable function with values in `[0, 1]`, which has level `α` for the null `S` has level
`α` for `μ`. -/
theorem mem_effectiveSet_iff_forall_test :
    μ ∈ effectiveSet S ↔ ∀ φ : 𝓧 → ℝ≥0∞, Measurable φ → φ ≤ 1 → ∀ α : ℝ≥0∞,
      (∀ ν ∈ S, ∫⁻ ω, φ ω ∂ν ≤ α) → ∫⁻ ω, φ ω ∂μ ≤ α := by
  refine ⟨fun hμ φ _ _ α h ↦ lintegral_le_of_mem_effectiveSet hμ h, fun h X hX ↦ ?_⟩
  -- `X` is the limit of the bounded e-variables `min X M`, which are multiples of tests
  have hXm := hX.measurable
  have hbound (M : ℝ≥0) : ∫⁻ ω, min (X ω) M ∂μ ≤ 1 := by
    have hdiv (ν : Measure 𝓧) :
        ∫⁻ ω, min (X ω) M / M ∂ν = (∫⁻ ω, min (X ω) M ∂ν) / M := by
      simp_rw [div_eq_mul_inv]
      exact lintegral_mul_const _ (by fun_prop)
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    have hM' : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hM
    have key := h (fun ω ↦ min (X ω) M / M) (by fun_prop)
      (fun ω ↦ ENNReal.div_le_of_le_mul (by simp)) (1 / M) fun ν hν ↦ by
        rw [hdiv]
        gcongr
        exact (lintegral_mono fun ω ↦ min_le_left _ _).trans (hX.lintegral_le_one hν)
    rwa [hdiv, ENNReal.div_le_iff hM' ENNReal.coe_ne_top,
      ENNReal.div_mul_cancel hM' ENNReal.coe_ne_top] at key
  exact le_of_tendsto' tendsto_lintegral_min_atTop hbound

/-! ### Closure properties -/

/-- A measure dominated by a measure of the effective null is in the effective null. -/
theorem isLowerSet_effectiveSet (S : Set (Measure 𝓧)) : IsLowerSet (effectiveSet S) :=
  fun _ _ hνμ hμ X hX ↦ (lintegral_mono' hνμ le_rfl).trans (hμ X hX)

/-- The zero measure is in every effective null. -/
@[simp]
theorem zero_mem_effectiveSet : (0 : Measure 𝓧) ∈ effectiveSet S :=
  fun X _ ↦ by simp

/-- The effective null is a convex set of measures. -/
theorem convex_effectiveSet (S : Set (Measure 𝓧)) : Convex ℝ≥0∞ (effectiveSet S) := by
  intro μ hμ ν hν a b _ _ hab X hX
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul]
  calc a * ∫⁻ ω, X ω ∂μ + b * ∫⁻ ω, X ω ∂ν
    _ ≤ a * 1 + b * 1 := by gcongr; exacts [hμ X hX, hν X hX]
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- A mixture of measures of the effective null, with a mixing measure of mass at most `1`, is in
the effective null. -/
theorem bind_mem_effectiveSet {π : Measure 𝓨} (hπ : π univ ≤ 1) {m : 𝓨 → Measure 𝓧}
    (hm_meas : AEMeasurable m π) (hm : ∀ᵐ y ∂π, m y ∈ effectiveSet S) :
    π.bind m ∈ effectiveSet S := by
  intro X hX
  calc ∫⁻ ω, X ω ∂π.bind m
    _ ≤ ∫⁻ y, ∫⁻ ω, X ω ∂m y ∂π := Measure.lintegral_bind_le X π hm_meas
    _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono_ae (hm.mono fun y hy ↦ hy X hX)
    _ ≤ 1 := by simpa using hπ

/-- The image by a kernel `κ` of a measure of the effective null of `S` is in the effective null of
the set of images by `κ` of the measures of `S`. -/
theorem comp_mem_effectiveSet (hμ : μ ∈ effectiveSet S) (κ : Kernel 𝓧 𝓨) :
    κ ∘ₘ μ ∈ effectiveSet ((fun ν ↦ κ ∘ₘ ν) '' S) := by
  intro Y hY
  have h (ν : Measure 𝓧) : ∫⁻ y, Y y ∂(κ ∘ₘ ν) = ∫⁻ ω, ∫⁻ y, Y y ∂κ ω ∂ν :=
    Measure.lintegral_bind (by fun_prop) hY.measurable.aemeasurable
  rw [h]
  refine lintegral_le_of_mem_effectiveSet hμ fun ν hν ↦ ?_
  exact h ν ▸ hY.lintegral_le_one (mem_image_of_mem _ hν)

/-- The image by a measurable map `φ` of a measure of the effective null of `S` is in the effective
null of the set of images by `φ` of the measures of `S`. -/
theorem map_mem_effectiveSet (hμ : μ ∈ effectiveSet S) {φ : 𝓧 → 𝓨} (hφ : Measurable φ) :
    μ.map φ ∈ effectiveSet (Measure.map φ '' S) := by
  simpa only [Measure.deterministic_comp_eq_map] using
    comp_mem_effectiveSet hμ (Kernel.deterministic φ hφ)

/-! ### Particular nulls -/

/-- The effective null of the null with one measure `ν` is the set of the measures dominated by
`ν`. -/
@[simp]
theorem effectiveSet_singleton (ν : Measure 𝓧) : effectiveSet {ν} = Iic ν := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ((isLowerSet_effectiveSet _).Iic_subset
    (subset_effectiveSet rfl))
  exact Measure.le_iff.2 fun A hA ↦ measure_le_of_mem_effectiveSet hμ hA.nullMeasurableSet
    (by simp)

/-- The restriction of a measure `Q` to a set is in the effective null of `{Q}`. So elements of the
effective null can have a smaller mass than those of the null. -/
theorem _root_.MeasureTheory.Measure.restrict_mem_effectiveSet (Q : Measure 𝓧) (A : Set 𝓧) :
    Q.restrict A ∈ effectiveSet {Q} := by
  simpa using Measure.restrict_le_self

/-- The effective null of the empty null contains only the zero measure. -/
@[simp]
theorem effectiveSet_empty : effectiveSet (∅ : Set (Measure 𝓧)) = {0} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (by simp)
  simpa using measure_le_of_mem_effectiveSet (c := 0) hμ nullMeasurableSet_univ (by simp)

/-- For a set of measures of mass at most `1` which contains the Dirac masses, the effective null is
the set of all measures of mass at most `1`. -/
theorem effectiveSet_eq_of_dirac_mem (hS : ∀ ν ∈ S, ν univ ≤ 1)
    (hS_dirac : ∀ ω, Measure.dirac ω ∈ S) : effectiveSet S = {μ | μ univ ≤ 1} := by
  refine Subset.antisymm (fun μ hμ ↦ measure_univ_le_one_of_mem_effectiveSet hS hμ)
    fun μ hμ X hX ↦ ?_
  calc ∫⁻ ω, X ω ∂μ
    _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono ((isEVar_iff_le_one_of_dirac_mem hS hS_dirac).1 hX).2
    _ ≤ 1 := by simpa using hμ

/-! ### Reciprocal densities -/

/-- The measure with density `X⁻¹` with respect to `P` is in the effective null of `S` if and only
if `∫⁻ Y / X dP ≤ 1` for every e-variable `Y` for `S`. For a probability measure `P`, a numeraire
`X` satisfies this condition, and the measure is then the reverse information projection of `P` on
`S`. -/
theorem withDensity_inv_mem_effectiveSet_iff {P : Measure 𝓧} (hX : AEMeasurable X P) :
    P.withDensity (fun ω ↦ (X ω)⁻¹) ∈ effectiveSet S ↔
      ∀ Y, IsEVar Y S → ∫⁻ ω, Y ω / X ω ∂P ≤ 1 := by
  refine forall₂_congr fun Y hY ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul₀ hX.fun_inv hY.measurable.aemeasurable]
  simp only [Pi.mul_apply, ENNReal.div_eq_inv_mul]

end TauCeti
