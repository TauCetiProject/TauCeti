/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.MeasureTheory.Integral.EReal.Jensen

/-!
# E-variables

An *e-variable* for a set `S` of measures, the null hypothesis, is a measurable function `X` with
values in `[0, ∞]` and with integral at most `1` for every measure of `S`. Its value on the observed
data, the *e-value*, measures evidence against `S`. In a *randomized* e-variable, the e-value is
drawn from a law that depends on the data.

The measures of `S` are arbitrary, and the bound is `1` whatever their mass: the constant `1` is an
e-variable exactly when the measures of `S` have mass at most `1`. The value `∞` is allowed; it is
the evidence given by an observation that is impossible under the null. E-variables are measurable,
and not only almost everywhere measurable, since there is no reference measure.

The e-variables for `S` form a convex set which is closed under the lower limit of sequences, and
they can be pulled back along measurable maps and, for the randomized ones, along Markov kernels.

## Main definitions

* `TauCeti.IsEVar X S`: `X` is an e-variable for the set `S` of measures.
* `TauCeti.IsRandEVar κ S`: the Markov kernel `κ` is a randomized e-variable for `S`.

## Main results

* `TauCeti.isRandEVar_iff_isEVar`: a Markov kernel is a randomized e-variable if and only if its
  mean is an e-variable.
* `TauCeti.isEVar_one_iff`: `1` is an e-variable for `S` if and only if the measures of `S` have
  mass at most `1`.
* `TauCeti.isEVar_iff_le_one_of_dirac_mem`: if these measures include the Dirac masses, the
  e-variables are the measurable functions `X ≤ 1`.
* `TauCeti.isEVar_div_const_iff`: `φ / α` is an e-variable if and only if `φ` has integral at most
  `α` under the null. So randomized tests of level `α` are e-variables, up to the factor `α`.
* `TauCeti.IsEVar.measure_inv_le_le`: Markov's inequality, `μ {α⁻¹ ≤ X} ≤ α` for an e-variable `X`
  and a measure `μ` of the null.
* `TauCeti.convex_isEVar`, `TauCeti.isEVar_liminf`: convexity and closure under lower limits.
* `TauCeti.isEVar_image_comp_iff`, `TauCeti.isEVar_image_map_iff`,
  `TauCeti.isRandEVar_image_comp_iff`: e-variables for the images of the null by a kernel, or by a
  measurable map, in terms of e-variables for the null.
* `TauCeti.isGreatest_erealIntegral_log_of_mem`: if the alternative is in the null, the greatest
  expected logarithm of an e-variable is `0`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
* A. Ramdas, R. Wang, *Hypothesis testing with e-values*, Foundations and Trends in Statistics
  (2025).

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/EVariable.lean` by Rémy Degenne and Gaëtan Serré, declarations `IsEVar`,
`IsRandEVar`, `isRandEVar_iff_isEVar`, `IsEVar.isRandEVar_deterministic`, `isEVar_empty`,
`isEVar_zero`, `isEVar_one_iff`, `IsEVar.congr`, `IsEVar.ae_lt_top`, `IsEVar.mono`,
`IsEVar.anti_set`, `IsRandEVar.anti_set`, `isEVar_union_iff`, `convex_isEVar`, `isEVar_liminf`,
`IsEVar.comp` and `IsRandEVar.comp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {X Y : 𝓧 → ℝ≥0∞} {κ : Kernel 𝓧 ℝ≥0∞} {μ : Measure 𝓧} {S T : Set (Measure 𝓧)}

/-- An *e-variable* for a set `S` of measures: a measurable function with values in `[0, ∞]`, of
integral at most `1` for every measure of `S`. The measures of `S` are arbitrary, and the bound is
`1` whatever their mass. -/
structure IsEVar (X : 𝓧 → ℝ≥0∞) (S : Set (Measure 𝓧)) : Prop where
  /-- An e-variable is measurable. -/
  measurable : Measurable X
  /-- The integral of an e-variable for a measure of the null is at most `1`. -/
  lintegral_le_one ⦃μ : Measure 𝓧⦄ (hμ : μ ∈ S) : ∫⁻ ω, X ω ∂μ ≤ 1

/-- A *randomized e-variable* for a set `S` of measures: a Markov kernel `κ` with values in
`[0, ∞]`, whose mean has integral at most `1` for every measure of `S`. The e-value is drawn from
`κ ω` after seeing the observation `ω`. -/
structure IsRandEVar (κ : Kernel 𝓧 ℝ≥0∞) (S : Set (Measure 𝓧)) : Prop where
  /-- A randomized e-variable is a Markov kernel. -/
  markov : IsMarkovKernel κ
  /-- The integral of the mean of a randomized e-variable, for a measure of the null, is at most
  `1`. -/
  lintegral_le_one ⦃μ : Measure 𝓧⦄ (hμ : μ ∈ S) : ∫⁻ ω, ∫⁻ x, x ∂κ ω ∂μ ≤ 1

/-! ### Randomization -/

/-- The mean of a randomized e-variable is an e-variable. -/
theorem IsRandEVar.isEVar (hκ : IsRandEVar κ S) : IsEVar (fun ω ↦ ∫⁻ x, x ∂κ ω) S :=
  have := hκ.markov
  ⟨by fun_prop, hκ.lintegral_le_one⟩

/-- A Markov kernel is a randomized e-variable if and only if its mean is an e-variable. -/
theorem isRandEVar_iff_isEVar [IsMarkovKernel κ] :
    IsRandEVar κ S ↔ IsEVar (fun ω ↦ ∫⁻ x, x ∂κ ω) S :=
  ⟨IsRandEVar.isEVar, fun h ↦ ⟨inferInstance, h.lintegral_le_one⟩⟩

/-- The deterministic kernel of a measurable function is a randomized e-variable if and only if the
function is an e-variable. -/
@[simp]
theorem isRandEVar_deterministic_iff (hX : Measurable X) :
    IsRandEVar (Kernel.deterministic X hX) S ↔ IsEVar X S := by
  simp [isRandEVar_iff_isEVar, Kernel.lintegral_deterministic]

/-! ### First properties -/

/-- For the empty null, the e-variables are the measurable functions. -/
@[simp]
theorem isEVar_empty_iff : IsEVar X (∅ : Set (Measure 𝓧)) ↔ Measurable X :=
  ⟨fun h ↦ h.measurable, fun h ↦ ⟨h, by simp⟩⟩

/-- For the null with one measure `μ`, the e-variables are the measurable functions of integral at
most `1` for `μ`. -/
@[simp]
theorem isEVar_singleton_iff : IsEVar X {μ} ↔ Measurable X ∧ ∫⁻ ω, X ω ∂μ ≤ 1 :=
  ⟨fun h ↦ ⟨h.measurable, h.lintegral_le_one rfl⟩, fun h ↦ ⟨h.1, by simpa using h.2⟩⟩

/-- The constant `0` is an e-variable for every null. -/
@[simp]
theorem isEVar_zero : IsEVar (0 : 𝓧 → ℝ≥0∞) S :=
  ⟨measurable_zero, by simp⟩

/-- The constant `1` is an e-variable for `S` if and only if the measures of `S` have mass at most
`1`. -/
@[simp]
theorem isEVar_one_iff : IsEVar (1 : 𝓧 → ℝ≥0∞) S ↔ ∀ μ ∈ S, μ univ ≤ 1 :=
  ⟨fun h μ hμ ↦ by simpa using h.lintegral_le_one hμ,
    fun h ↦ ⟨measurable_one, fun μ hμ ↦ by simpa using h μ hμ⟩⟩

/-- A measurable function which is dominated by an e-variable, up to a null set for each measure of
the null, is an e-variable. -/
theorem IsEVar.mono_ae (hX : IsEVar X S) (hY : Measurable Y) (hYX : ∀ μ ∈ S, Y ≤ᵐ[μ] X) :
    IsEVar Y S :=
  ⟨hY, fun _ hμ ↦ (lintegral_mono_ae (hYX _ hμ)).trans (hX.lintegral_le_one hμ)⟩

/-- A measurable function which is dominated by an e-variable is an e-variable. -/
theorem IsEVar.mono (hX : IsEVar X S) (hY : Measurable Y) (hYX : Y ≤ X) : IsEVar Y S :=
  hX.mono_ae hY fun _ _ ↦ ae_of_all _ hYX

/-- Whether a measurable function is an e-variable does not depend on its values on a set which is
null for every measure of the null. -/
theorem isEVar_congr_ae (hX : Measurable X) (hY : Measurable Y) (hXY : ∀ μ ∈ S, X =ᵐ[μ] Y) :
    IsEVar X S ↔ IsEVar Y S :=
  ⟨fun h ↦ h.mono_ae hY fun μ hμ ↦ (hXY μ hμ).symm.le,
    fun h ↦ h.mono_ae hX fun μ hμ ↦ (hXY μ hμ).le⟩

/-- An e-variable is almost everywhere finite for every measure of the null. -/
theorem IsEVar.ae_lt_top (hX : IsEVar X S) (hμ : μ ∈ S) : ∀ᵐ ω ∂μ, X ω < ∞ :=
  MeasureTheory.ae_lt_top hX.measurable
    ((hX.lintegral_le_one hμ).trans_lt ENNReal.one_lt_top).ne

/-- **Markov's inequality** for an e-variable `X`: for a measure of the null, the event that `X` is
at least `α⁻¹` has mass at most `α`. So rejecting the null on this event is a test of level `α`. -/
theorem IsEVar.measure_inv_le_le (hX : IsEVar X S) (hμ : μ ∈ S) (α : ℝ≥0∞) :
    μ {ω | α⁻¹ ≤ X ω} ≤ α := by
  rw [← inv_inv α, ENNReal.le_inv_iff_mul_le, inv_inv, mul_comm]
  exact (mul_meas_ge_le_lintegral hX.measurable α⁻¹).trans (hX.lintegral_le_one hμ)

/-- An e-variable for a null is an e-variable for every smaller null. -/
theorem IsEVar.anti (hX : IsEVar X T) (hST : S ⊆ T) : IsEVar X S :=
  ⟨hX.measurable, fun _ hμ ↦ hX.lintegral_le_one (hST hμ)⟩

/-- A randomized e-variable for a null is a randomized e-variable for every smaller null. -/
theorem IsRandEVar.anti (hκ : IsRandEVar κ T) (hST : S ⊆ T) : IsRandEVar κ S :=
  ⟨hκ.markov, fun _ hμ ↦ hκ.lintegral_le_one (hST hμ)⟩

/-- The e-variables for a union are the e-variables for both sets. -/
@[simp]
theorem isEVar_union_iff : IsEVar X (S ∪ T) ↔ IsEVar X S ∧ IsEVar X T :=
  ⟨fun h ↦ ⟨h.anti subset_union_left, h.anti subset_union_right⟩, fun h ↦
    ⟨h.1.measurable, fun _ hμ ↦ hμ.elim (h.1.lintegral_le_one ·) (h.2.lintegral_le_one ·)⟩⟩

/-- A measurable function divided by a constant `α` is an e-variable if and only if its integral is
at most `α` for every measure of the null. For a function with values in `[0, 1]`, this says that a
randomized test `φ` has level `α` if and only if `φ / α` is an e-variable. The equivalence holds for
`α = 0` and for `α = ∞`. -/
theorem isEVar_div_const_iff (hX : Measurable X) (α : ℝ≥0∞) :
    IsEVar (fun ω ↦ X ω / α) S ↔ ∀ μ ∈ S, ∫⁻ ω, X ω ∂μ ≤ α := by
  have h (μ : Measure 𝓧) : ∫⁻ ω, X ω / α ∂μ ≤ 1 ↔ ∫⁻ ω, X ω ∂μ ≤ α := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hX, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (by simp) (by simp),
      one_mul]
  exact ⟨fun hφ μ hμ ↦ (h μ).1 (hφ.lintegral_le_one hμ),
    fun hφ ↦ ⟨hX.div_const α, fun μ hμ ↦ (h μ).2 (hφ μ hμ)⟩⟩

/-- For a set of measures of mass at most `1` which contains the Dirac masses, the e-variables are
the measurable functions with values at most `1`. -/
theorem isEVar_iff_le_one_of_dirac_mem (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hS_dirac : ∀ ω, Measure.dirac ω ∈ S) : IsEVar X S ↔ Measurable X ∧ X ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.measurable, fun ω ↦ ?_⟩, fun h ↦ (isEVar_one_iff.2 hS).mono h.1 h.2⟩
  simpa [lintegral_dirac' ω h.measurable] using h.lintegral_le_one (hS_dirac ω)

/-! ### Convexity and lower limits -/

/-- The set of e-variables is convex. -/
theorem convex_isEVar (S : Set (Measure 𝓧)) : Convex ℝ≥0∞ {X | IsEVar X S} := by
  intro X hX Y hY a b _ _ hab
  have hXm := hX.measurable
  have hYm := hY.measurable
  refine ⟨by fun_prop, fun μ hμ ↦ ?_⟩
  calc ∫⁻ ω, (a • X + b • Y) ω ∂μ
    _ = a * ∫⁻ ω, X ω ∂μ + b * ∫⁻ ω, Y ω ∂μ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hXm, lintegral_const_mul _ hYm]
    _ ≤ a * 1 + b * 1 := by
      gcongr
      exacts [hX.lintegral_le_one hμ, hY.lintegral_le_one hμ]
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- The lower limit of a sequence of e-variables is an e-variable. -/
theorem isEVar_liminf {X : ℕ → 𝓧 → ℝ≥0∞} (hX : ∀ n, IsEVar (X n) S) :
    IsEVar (fun ω ↦ liminf (X · ω) atTop) S :=
  ⟨.liminf fun n ↦ (hX n).measurable, fun _ hμ ↦
    (lintegral_liminf_le fun n ↦ (hX n).measurable).trans <|
      liminf_le_of_frequently_le' <| .of_forall fun n ↦ (hX n).lintegral_le_one hμ⟩

/-! ### Pullback -/

/-- A measurable function `Y` is an e-variable for the images of the null by a kernel `κ` if and
only if its integral `ω ↦ ∫⁻ y, Y y ∂κ ω` against the kernel is an e-variable for the null. If `κ`
is a Markov kernel, this integral is the conditional mean of `Y`. -/
theorem isEVar_image_comp_iff {Y : 𝓨 → ℝ≥0∞} {κ : Kernel 𝓧 𝓨} (hY : Measurable Y) :
    IsEVar Y ((fun μ ↦ κ ∘ₘ μ) '' S) ↔ IsEVar (fun ω ↦ ∫⁻ y, Y y ∂κ ω) S := by
  have h (μ : Measure 𝓧) : ∫⁻ y, Y y ∂(κ ∘ₘ μ) = ∫⁻ ω, ∫⁻ y, Y y ∂κ ω ∂μ :=
    Measure.lintegral_bind (by fun_prop) (by fun_prop)
  refine ⟨fun hYS ↦ ⟨hY.lintegral_kernel, fun μ hμ ↦ ?_⟩, fun hYS ↦ ⟨hY, ?_⟩⟩
  · exact h μ ▸ hYS.lintegral_le_one (mem_image_of_mem _ hμ)
  · rintro _ ⟨μ, hμ, rfl⟩
    exact (h μ).trans_le (hYS.lintegral_le_one hμ)

/-- A measurable function `Y` is an e-variable for the images of the null by a measurable map `φ`
if and only if `Y ∘ φ` is an e-variable for the null. -/
theorem isEVar_image_map_iff {Y : 𝓨 → ℝ≥0∞} {φ : 𝓧 → 𝓨} (hY : Measurable Y) (hφ : Measurable φ) :
    IsEVar Y (Measure.map φ '' S) ↔ IsEVar (Y ∘ φ) S := by
  simpa only [Measure.deterministic_comp_eq_map, Kernel.lintegral_deterministic' hφ hY] using!
    isEVar_image_comp_iff (S := S) (κ := Kernel.deterministic φ hφ) hY

/-- The pullback along a measurable map `φ` of an e-variable for the images of the null by `φ` is an
e-variable for the null. -/
theorem IsEVar.comp {Y : 𝓨 → ℝ≥0∞} {φ : 𝓧 → 𝓨} (hY : IsEVar Y (Measure.map φ '' S))
    (hφ : Measurable φ) : IsEVar (Y ∘ φ) S :=
  (isEVar_image_map_iff hY.measurable hφ).1 hY

/-- A Markov kernel `ξ` is a randomized e-variable for the images of the null by a Markov kernel `κ`
if and only if `ξ ∘ₖ κ` is a randomized e-variable for the null. -/
theorem isRandEVar_image_comp_iff {ξ : Kernel 𝓨 ℝ≥0∞} [IsMarkovKernel ξ] {κ : Kernel 𝓧 𝓨}
    [IsMarkovKernel κ] :
    IsRandEVar ξ ((fun μ ↦ κ ∘ₘ μ) '' S) ↔ IsRandEVar (ξ ∘ₖ κ) S := by
  rw [isRandEVar_iff_isEVar, isRandEVar_iff_isEVar, isEVar_image_comp_iff (by fun_prop)]
  simp_rw [Kernel.lintegral_comp _ _ _ measurable_id']

/-- The composition with a Markov kernel `κ` of a randomized e-variable for the images of the null
by `κ` is a randomized e-variable for the null. -/
theorem IsRandEVar.comp {ξ : Kernel 𝓨 ℝ≥0∞} {κ : Kernel 𝓧 𝓨} [IsMarkovKernel κ]
    (hξ : IsRandEVar ξ ((fun μ ↦ κ ∘ₘ μ) '' S)) : IsRandEVar (ξ ∘ₖ κ) S :=
  have := hξ.markov
  isRandEVar_image_comp_iff.1 hξ

/-! ### Expected logarithm -/

/-- If a probability measure `μ` is in the null `S`, and the measures of `S` have mass at most `1`,
then the greatest expected logarithm under `μ` of an e-variable for `S` is `0`. It is attained by
the constant `1`. -/
theorem isGreatest_erealIntegral_log_of_mem [IsProbabilityMeasure μ] (hS : ∀ ν ∈ S, ν univ ≤ 1)
    (hμ : μ ∈ S) :
    IsGreatest ((fun X ↦ erealIntegral μ fun ω ↦ ENNReal.log (X ω)) '' {X | IsEVar X S}) 0 := by
  refine ⟨⟨1, isEVar_one_iff.2 hS, by simp⟩, forall_mem_image.2 fun X hX ↦ ?_⟩
  refine (erealIntegral_log_le_log_lintegral hX.measurable.aemeasurable).trans ?_
  simpa using hX.lintegral_le_one hμ

end TauCeti
