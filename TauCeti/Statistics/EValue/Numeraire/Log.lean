/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.Statistics.EValue.Class
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Convex.CountableDomination
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.ENNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Div
import TauCeti.Statistics.EValue.Numeraire.Bounded
import TauCeti.Statistics.EValue.Utility.Log

/-!
# Existence and uniqueness of numeraires for the logarithm

Let `P` be a finite measure and `𝓔` a set of `P`-almost everywhere measurable functions
`Ω → [0, ∞]`. A *numeraire* of `𝓔` for the logarithm is an element `X` of `𝓔` such that
`∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`,
where quotients are those of `ℝ≥0∞`, with `0 / 0 = ∞ / ∞ = 0`. The right-hand side is the integral
of `X / X`, so this is the first-order condition for `X` to maximize the expected logarithm
`∫ log X ∂P` in `𝓔`. The main example is the set of the e-variables of a set `S` of measures, the
null hypothesis: the measurable functions with integral at most `1` for every measure of `S`. The
numeraire is then the best e-variable against the alternative `P`.

This file proves that `𝓔` has a numeraire if it is convex, contains `1` and is closed under the
lower limit of sequences. There is no assumption on the greatest expected logarithm, which may be
infinite, and for a null hypothesis no dominating measure is assumed. Two numeraires of `𝓔` are
equal up to a `P`-null set, by `AEMeasurable.ae_eq_of_lintegral_div_le`, which is proved in
`TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Div` for any two functions.

## Main results

* `Convex.exists_forall_lintegral_div_le`: existence of a numeraire for the logarithm.
* `TauCeti.IsEVarClass.exists_forall_lintegral_div_le`: the case of a class in the sense of
  `TauCeti.IsEVarClass`.
* `TauCeti.exists_forall_lintegral_div_le_of_measure_univ_le_one`: the case of the e-variables of a
  set of measures of mass at most `1`.
* `Convex.exists_forall_lintegral_div_mul_one_add_le`: existence of a numeraire for the bounded
  utility `x ↦ log ((x⁻¹ + c)⁻¹)`.

## Implementation notes

The bounded utilities come first. Numeraires for them exist by
`TauCeti.EVarUtility.exists_isMaxOn_erealIntegral`, and the first-order condition for a maximizer,
written with ratios for `TauCeti.EVarUtility.boundedLog`, is the statement used here.

For the logarithm, let `X k` be a numeraire for `c = 4 ^ (-k)`. Up to null sets, all these functions
are infinite on the same set. On its complement `T` they are bounded by `2 ^ (k + 1) * W` for one
element `W` of the set of functions, so `4 ^ (-k) * X k` tends to `0`. The sum of the first-order
conditions of `X j` and `X k`, each one tested against the other function, bounds the integral over
`T` of a squared distance between them by a quantity which tends to `0`, since
`X j / X k + X k / X j ≥ 2` with equality only if they are equal. So the sequence is again Cauchy in
measure, and the first-order condition passes to the limit by Fatou's lemma. This replaces the
extraction of convergent convex combinations (Komlós' lemma) used in the literature.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*, Ann.
  Statist. 53 (2025), 1015–1043; arXiv:2402.18810. Theorem 2.6 is the existence for the e-variables
  of a null hypothesis, and the uniqueness is explained after Definition 2.1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓔 : Set (Ω → ℝ≥0∞)}

/-! ### Numeraires for the bounded logarithms -/

/-- **Existence of a numeraire for a bounded logarithm.** Let `P` be a finite measure and `𝓔` a
convex set of `P`-almost everywhere measurable functions with values in `[0, ∞]` which contains `1`
and is closed under the lower limit of sequences. For `0 < c < ∞` there is `X ∈ 𝓔` such that
`∫⁻ Y / (X * (1 + c * X)) ∂P ≤ ∫⁻ (1 + c * X)⁻¹ ∂P` for every `Y ∈ 𝓔`. This is the first-order
condition for `X` to maximize in `𝓔` the expectation of the utility `x ↦ log ((x⁻¹ + c)⁻¹)`, whose
derivative is `x ↦ 1 / (x * (1 + c * x))`. This utility is at most `log c⁻¹`, its
value at `∞`, and it increases to the logarithm as `c` decreases to `0`. -/
theorem _root_.Convex.exists_forall_lintegral_div_mul_one_add_le [IsFiniteMeasure P]
    (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) (h_one : 1 ∈ 𝓔) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔, ∫⁻ ω, Y ω / (X ω * (1 + c * X ω)) ∂P ≤ ∫⁻ ω, (1 + c * X ω)⁻¹ ∂P := by
  have hN : 0 < (c⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0)
  set U := EVarUtility.boundedLog _ hN with hU_def
  have hU : U ∞ ≠ ⊤ := by simp [hU_def]
  -- the derivative of the utility
  have hD (x : ℝ≥0∞) : (U.deriv x).toENNReal = (x * (1 + c * x))⁻¹ := by
    rw [hU_def, EVarUtility.deriv_boundedLog, EReal.toENNReal_coe,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hc0)]
    obtain rfl | hx0 := eq_or_ne x 0
    · simp [hc]
    obtain rfl | hx := eq_or_ne x ∞
    · simp [hc0]
    have h1 : 1 + c * x ≠ ∞ := by finiteness
    have h_add : (x + c⁻¹)⁻¹ = c * (1 + c * x)⁻¹ := by
      have : x + c⁻¹ = c⁻¹ * (1 + c * x) := by
        rw [mul_add, mul_one, ENNReal.inv_mul_cancel_left hc0 hc, add_comm]
      rw [this, ENNReal.mul_inv (.inr h1) (.inl (ENNReal.inv_ne_top.2 hc0)), inv_inv]
    refine ENNReal.sub_eq_of_eq_add (by simp [hx0]) ?_
    rw [h_add, ENNReal.mul_inv (.inl hx0) (.inl hx), ← add_mul,
      show x⁻¹ + c = x⁻¹ * (1 + c * x) by
        rw [mul_add, mul_one, mul_comm c, ENNReal.inv_mul_cancel_left hx0 hx],
      mul_assoc, ENNReal.mul_inv_cancel (by simp) h1, mul_one]
  obtain ⟨X, hX, hmax⟩ :=
    U.exists_isMaxOn_erealIntegral (P := P) hU h𝓔 ⟨1, h_one⟩ h_meas h_liminf
  refine ⟨X, hX, fun Y hY ↦ ?_⟩
  have h := U.lintegral_deriv_mul_le_of_isMaxOn hU h𝓔 h_one h_meas hX hmax hY
  simp only [hD] at h
  calc ∫⁻ ω, Y ω / (X ω * (1 + c * X ω)) ∂P
      = ∫⁻ ω, (X ω * (1 + c * X ω))⁻¹ * Y ω ∂P := by simp_rw [ENNReal.div_eq_inv_mul]
    _ ≤ ∫⁻ ω, (X ω * (1 + c * X ω))⁻¹ * X ω ∂P := h
    _ ≤ ∫⁻ ω, (1 + c * X ω)⁻¹ ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h0 : X ω ≠ 0 ∨ 1 + c * X ω ≠ ∞ := by
          by_cases hX0 : X ω = 0 <;> simp [hX0]
        rw [ENNReal.mul_inv h0 (.inr (by simp)), mul_right_comm]
        exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

/-! ### Numeraires for the logarithm -/

/-- The first-order condition for a bounded logarithm, tested against `Y`, controls the zeros and
infinities of the functions: `Y` vanishes where `X` does, and `X` is infinite where `Y` is. -/
private theorem ae_zero_top_of_lintegral_div_mul_le [IsFiniteMeasure P] {X Y : Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hc : c ≠ ∞)
    (h : ∫⁻ ω, Y ω / X ω * (1 + c * X ω)⁻¹ ∂P ≤ ∫⁻ ω, (1 + c * X ω)⁻¹ ∂P) :
    ∀ᵐ ω ∂P, (X ω = 0 → Y ω = 0) ∧ (Y ω = ∞ → X ω = ∞) := by
  let a (ω : Ω) : ℝ≥0∞ := (1 + c * X ω)⁻¹
  have h_fin : ∫⁻ ω, a ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P univ)
      ((lintegral_mono fun ω ↦ ENNReal.inv_le_one.2 le_self_add).trans_eq lintegral_one)
  -- the weight is moved to the numerator of the ratio
  have hYa : AEMeasurable (fun ω ↦ Y ω * a ω) P := by fun_prop
  have h_ne : ∫⁻ ω, Y ω * a ω / X ω ∂P ≠ ∞ := by
    simp_rw [ENNReal.mul_div_right_comm]
    exact ne_top_of_le_ne_top h_fin h
  filter_upwards [hX.ae_eq_zero_imp_eq_zero_of_lintegral_div_ne_top hYa h_ne,
    hX.ae_eq_top_imp_eq_top_of_lintegral_div_ne_top hYa h_ne] with ω h_zero h_top
  by_cases hX_top : X ω = ∞
  · simp [hX_top]
  have ha0 : a ω ≠ 0 := by simp [a, ENNReal.mul_eq_top, hX_top, hc]
  exact ⟨fun h0 ↦ (mul_eq_zero.1 (h_zero h0)).resolve_right ha0,
    fun hY_top ↦ h_top (by rw [hY_top, ENNReal.top_mul ha0])⟩

/-- A sequence of approximate numeraires for the logarithm, which are infinite almost everywhere on
the same set, the complement of `T`. -/
private theorem exists_seq_lintegral_div_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) (h_one : 1 ∈ 𝓔) :
    ∃ (X : ℕ → Ω → ℝ≥0∞) (T : Set Ω), MeasurableSet T ∧ (∀ k, X k ∈ 𝓔) ∧
      (∀ k, ∀ᵐ ω ∂P, X k ω ≠ 0 ∧ (X k ω = ∞ ↔ ω ∉ T)) ∧
      (∀ Y ∈ 𝓔, ∀ᵐ ω ∂P, Y ω = ∞ → ω ∉ T) ∧
      ∀ k, ∀ Y ∈ 𝓔, ∫⁻ ω in T, Y ω / X k ω * (1 + (4⁻¹) ^ k * X k ω)⁻¹ ∂P ≤ P T := by
  have h4 (k : ℕ) : ((4 : ℝ≥0∞)⁻¹) ^ k ≠ 0 := pow_ne_zero _ (by simp)
  have h4' (k : ℕ) : ((4 : ℝ≥0∞)⁻¹) ^ k ≠ ∞ := ENNReal.pow_ne_top (by simp)
  choose X hX hX_le using fun k : ℕ ↦
    h𝓔.exists_forall_lintegral_div_mul_one_add_le h_liminf h_meas h_one (h4 k) (h4' k)
  let a (k : ℕ) (ω : Ω) : ℝ≥0∞ := (1 + (4⁻¹) ^ k * X k ω)⁻¹
  have ha_one (k : ℕ) (ω : Ω) : a k ω ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have h_le (k : ℕ) {Y : Ω → ℝ≥0∞} (hY : Y ∈ 𝓔) :
      ∫⁻ ω, Y ω / X k ω * a k ω ∂P ≤ ∫⁻ ω, a k ω ∂P := by
    refine (lintegral_congr fun ω ↦ ?_).trans_le (hX_le k Y hY)
    have h0 : X k ω ≠ 0 ∨ 1 + (4⁻¹) ^ k * X k ω ≠ ∞ := by
      by_cases hX0 : X k ω = 0 <;> simp [hX0]
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv h0 (Or.inr (by simp)), mul_assoc]
  have h_ae (k : ℕ) {Y : Ω → ℝ≥0∞} (hY : Y ∈ 𝓔) :
      ∀ᵐ ω ∂P, (X k ω = 0 → Y ω = 0) ∧ (Y ω = ∞ → X k ω = ∞) :=
    ae_zero_top_of_lintegral_div_mul_le (h_meas _ (hX k)) (h_meas _ hY) (h4' k) (h_le k hY)
  -- all the functions `X k` are infinite almost everywhere where `X 0` is
  have hX0 := h_meas _ (hX 0)
  let T : Set Ω := {ω | hX0.mk _ ω ≠ ∞}
  have hT : MeasurableSet T := hX0.measurable_mk (measurableSet_singleton ∞).compl
  have hXT (k : ℕ) : ∀ᵐ ω ∂P, X k ω ≠ 0 ∧ (X k ω = ∞ ↔ ω ∉ T) := by
    filter_upwards [h_ae k h_one, h_ae k (hX 0), h_ae 0 (hX k), hX0.ae_eq_mk] with ω h1 h2 h3 h4
    exact ⟨fun h ↦ one_ne_zero (h1.1 h), by simpa [T, ← h4] using ⟨h3.2, h2.2⟩⟩
  refine ⟨X, T, hT, hX, hXT, fun Y hY ↦ ?_, fun k Y hY ↦ ?_⟩
  · filter_upwards [h_ae 0 hY, hXT 0] with ω h1 h2 hY_top
    exact h2.2.1 (h1.2 hY_top)
  · refine (setLIntegral_le_lintegral _ _).trans ((h_le k hY).trans ?_)
    rw [← lintegral_indicator_one hT]
    refine lintegral_mono_ae ((hXT k).mono fun ω hω ↦ ?_)
    by_cases hωT : ω ∈ T
    · simpa [hωT] using ha_one k ω
    · simp [hωT, a, hω.2.2 hωT, h4 k, ENNReal.mul_top]

/-- **Existence of a numeraire for the logarithm.** Let `P` be a finite measure and `𝓔` a convex set
of `P`-almost everywhere measurable functions with values in `[0, ∞]` which contains `1` and is
closed under the lower limit of sequences. There is `X ∈ 𝓔` such that
`∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`. The supremum of the expected logarithms of the
elements of `𝓔` may be infinite. -/
theorem _root_.Convex.exists_forall_lintegral_div_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) (h_one : 1 ∈ 𝓔) :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔, ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} := by
  obtain ⟨X, T, hT, hX, hXT, hT_top, h_le⟩ :=
    exists_seq_lintegral_div_le h𝓔 h_liminf h_meas h_one
  have hX_meas (k : ℕ) := h_meas _ (hX k)
  let a (k : ℕ) (ω : Ω) : ℝ≥0∞ := (1 + (4⁻¹) ^ k * X k ω)⁻¹
  have ha_meas (k : ℕ) : AEMeasurable (a k) P := by fun_prop
  -- the weights tend to `1` where an element `W` of `𝓔` is finite, so almost everywhere on `T`
  obtain ⟨W, hW, hW_lim⟩ := h𝓔.exists_forall_tendsto_mul_zero_of_liminf_mem h_liminf hX
    (c := fun k ↦ (4⁻¹) ^ k) <| by
      simp_rw [← mul_pow, two_mul, ENNReal.inv_four_add_inv_four]
      exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  have ha_lim : ∀ᵐ ω ∂P.restrict T, Tendsto (fun k ↦ a k ω) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_of_ae (hT_top W hW), ae_restrict_mem hT] with ω hω hωT
    simpa using ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add (hW_lim ω fun h ↦ hω h hωT)).inv
  obtain ⟨φ, hφ, h_ae⟩ :=
    MeasureTheory.exists_strictMono_ae_exists_tendsto_of_lintegral_div_mul_le
      (fun k ↦ (hX_meas k).restrict) (fun k ↦ (ae_restrict_iff' hT).2 <| (hXT k).mono
        fun ω hω hωT ↦ ⟨hω.1, by simp [hω.2, hωT]⟩) (fun k ↦ (ha_meas k).restrict)
      ha_lim fun j k ↦ by simpa using h_le k _ (hX j)
  let Z (ω : Ω) : ℝ≥0∞ := liminf (fun n ↦ X (φ n) ω) atTop
  have hZ : Z ∈ 𝓔 := h_liminf _ fun n ↦ hX (φ n)
  -- outside `T`, the limit is infinite
  have hZ_top : ∀ᵐ ω ∂P, ω ∉ T → Z ω = ∞ := by
    filter_upwards [ae_all_iff.2 hXT] with ω hω hωT
    simp [Z, fun k ↦ (hω k).2.2 hωT]
  -- on `T`, pass to the limit with Fatou's lemma
  have h_int {Y : Ω → ℝ≥0∞} (hY : Y ∈ 𝓔) : ∫⁻ ω in T, Y ω / Z ω ∂P ≤ P T :=
    (MeasureTheory.lintegral_div_le_liminf_lintegral_div
      (Y := fun n ω ↦ Y ω * a (φ n) ω) (X := fun n ↦ X (φ n))
      (fun n ↦ ((h_meas Y hY).mul (ha_meas (φ n))).restrict)
      (fun n ↦ (hX_meas (φ n)).restrict)
      (ha_lim.mono fun ω hω ↦ by
        simpa using ENNReal.Tendsto.const_mul (hω.comp hφ.tendsto_atTop) (.inl one_ne_zero))
      (h_ae.mono fun ω ⟨l, hl⟩ ↦ by simpa [Z, hl.liminf_eq] using hl)).trans
      (liminf_le_of_frequently_le' (.of_forall fun n ↦ by
        simpa only [ENNReal.mul_div_right_comm] using h_le _ Y hY))
  refine ⟨Z, hZ, fun Y hY ↦ ?_⟩
  have h_compl : ∫⁻ ω in Tᶜ, Y ω / Z ω ∂P = 0 := by
    rw [setLIntegral_congr_fun_ae hT.compl
      (hZ_top.mono fun ω hω hωT ↦ show Y ω / Z ω = 0 by simp [hω hωT]), lintegral_zero]
  rw [← lintegral_add_compl _ hT, h_compl, add_zero]
  -- the limit is positive and finite almost everywhere on `T`
  refine (h_int hY).trans (measure_mono_ae ?_)
  have h_fin := (h_meas _ hZ).restrict.ae_eq_zero_imp_eq_zero_of_lintegral_div_ne_top
    (h_meas _ h_one).restrict (ne_top_of_le_ne_top (measure_ne_top P T) (h_int h_one))
  filter_upwards [(ae_restrict_iff' hT).1 h_fin, hT_top Z hZ] with ω h1 h2 hωT
  exact ⟨fun h0 ↦ one_ne_zero (h1 hωT h0), fun h ↦ h2 h hωT⟩

/-- **Existence of a numeraire for the logarithm** in a class: for a finite measure `P`, a class
`𝓔` in the sense of `TauCeti.IsEVarClass` has an element `X` such that
`∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`. -/
theorem IsEVarClass.exists_forall_lintegral_div_le (h𝓔 : IsEVarClass 𝓔) (P : Measure Ω)
    [IsFiniteMeasure P] :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔, ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} :=
  h𝓔.convex.exists_forall_lintegral_div_le h𝓔.liminf_mem
    (fun _ hX ↦ (h𝓔.measurable hX).aemeasurable) h𝓔.one_mem

/-- **Existence of the numeraire e-variable** (Larsson–Ramdas–Ruf). Let `S` be a set of measures of
mass at most `1`, the null hypothesis, and `P` a finite measure, the alternative. Among the
e-variables for `S`, there is an `X` such that `∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for all the
others. The set `S` is arbitrary: it need not be convex, nor dominated by a measure. -/
theorem exists_forall_lintegral_div_le_of_measure_univ_le_one {S : Set (Measure Ω)}
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ X : Ω → ℝ≥0∞, IsEVar X S ∧ ∀ Y : Ω → ℝ≥0∞, IsEVar Y S →
      ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} :=
  (isEVarClass_isEVar S hS).exists_forall_lintegral_div_le P

end TauCeti
