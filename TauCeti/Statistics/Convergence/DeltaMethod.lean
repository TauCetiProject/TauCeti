/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Statistics.Convergence.BoundedInProbability
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# The delta method

If a sequence of estimators `Tₙ` satisfies `aₙ (Tₙ - θ) = O_P(1)` for a diverging rate `aₙ → ∞`
and `g : E → F` is Fréchet differentiable at `θ` with derivative `D`, then `Tₙ → θ` in
probability and the linearization remainder `aₙ (g (Tₙ) - g θ) - D (aₙ (Tₙ - θ))` tends to `0` in
probability. When `aₙ (Tₙ - θ) → Z` in distribution, Slutsky's replacement lemma yields
`aₙ (g (Tₙ) - g θ) → D Z` in distribution, with the `aₙ = √n` case giving the classical delta
method.

## Main statements

* `TauCeti.tendstoInMeasure_const_of_isBoundedInProbability_smul_sub` — `aₙ (Tₙ - θ) = O_P(1)`
  with `aₙ → ∞` implies `Tₙ → θ` in probability.
* `TauCeti.tendstoInMeasure_delta_method_remainder` — the linearization remainder
  `aₙ • (g (Tₙ) - g θ) - D (aₙ • (Tₙ - θ))` converges to `0` in probability whenever `aₙ → ∞` and
  `aₙ • (Tₙ - θ)` is bounded in probability, for any measure and without measurability assumptions.
* `TauCeti.tendstoInDistribution_delta_method` — general-rate delta method in seminormed real
  vector spaces without second-countability assumptions.
* `TauCeti.tendstoInDistribution_delta_method_sqrt` — the classical `√n`-rate delta method.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 3.1,
  p. 26.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `aₙ • (Tₙ - θ)` is bounded in probability for a diverging sequence `aₙ → ∞`, then `Tₙ → θ`
in probability, for any measure and without measurability assumptions. -/
theorem tendstoInMeasure_const_of_isBoundedInProbability_smul_sub
    {μ : Measure Ω} {a : ℕ → ℝ} {T : ℕ → Ω → E} {θ : E}
    (ha : Tendsto a atTop atTop)
    (hbd : IsBoundedInProbability μ (fun n ω ↦ a n • (T n ω - θ))) :
    TendstoInMeasure μ T atTop (fun _ ↦ θ) := by
  have hinv : TendstoInMeasure μ (fun n _ ↦ (a n)⁻¹) atTop (fun _ ↦ (0 : ℝ)) :=
    (tendsto_inv_atTop_zero.comp ha).tendstoInMeasure_const
  have hprod := tendstoInMeasure_smul_zero_of_tendstoInMeasure_zero hinv hbd
  rw [tendstoInMeasure_iff_norm] at hprod ⊢
  intro ε hε
  refine (hprod ε hε).congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  simp [inv_smul_smul₀ hn.ne']

/-- **Delta method remainder bound.** If `aₙ • (Tₙ - θ)` is bounded in probability for a diverging
sequence `aₙ → ∞` and `g : E → F` is Fréchet differentiable at `θ` with derivative `D`, then the
linearization remainder `aₙ • (g (Tₙ) - g θ) - D (aₙ • (Tₙ - θ))` converges to `0` in probability,
for any measure and without measurability assumptions. -/
theorem tendstoInMeasure_delta_method_remainder
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω}
    {a : ℕ → ℝ} {T : ℕ → Ω → E} {θ : E} {g : E → F} {D : E →L[ℝ] F}
    (ha : Tendsto a atTop atTop)
    (hbd : IsBoundedInProbability μ (fun n ω ↦ a n • (T n ω - θ)))
    (hd : HasFDerivAt g D θ) :
    TendstoInMeasure μ
      (fun n ω ↦ a n • (g (T n ω) - g θ) - D (a n • (T n ω - θ)))
      atTop (fun _ ↦ 0) := by
  have hT := tendstoInMeasure_const_of_isBoundedInProbability_smul_sub ha hbd
  let r : E → ℝ := fun x ↦ ‖g x - g θ - D (x - θ)‖ / ‖x - θ‖
  have hr0 : r θ = 0 := by simp [r]
  have hr_cont : ContinuousAt r θ := by
    rw [ContinuousAt, hr0]
    exact hd.isLittleO.norm_norm.tendsto_div_nhds_zero
  have hr_lim : TendstoInMeasure μ (fun n ω ↦ r (T n ω)) atTop (fun _ ↦ 0) :=
    hr0 ▸ hT.continuousAt_const_comp hr_cont
  have hprod := tendstoInMeasure_smul_zero_of_tendstoInMeasure_zero hr_lim hbd
  obtain ⟨δ, hδ, hcancel⟩ :=
    Metric.eventually_nhds_iff.1 hd.isLittleO.norm_norm.eventually_mul_div_cancel
  refine hprod.zero_of_norm_le_on (A := fun n ↦ {ω | dist (T n ω) θ < δ}) ?_ ?_
  · simpa only [Set.compl_ofPred, not_lt] using tendstoInMeasure_iff_dist.1 hT δ hδ
  · filter_upwards [ha.eventually_ge_atTop 0] with n hn ω hω
    have hr_nonneg : 0 ≤ r (T n ω) := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hmul : r (T n ω) * ‖T n ω - θ‖ = ‖g (T n ω) - g θ - D (T n ω - θ)‖ :=
      hcancel (Set.mem_ofPred_eq.mp hω)
    refine le_of_eq ?_
    calc ‖a n • (g (T n ω) - g θ) - D (a n • (T n ω - θ))‖
        = a n * ‖g (T n ω) - g θ - D (T n ω - θ)‖ := by
          simp only [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hn]
      _ = ‖r (T n ω) • (a n • (T n ω - θ))‖ := by
          simp only [norm_smul, Real.norm_of_nonneg hn, Real.norm_of_nonneg hr_nonneg, ← hmul]
          ring

/-- **General-rate delta method.** If `aₙ • (Tₙ - θ) → Z` in distribution for a diverging sequence
`aₙ → ∞` and `g : E → F` is Fréchet differentiable at `θ` with derivative `D`, with `g ∘ Tₙ`
almost-everywhere measurable whenever `aₙ ≠ 0`, then `aₙ • (g (Tₙ) - g θ) → D ∘ Z` in
distribution. Neither second countability nor `BorelSpace E` is required. -/
theorem tendstoInDistribution_delta_method
    {Ω' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {a : ℕ → ℝ} {T : ℕ → Ω → E} {θ : E} {Z : Ω' → E} {g : E → F} {D : E →L[ℝ] F}
    (ha : Tendsto a atTop atTop)
    (hlim : TendstoInDistribution (fun n ω ↦ a n • (T n ω - θ)) atTop Z (fun _ ↦ μ) μ')
    (hgT : ∀ n, a n ≠ 0 → AEMeasurable (fun ω ↦ g (T n ω)) μ)
    (hd : HasFDerivAt g D θ) :
    TendstoInDistribution (fun n ω ↦ a n • (g (T n ω) - g θ)) atTop (D ∘ Z) (fun _ ↦ μ) μ' := by
  have hbd := isBoundedInProbability_of_tendstoInDistribution hlim
  have hrem := tendstoInMeasure_delta_method_remainder ha hbd hd
  have hlin := hlim.continuous_comp D.continuous
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ a n • (g (T n ω) - g θ)) μ := fun n ↦ by
    by_cases hn : a n = 0
    · simpa only [hn, zero_smul] using aemeasurable_const
    · exact ((continuous_const_smul (a n)).comp
        (continuous_sub_right (g θ))).measurable.comp_aemeasurable (hgT n hn)
  exact hlin.congr_of_tendstoInMeasure_sub hmeas hrem

/-- **The delta method** at the classical `√n` rate. If `√n • (Tₙ - θ) → Z` in distribution and
`g : E → F` is Fréchet differentiable at `θ` with derivative `D`, with `g ∘ Tₙ` almost-everywhere
measurable for `n ≠ 0`, then `√n • (g (Tₙ) - g θ) → D ∘ Z` in distribution. -/
theorem tendstoInDistribution_delta_method_sqrt
    {Ω' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {T : ℕ → Ω → E} {θ : E} {Z : Ω' → E} {g : E → F} {D : E →L[ℝ] F}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop Z
      (fun _ ↦ μ) μ')
    (hgT : ∀ n : ℕ, n ≠ 0 → AEMeasurable (fun ω ↦ g (T n ω)) μ)
    (hd : HasFDerivAt g D θ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (g (T n ω) - g θ)) atTop (D ∘ Z)
      (fun _ ↦ μ) μ' :=
  tendstoInDistribution_delta_method
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hlim
    (fun n hn ↦ hgT n fun h0 ↦ hn (by simp [h0])) hd

end TauCeti
