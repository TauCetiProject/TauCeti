/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Minimax.Fano
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Le Cam's method for two mixtures

`TauCeti.minimaxRisk_ge_of_mixtures` bounds the minimax risk of randomized estimators
using two finite families of parameters. If every estimate incurs combined loss at least
`2 * δ` for each cross-family pair, the risk is at least `δ` times the mass shared by
the two uniform mixtures of observation laws. Repeating parameters allows rational weights.

For singleton families this gives the two-point method. For example, two targets at
distance `2 * s` have combined squared distance at least `2 * s ^ 2` from any estimate.
Thus the bound in this case is `s ^ 2` times the shared mass.

## References

* J. C. Duchi, *Lecture Notes on Statistics and Information Theory*, December 6, 2023,
  Theorem 10.1.1, p. 258, for norm loss and deterministic estimators.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- On any part of the mixture, the risk for the smallest loss in the family is bounded
by the worst risk of the estimator over the full model. -/
private theorem lintegral_iInf_le_iSup_risk (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X)
    (κ : Kernel X Y) {n : ℕ} (θ : Fin n → Θ) {ρ : Measure X}
    (hρ : ρ ≤ uniformMixture fun i ↦ P (θ i)) :
    ∫⁻ y, ⨅ i, ℓ (θ i) y ∂(κ ∘ₘ ρ) ≤ ⨆ t, ∫⁻ y, ℓ t y ∂((κ ∘ₖ P) t) := by
  refine (lintegral_mono' (Measure.bind_mono_left κ.aemeasurable hρ) le_rfl).trans ?_
  rw [uniformMixture_def, Measure.bind_smul _ _ κ.aemeasurable,
    Measure.bind_finset_sum _ _ κ.aemeasurable, lintegral_smul_measure, lintegral_finsetSum_measure]
  let R := ⨆ t, ∫⁻ y, ℓ t y ∂((κ ∘ₖ P) t)
  calc
    _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ _ : Fin n, R := by
      refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
      refine le_iSup_of_le (θ i) ?_
      rw [Kernel.comp_apply]
      exact lintegral_mono fun _ ↦ iInf_le _ i
    _ ≤ R := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

/-- **Le Cam's two-mixture bound.** Suppose the sum of losses for every pair of parameters
from opposite families is at least `2 * δ` at every estimate. Then the minimax risk is at
least `δ` times the testing affinity of the uniform mixtures. Only the first family's losses
need to be measurable. Mathlib's `tvDist` is twice the supremum over events of the absolute
difference of their probabilities. -/
theorem minimaxRisk_ge_of_mixtures (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) [IsMarkovKernel P]
    {a b : ℕ} [NeZero a] [NeZero b] (θ₀ : Fin a → Θ) (θ₁ : Fin b → Θ)
    (hℓ₀ : ∀ i, Measurable (ℓ (θ₀ i))) {δ : ℝ}
    (hsep : ∀ i j y, ENNReal.ofReal (2 * δ) ≤ ℓ (θ₀ i) y + ℓ (θ₁ j) y) :
    ENNReal.ofReal (δ * (1 - tvDist (uniformMixture fun i ↦ P (θ₀ i))
      (uniformMixture fun j ↦ P (θ₁ j)) / 2)) ≤ minimaxRisk ℓ P := by
  let μ := uniformMixture fun i ↦ P (θ₀ i)
  let ν := uniformMixture fun j ↦ P (θ₁ j)
  have haff : 1 - tvDist μ ν / 2 = (μ ⊓ ν).real univ := by
    rw [tvDist_eq_two_mul_measureReal_univ_sub_inf (by simp), probReal_univ]
    ring
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  rw [haff, ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal, minimaxRisk]
  refine le_iInf₂ fun κ hκ ↦ ?_
  -- Integrate both losses on the common part before charging each to its own family.
  let m₀ := fun y ↦ ⨅ i, ℓ (θ₀ i) y
  let m₁ := fun y ↦ ⨅ j, ℓ (θ₁ j) y
  have hmin (y : Y) : ENNReal.ofReal (2 * δ) ≤ m₀ y + m₁ y := by
    simp only [m₀, m₁, ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
    exact fun j i ↦ hsep i j y
  apply (ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top).mp
  calc
    _ = ∫⁻ _ : Y, ENNReal.ofReal (2 * δ) ∂(κ ∘ₘ (μ ⊓ ν)) := by
      rw [lintegral_const, Measure.comp_apply_univ, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, mul_assoc]
    _ ≤ ∫⁻ y, m₀ y + m₁ y ∂(κ ∘ₘ (μ ⊓ ν)) := lintegral_mono hmin
    _ ≤ _ := by
      rw [lintegral_add_left (Measurable.iInf hℓ₀), two_mul]
      exact add_le_add (lintegral_iInf_le_iSup_risk ℓ P κ θ₀ inf_le_left)
        (lintegral_iInf_le_iSup_risk ℓ P κ θ₁ inf_le_right)

end TauCeti
