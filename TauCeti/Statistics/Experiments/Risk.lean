/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Variance
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Real risk and garblings of statistical experiments

The risk of a randomized decision rule is the expected loss under the action distribution
induced by the sampling law. For squared-error loss on a real feature of the action, the risk
decomposes into the squared-error risk of the conditional expectation plus the expected
conditional variance (`TauCeti.risk_sub_sq_eq_add_integral_variance` and
`TauCeti.risk_sub_sq_eq_add_integral_variance_of_abs_le`). A garbling is a parameter-independent
kernel applied to the observation. A rule for the garbled experiment can be composed with that
kernel to preserve its action law and hence its risk at every parameter.

## References

* M. J. Schervish, *Theory of Statistics*, Springer (1995), §3.1.
* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, Academic Press
  (1967), §1.5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Θ X Y Z A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace A]

/-- The expected real loss of a randomized rule at parameter `θ`, integrated against the
distribution of its action under the sampling law `P θ`. -/
noncomputable def risk (P : Θ → Measure X) (L : Θ → A → ℝ) (κ : Kernel X A) (θ : Θ) : ℝ :=
  ∫ a, L θ a ∂(κ ∘ₘ P θ)

/-- The integral defining the risk of a randomized rule. -/
theorem risk_def (P : Θ → Measure X) (L : Θ → A → ℝ) (κ : Kernel X A) (θ : Θ) :
    risk P L κ θ = ∫ a, L θ a ∂(κ ∘ₘ P θ) := (rfl)

variable {P : Θ → Measure X} {L : Θ → A → ℝ} {κ : Kernel X A} {θ : Θ}

/-- Risk is the expected conditional loss given the observation. -/
theorem risk_eq_integral_integral (hL : Integrable (L θ) (κ ∘ₘ P θ)) :
    risk P L κ θ = ∫ x, ∫ a, L θ a ∂κ x ∂P θ := by
  rw [risk_def]
  exact Measure.integral_bind κ.aemeasurable hL

/-- For finitely many actions, the risk is the sum of the losses weighted by the action
probabilities. -/
theorem risk_eq_sum [Fintype A] [MeasurableSingletonClass A] [IsFiniteMeasure (κ ∘ₘ P θ)] :
    risk P L κ θ = ∑ a, (κ ∘ₘ P θ).real {a} * L θ a := by
  simp only [risk_def, integral_fintype Integrable.of_finite, smul_eq_mul]

/-- A bound on the absolute loss bounds the absolute risk under a probability law. -/
theorem abs_risk_le [IsProbabilityMeasure (κ ∘ₘ P θ)] {C : ℝ}
    (hL : ∀ᵐ a ∂(κ ∘ₘ P θ), |L θ a| ≤ C) : |risk P L κ θ| ≤ C := by
  simpa [risk_def, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := κ ∘ₘ P θ) (f := L θ) (by simpa [Real.norm_eq_abs] using hL)

/-- Expected loss is measurable in the parameter for a measurable loss and a kernel model. -/
theorem measurable_risk [MeasurableSpace Θ] (P : Kernel Θ X)
    [IsSFiniteKernel (κ ∘ₖ P)] (hL : Measurable (Function.uncurry L)) :
    Measurable (risk P L κ) := by
  have heq : risk P L κ = fun θ ↦ ∫ a, L θ a ∂((κ ∘ₖ P) θ) := by
    funext θ
    rw [risk_def, Kernel.comp_apply]
  rw [heq]
  exact (hL.stronglyMeasurable.integral_kernel_prod_right (κ := κ ∘ₖ P)).measurable

/-- For an integrable nonnegative loss the real risk represents the corresponding Lebesgue
integral. -/
theorem ofReal_risk_eq_lintegral (hL : Integrable (L θ) (κ ∘ₘ P θ))
    (h₀ : 0 ≤ᵐ[κ ∘ₘ P θ] L θ) :
    ENNReal.ofReal (risk P L κ θ) = ∫⁻ a, ENNReal.ofReal (L θ a) ∂(κ ∘ₘ P θ) := by
  simpa only [risk_def] using ofReal_integral_eq_lintegral_ofReal hL h₀

/-- The average of real risks is Mathlib's average risk after conversion to `ℝ≥0∞` for a
nonnegative loss with integrable fibres and integrable real risk. -/
theorem ofReal_integral_risk_eq_avgRisk [MeasurableSpace Θ] (P : Kernel Θ X) (π : Measure Θ)
    (hr : Integrable (risk P L κ) π)
    (hL : ∀ᵐ θ ∂π, Integrable (L θ) ((κ ∘ₖ P) θ) ∧ 0 ≤ᵐ[(κ ∘ₖ P) θ] L θ) :
    ENNReal.ofReal (∫ θ, risk P L κ θ ∂π) =
      avgRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P κ π := by
  have h₀ : 0 ≤ᵐ[π] risk P L κ := by
    filter_upwards [hL] with θ hθ
    simpa only [Pi.zero_apply, risk_def, Kernel.comp_apply] using integral_nonneg_of_ae hθ.2
  rw [ofReal_integral_eq_lintegral_ofReal hr h₀, avgRisk]
  apply lintegral_congr_ae
  filter_upwards [hL] with θ hθ
  simp only [Kernel.comp_apply] at hθ ⊢
  exact ofReal_risk_eq_lintegral hθ.1 hθ.2

/-- **Conditional-variance decomposition of squared-error risk.** For any Markov decision rule `κ`
and real action feature `φ` with finite conditional second moments almost everywhere under `P θ`,
the squared-error risk for estimating `g θ` equals the squared-error risk of the conditional
expectation `x ↦ ∫ a, φ a ∂κ x` plus the expected conditional variance `∫ x, Var[φ; κ x] ∂P θ`. -/
theorem risk_sub_sq_eq_add_integral_variance [IsMarkovKernel κ]
    (g : Θ → ℝ) {φ : A → ℝ} (hφ : AEStronglyMeasurable φ (κ ∘ₘ P θ))
    (hκ : ∀ᵐ x ∂P θ, MemLp φ 2 (κ x))
    (hmean : Integrable (fun x ↦ ((∫ a, φ a ∂κ x) - g θ) ^ 2) (P θ))
    (hvar : Integrable (fun x ↦ Var[φ; κ x]) (P θ)) :
    risk P (fun θ a ↦ (φ a - g θ) ^ 2) κ θ =
      (∫ x, ((∫ a, φ a ∂κ x) - g θ) ^ 2 ∂P θ) + ∫ x, Var[φ; κ x] ∂P θ := by
  have hpoint : (fun x ↦ ∫ a, ‖(φ a - g θ) ^ 2‖ ∂κ x) =ᵐ[P θ]
      fun x ↦ ((∫ a, φ a ∂κ x) - g θ) ^ 2 + Var[φ; κ x] := by
    filter_upwards [hκ] with x hx
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    simpa only [add_comm] using integral_sub_sq_eq_variance_add hx (g θ)
  have hbind : Integrable (fun a ↦ (φ a - g θ) ^ 2) (κ ∘ₘ P θ) := by
    refine (Measure.integrable_comp_iff ((hφ.sub aestronglyMeasurable_const).pow 2)).2 ⟨?_, ?_⟩
    · filter_upwards [hκ] with x hx
      exact (memLp_two_iff_integrable_sq (hx.aestronglyMeasurable.sub
        aestronglyMeasurable_const)).1 (hx.sub (memLp_const (g θ)))
    · exact (hmean.add hvar).congr hpoint.symm
  rw [risk_eq_integral_integral hbind, ← integral_add hmean hvar]
  refine integral_congr_ae ?_
  filter_upwards [hκ] with x hx
  simpa only [add_comm] using integral_sub_sq_eq_variance_add hx (g θ)

/-- **Conditional-variance decomposition of squared-error risk for bounded actions.** Under a
finite sampling measure `P θ`, any Markov rule `κ` and almost surely bounded a.e. strongly
measurable real action feature `φ` automatically satisfy the finite-moment and integrability
hypotheses of `TauCeti.risk_sub_sq_eq_add_integral_variance`. -/
theorem risk_sub_sq_eq_add_integral_variance_of_abs_le [IsFiniteMeasure (P θ)]
    [IsMarkovKernel κ] (g : Θ → ℝ) {φ : A → ℝ} (hφ : AEStronglyMeasurable φ (κ ∘ₘ P θ))
    {C : ℝ} (hC : ∀ᵐ a ∂(κ ∘ₘ P θ), |φ a| ≤ C) :
    risk P (fun θ a ↦ (φ a - g θ) ^ 2) κ θ =
      (∫ x, ((∫ a, φ a ∂κ x) - g θ) ^ 2 ∂P θ) + ∫ x, Var[φ; κ x] ∂P θ := by
  have hφ_ae : ∀ᵐ x ∂P θ, AEStronglyMeasurable φ (κ x) :=
    Measure.ae_aestronglyMeasurable_bind κ.aemeasurable hφ
  have hC_ae : ∀ᵐ x ∂P θ, ∀ᵐ a ∂κ x, |φ a| ≤ C :=
    Measure.ae_ae_of_ae_bind κ.aemeasurable hC
  have hκ : ∀ᵐ x ∂P θ, MemLp φ 2 (κ x) := by
    filter_upwards [hφ_ae, hC_ae] with x hφx hCx
    exact MemLp.of_bound hφx C (hCx.mono fun a ha ↦ by simpa only [Real.norm_eq_abs] using ha)
  have hmean_meas : AEStronglyMeasurable (fun x ↦ ∫ a, φ a ∂κ x) (P θ) :=
    Measure.aestronglyMeasurable_integral_bind κ.aemeasurable hφ
  have hmean : Integrable (fun x ↦ ((∫ a, φ a ∂κ x) - g θ) ^ 2) (P θ) := by
    refine Integrable.of_bound ((hmean_meas.sub aestronglyMeasurable_const).pow 2)
      ((|C| + |g θ|) ^ 2) ?_
    filter_upwards [hC_ae] with x hCx
    have h1 : |∫ a, φ a ∂κ x| ≤ C := by
      rw [← Real.norm_eq_abs]
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := κ x) (f := φ) (C := C)
          (hCx.mono fun a ha ↦ by rwa [Real.norm_eq_abs])
    have h2 : |(∫ a, φ a ∂κ x) - g θ| ≤ |C| + |g θ| :=
      (abs_sub _ _).trans (add_le_add (h1.trans (le_abs_self C)) le_rfl)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hvar : Integrable (fun x ↦ Var[φ; κ x]) (P θ) := by
    have hsq_meas : AEStronglyMeasurable (fun x ↦ ∫ a, φ a ^ 2 ∂κ x) (P θ) :=
      Measure.aestronglyMeasurable_integral_bind κ.aemeasurable (hφ.pow 2)
    have hvar_meas : AEStronglyMeasurable (fun x ↦ Var[φ; κ x]) (P θ) :=
      (hsq_meas.sub (hmean_meas.pow 2)).congr (hκ.mono fun x hx ↦ (variance_eq_sub hx).symm)
    refine Integrable.of_bound hvar_meas (C ^ 2) ?_
    filter_upwards [hκ, hC_ae] with x hx hCx
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _), variance_eq_sub hx]
    have hsq_le : ∫ a, (φ ^ 2) a ∂κ x ≤ C ^ 2 := by
      have hle : |∫ a, (φ ^ 2) a ∂κ x| ≤ C ^ 2 := by
        rw [← Real.norm_eq_abs]
        simpa only [probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const (μ := κ x) (f := φ ^ 2) (C := C ^ 2)
            (hCx.mono fun a ha ↦ by
              rw [Pi.pow_apply, Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) ha 2)
      exact (le_abs_self _).trans hle
    linarith [sq_nonneg (∫ a, φ a ∂κ x)]
  exact risk_sub_sq_eq_add_integral_variance g hφ hκ hmean hvar

/-- `Q` is a garbling of `P` if one Markov kernel transforms every sampling law of `P` into the
corresponding sampling law of `Q`. -/
def IsGarbling (P : Θ → Measure X) (Q : Θ → Measure Y) : Prop :=
  ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ θ, Q θ = K ∘ₘ P θ

/-- Characterization of garbling by a parameter-independent Markov kernel. -/
theorem isGarbling_iff (P : Θ → Measure X) (Q : Θ → Measure Y) :
    IsGarbling P Q ↔ ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ θ, Q θ = K ∘ₘ P θ := (Iff.rfl)

/-- Applying a Markov kernel to the sampling laws gives a garbling. -/
theorem isGarbling_comp (P : Θ → Measure X) (K : Kernel X Y) [IsMarkovKernel K] :
    IsGarbling P (fun θ ↦ K ∘ₘ P θ) :=
  (isGarbling_iff ..).2 ⟨K, inferInstance, fun _ ↦ rfl⟩

/-- The identity kernel leaves the experiment unchanged. -/
@[refl]
theorem IsGarbling.refl (P : Θ → Measure X) : IsGarbling P P := by
  simpa using isGarbling_comp P Kernel.id

/-- Composing the two garbling kernels gives a garbling of the original experiment. -/
@[trans]
theorem IsGarbling.trans {Q : Θ → Measure Y} {R : Θ → Measure Z}
    (hPQ : IsGarbling P Q) (hQR : IsGarbling Q R) : IsGarbling P R := by
  obtain ⟨K, hK, hQ⟩ := (isGarbling_iff ..).1 hPQ
  obtain ⟨J, hJ, hR⟩ := (isGarbling_iff ..).1 hQR
  exact (isGarbling_iff ..).2 ⟨J ∘ₖ K, inferInstance, fun θ ↦ by
    rw [hR, hQ, Measure.comp_assoc]⟩

instance : Trans (α := Θ → Measure X) (β := Θ → Measure Y) (γ := Θ → Measure Z)
    IsGarbling IsGarbling IsGarbling :=
  ⟨IsGarbling.trans⟩

/-- A decision rule that first applies the garbling kernel has the same risk in the original
experiment as the given rule in the garbled experiment. -/
theorem risk_comp_garbling (K : Kernel X Y) (δ : Kernel Y A) :
    risk P L (δ ∘ₖ K) = risk (fun θ ↦ K ∘ₘ P θ) L δ := by
  funext θ
  simp only [risk_def, Measure.comp_assoc]

/-- Every randomized rule in a garbled experiment has a randomized rule of equal risk in the
original experiment. -/
theorem IsGarbling.exists_risk_eq {Q : Θ → Measure Y} (h : IsGarbling P Q)
    (δ : Kernel Y A) [IsMarkovKernel δ] (L : Θ → A → ℝ) :
    ∃ κ : Kernel X A, IsMarkovKernel κ ∧ risk P L κ = risk Q L δ := by
  obtain ⟨K, hK, hQ⟩ := (isGarbling_iff ..).1 h
  exact ⟨δ ∘ₖ K, inferInstance, by rw [risk_comp_garbling, ← funext hQ]⟩

end TauCeti
