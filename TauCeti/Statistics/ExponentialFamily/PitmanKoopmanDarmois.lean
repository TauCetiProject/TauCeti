/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Experiments.Density
import TauCeti.MeasureTheory.Function.Monovary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp

/-!
# The Pitman–Koopman–Darmois theorem with monotone sufficient statistics

Suppose a family of σ-finite measures is mutually absolutely continuous with a finite reference
measure (in particular, a statistical model with a reference probability law).
For infinitely many sample sizes, suppose there is a single real statistic, common to all
parameters, through which each sample density factors monotonically. Then the one-observation
densities form a one-parameter exponential family: they are `C * exp (a * T)` for one measurable
statistic `T`, with parameter-dependent constants `C > 0` and `a`.

The common statistic at a given sample size must be independent of the parameter. It may change
with the sample size, and no measurability assumption on the parameter space is needed. In fact,
the sample statistics themselves need not be measurable: their compositions giving the densities
are measurable by the density hypothesis. The set of sample sizes need not contain `1`.

We take logarithms of the positive densities, turning product densities into sums. The sums of
any two log densities vary together almost everywhere, since both densities are nondecreasing
functions of the same statistic. The functional equation for monovarying sample sums makes all
log densities affine functions of one nonconstant log density. If every log density is almost
surely constant, a constant statistic suffices.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Theorem 1.7.16,
  pp. 36–37 (after Borges and Pfanzagl).
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

private theorem monovary_log_sample_sums {μ P Q : Measure X} [SigmaFinite μ]
    {f g : X → ℝ}
    (hf : HasDensity P μ f) (hg : HasDensity Q μ g)
    (hfpos : ∀ᵐ x ∂μ, 0 < f x) (hgpos : ∀ᵐ x ∂μ, 0 < g x)
    {n : ℕ} {T : (Fin n → X) → ℝ} {F G : ℝ → ℝ}
    (hF : Monotone F) (hG : Monotone G)
    (hPF : HasDensity (Measure.pi (fun _ : Fin n ↦ P))
      (Measure.pi (fun _ : Fin n ↦ μ)) (F ∘ T))
    (hQG : HasDensity (Measure.pi (fun _ : Fin n ↦ Q))
      (Measure.pi (fun _ : Fin n ↦ μ)) (G ∘ T)) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ μ),
      0 ≤ ((∑ i, Real.log (f (y i))) - ∑ i, Real.log (f (x i))) *
        ((∑ i, Real.log (g (y i))) - ∑ i, Real.log (g (x i))) := by
  have heqf := (HasDensity.pi (fun _ : Fin n ↦ hf)).ae_eq hPF
  have heqg := (HasDensity.pi (fun _ : Fin n ↦ hg)).ae_eq hQG
  have hposf : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i, 0 < f (x i) :=
    ae_all_iff.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ) (i := i)).eventually hfpos
  have hposg : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i, 0 < g (x i) :=
    ae_all_iff.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ) (i := i)).eventually hgpos
  filter_upwards [heqf, heqg, hposf, hposg] with x hxf hxg hxp hxq
  filter_upwards [heqf, heqg, hposf, hposg] with y hyf hyg hyp hyq
  have hxF : 0 < F (T x) := by
    simpa only [hxf, Function.comp_apply] using prod_pos (s := univ) (fun i _ ↦ hxp i)
  have hyF : 0 < F (T y) := by
    simpa only [hyf, Function.comp_apply] using prod_pos (s := univ) (fun i _ ↦ hyp i)
  have hxG : 0 < G (T x) := by
    simpa only [hxg, Function.comp_apply] using prod_pos (s := univ) (fun i _ ↦ hxq i)
  have hyG : 0 < G (T y) := by
    simpa only [hyg, Function.comp_apply] using prod_pos (s := univ) (fun i _ ↦ hyq i)
  rw [← Real.log_prod (fun i _ ↦ (hyp i).ne'), ← Real.log_prod (fun i _ ↦ (hxp i).ne'),
    ← Real.log_prod (fun i _ ↦ (hyq i).ne'), ← Real.log_prod (fun i _ ↦ (hxq i).ne'),
    hyf, hxf, hyg, hxg]
  rcases le_total (T x) (T y) with hxy | hyx
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hxF (hF hxy)))
      (sub_nonneg.mpr (Real.log_le_log hxG (hG hxy)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.log_le_log hyF (hF hyx)))
      (sub_nonpos.mpr (Real.log_le_log hyG (hG hyx)))

/-- **Pitman–Koopman–Darmois, monotone version.** If, for infinitely many sample sizes, all sample
densities factor monotonically through one common statistic, the model is an exponential family
in one measurable real statistic. The densities are relative to a finite reference measure mutually
absolutely continuous with every model law. No sample size, including `1`, is required to belong
to the infinite set. -/
theorem exists_exponential_family_of_monotone_sufficient_statistics {Θ : Type*}
    (P : Θ → Measure X) [∀ θ, SigmaFinite (P θ)] (P₀ : Measure X)
    [IsFiniteMeasure P₀] (heq : ∀ θ, P θ ≪ P₀ ∧ P₀ ≪ P θ) {N : Set ℕ} (hN : N.Infinite)
    (hmon : ∀ n ∈ N, ∃ T : (Fin n → X) → ℝ, ∀ θ, ∃ H : ℝ → ℝ, Monotone H ∧
      HasDensity (Measure.pi fun _ : Fin n ↦ P θ) (Measure.pi fun _ : Fin n ↦ P₀) (H ∘ T)) :
    ∃ T : X → ℝ, Measurable T ∧ ∀ θ, ∃ C > 0, ∃ a : ℝ,
      HasDensity (P θ) P₀ (fun x ↦ C * Real.exp (a * T x)) := by
  classical
  let f : Θ → X → ℝ := fun θ x ↦ ((P θ).rnDeriv P₀ x).toReal
  have hden (θ) : HasDensity (P θ) P₀ (f θ) := hasDensity_toReal_rnDeriv (heq θ).1
  have hpos (θ) : ∀ᵐ x ∂P₀, 0 < f θ x := (heq θ).2.ae_le (hden θ).ae_pos
  let l : Θ → X → ℝ := fun θ x ↦ Real.log (f θ x)
  have hl (θ) : Measurable (l θ) := (hden θ).measurable.log
  have hcmp (θ ψ) (n) (hn : n ∈ N) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ P₀), ∀ᵐ y ∂Measure.pi (fun _ : Fin n ↦ P₀),
        0 ≤ ((∑ i, l θ (y i)) - ∑ i, l θ (x i)) *
          ((∑ i, l ψ (y i)) - ∑ i, l ψ (x i)) := by
    obtain ⟨T, hT⟩ := hmon n hn
    obtain ⟨F, hF, hdF⟩ := hT θ
    obtain ⟨G, hG, hdG⟩ := hT ψ
    exact monovary_log_sample_sums (hden θ) (hden ψ) (hpos θ) (hpos ψ) hF hG hdF hdG
  have hexp (θ) : (fun x ↦ Real.exp (l θ x)) =ᵐ[P₀] f θ :=
    (hpos θ).mono fun x hx ↦ Real.exp_log hx
  by_cases hnc : ∃ θ, ¬ ∃ c : ℝ, l θ =ᵐ[P₀] fun _ ↦ c
  · obtain ⟨θ₀, hnc⟩ := hnc
    refine ⟨l θ₀, hl θ₀, fun θ ↦ ?_⟩
    obtain ⟨a, _, b, hab⟩ := exists_ae_eq_mul_add_of_monovary_sum
      (hl θ₀).aemeasurable (hl θ).aemeasurable hnc hN (hcmp θ₀ θ)
    refine ⟨Real.exp b, Real.exp_pos b, a, (hden θ).congr_ae (by fun_prop) ?_⟩
    filter_upwards [hexp θ, hab] with x hx hlx
    rw [← hx, hlx, Real.exp_add, mul_comm]
  · push Not at hnc
    refine ⟨fun _ ↦ 0, measurable_const, fun θ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hnc θ
    refine ⟨Real.exp c, Real.exp_pos c, 0, (hden θ).congr_ae measurable_const ?_⟩
    filter_upwards [hexp θ, hc] with x hx hlx
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [← hx, hlx]

end TauCeti
