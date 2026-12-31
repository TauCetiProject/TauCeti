/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.MissingData.ObservedLikelihood
import TauCeti.Probability.Kernel.CondDistrib.WithDensity

/-!
# Ignorability for Bayesian inference

Let `f θ` be a parametric family of full-data densities of a covariate–response pair `(X, Y)`, and
let `π φ` be a family of propensities. When the responses are missing at random, the likelihood of
a sample `o` of observed data is `∏ᵢ observedDensity ρ (f θ) (π φ) (oᵢ)`. If the parameters `θ` and
`φ` are independent under the prior, then the posterior of `θ` from this likelihood is the posterior
from the ignorable likelihood `∏ᵢ ignorableDensity ρ (f θ) (oᵢ)`, in which the missingness
mechanism does not appear (Little–Rubin, Theorem 6.1B and Corollary 6.1B, p. 135).

Posteriors are Mathlib's `condDistrib`, and they agree for almost every sample under the marginal
law of the data in the full model. Unlike ignorability for likelihood inference
(`TauCeti.setOf_isMaxOn_observedLikelihood`), no positivity of the propensity factors is needed:
samples at which the observed likelihood vanishes for every parameter form a null set.

The reference measure of the sample is an arbitrary measure `μ`; for `n` independent observations
it is `Measure.pi fun _ : Fin n ↦ observedReference ν ρ`. The statements only ask the joint laws to
be finite, so that the priors and the densities `f θ` need not be normalized. The case of interest
is that of an s-finite `μ` and an s-finite prior on `φ`. The joint laws are defined by Mathlib's
product measure, which is zero by definition when its second factor is not s-finite; the law of the
data is then zero, and a statement for almost every sample is empty.

## Main results

* `TauCeti.condDistrib_fst_ae_eq_ignorableLikelihood`: the posterior of `θ` from the observed-data
  likelihood is the posterior from the ignorable likelihood.
* `TauCeti.condDistrib_fst_ae_eq_ignorable`: it is also the posterior in the model with any known
  propensity strictly between `0` and `1`, for instance the constant `1 / 2`.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley, 2019.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Θ Φ ι : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Φ] [Fintype ι]
  {ρ : Measure ℝ} {f : Θ → X → ℝ → ℝ} {π : Φ → X → ℝ}

/-- The ignorable likelihood is jointly measurable in the parameter and the sample. -/
private theorem measurable_ignorableLikelihood [SFinite ρ]
    (hf : Measurable fun p : Θ × X × ℝ ↦ f p.1 p.2.1 p.2.2) :
    Measurable fun ω : Θ × (ι → Bool × X × ℝ) ↦
      ∏ i, ENNReal.ofReal (ignorableDensity ρ (f ω.1) (ω.2 i)) :=
  Finset.measurable_fun_prod _ fun i _ ↦ ((measurable_ignorableDensity_family hf).comp
    (by fun_prop : Measurable fun ω : Θ × (ι → Bool × X × ℝ) ↦ (ω.1, ω.2 i))).ennreal_ofReal

omit [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Φ] in
/-- The observed likelihood is the product of the propensity factors times the ignorable
likelihood. -/
private theorem prod_ofReal_observedDensity (hf0 : ∀ θ x y, 0 ≤ f θ x y) (θ : Θ) (p : X → ℝ)
    (o : ι → Bool × X × ℝ) :
    ∏ i, ENNReal.ofReal (observedDensity ρ (f θ) p (o i)) =
      (∏ i, ENNReal.ofReal (if (o i).1 then p (o i).2.1 else 1 - p (o i).2.1)) *
        ∏ i, ENNReal.ofReal (ignorableDensity ρ (f θ) (o i)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [observedDensity_eq_mul_ignorableDensity, ENNReal.ofReal_mul' (ignorableDensity_nonneg
    (hf0 θ) _)]

/-- The propensity factor of the likelihood is jointly measurable in the parameter and the
sample. -/
private theorem measurable_prod_propensityFactor
    (hπ : Measurable fun p : Φ × X ↦ π p.1 p.2) :
    Measurable fun ω : Φ × (ι → Bool × X × ℝ) ↦ ∏ i, ENNReal.ofReal
      (if (ω.2 i).1 then π ω.1 (ω.2 i).2.1 else 1 - π ω.1 (ω.2 i).2.1) := by
  refine Finset.measurable_fun_prod _ fun i _ ↦ Measurable.ennreal_ofReal ?_
  have h : Measurable fun ω : Φ × (ι → Bool × X × ℝ) ↦ π ω.1 (ω.2 i).2.1 :=
    hπ.comp (by fun_prop : Measurable fun ω : Φ × (ι → Bool × X × ℝ) ↦ (ω.1, (ω.2 i).2.1))
  exact Measurable.ite ((by fun_prop : Measurable fun ω : Φ × (ι → Bool × X × ℝ) ↦ (ω.2 i).1)
    (measurableSet_singleton true)) h (measurable_const.sub h)

variable [StandardBorelSpace Θ] [Nonempty Θ] [SFinite ρ] {pθ : Measure Θ} {pφ : Measure Φ}
  {μ : Measure (ι → Bool × X × ℝ)} {J : Measure ((Θ × Φ) × (ι → Bool × X × ℝ))} [IsFiniteMeasure J]
  {Jign : Measure (Θ × (ι → Bool × X × ℝ))} [IsFiniteMeasure Jign]

/-- **Ignorability for Bayesian inference.** Let `J` be the law of `((θ, φ), o)` with product prior
`pθ ⊗ pφ` and observed-data likelihood `∏ᵢ observedDensity ρ (f θ) (π φ) (oᵢ)`, and let `Jign` be
the law of `(θ, o)` with prior `pθ` and ignorable likelihood `∏ᵢ ignorableDensity ρ (f θ) (oᵢ)`,
both with respect to the reference measure `μ` of the sample `o`. If both laws are finite, then
the posterior of `θ` given `o` is the same under `J` and under `Jign`, for almost every `o`
under `J`. If `pφ` or `μ` is not s-finite, then `J = 0` by the convention for products of measures,
and the statement is empty. -/
theorem condDistrib_fst_ae_eq_ignorableLikelihood
    (hf : Measurable fun p : Θ × X × ℝ ↦ f p.1 p.2.1 p.2.2) (hf0 : ∀ θ x y, 0 ≤ f θ x y)
    (hπ : Measurable fun p : Φ × X ↦ π p.1 p.2)
    (hJ : J = ((pθ.prod pφ).prod μ).withDensity
      fun ω ↦ ∏ i, ENNReal.ofReal (observedDensity ρ (f ω.1.1) (π ω.1.2) (ω.2 i)))
    (hJign : Jign = (pθ.prod μ).withDensity
      fun ω ↦ ∏ i, ENNReal.ofReal (ignorableDensity ρ (f ω.1) (ω.2 i))) :
    condDistrib (fun ω ↦ ω.1.1) Prod.snd J =ᵐ[J.map Prod.snd]
      condDistrib Prod.fst Prod.snd Jign := by
  simp_rw [prod_ofReal_observedDensity hf0] at hJ
  exact condDistrib_fst_ae_eq_of_withDensity_mul (measurable_prod_propensityFactor hπ)
    (measurable_ignorableLikelihood hf) hJ hJign

/-- **Ignorability for Bayesian inference, known propensity.** Let `J` be the law of `((θ, φ), o)`
with product prior `pθ ⊗ pφ` and observed-data likelihood `∏ᵢ observedDensity ρ (f θ) (π φ) (oᵢ)`,
and let `Jign` be the law of `(θ, o)` with prior `pθ` and the observed-data likelihood of a fixed
propensity `π₀` with values strictly between `0` and `1`, both with respect to the reference
measure `μ` of the sample `o`. If both laws are finite, then the posterior of `θ` given `o` is the
same under `J` and under `Jign`, for almost every `o` under `J`. For `π₀ = 1 / 2` the likelihood of
`Jign` is `2⁻ⁿ` times the ignorable likelihood, with `n` the size of the sample. If `pφ` or `μ` is
not s-finite, then `J = 0` by the convention for products of measures, and the statement is empty.
-/
theorem condDistrib_fst_ae_eq_ignorable {π₀ : X → ℝ}
    (hf : Measurable fun p : Θ × X × ℝ ↦ f p.1 p.2.1 p.2.2) (hf0 : ∀ θ x y, 0 ≤ f θ x y)
    (hπ : Measurable fun p : Φ × X ↦ π p.1 p.2) (hπ₀ : Measurable π₀)
    (hπ₀01 : ∀ x, π₀ x ∈ Set.Ioo 0 1)
    (hJ : J = ((pθ.prod pφ).prod μ).withDensity
      fun ω ↦ ∏ i, ENNReal.ofReal (observedDensity ρ (f ω.1.1) (π ω.1.2) (ω.2 i)))
    (hJign : Jign = (pθ.prod μ).withDensity
      fun ω ↦ ∏ i, ENNReal.ofReal (observedDensity ρ (f ω.1) π₀ (ω.2 i))) :
    condDistrib (fun ω ↦ ω.1.1) Prod.snd J =ᵐ[J.map Prod.snd]
      condDistrib Prod.fst Prod.snd Jign := by
  -- `g` and `g₀` are the propensity factors of the two likelihoods
  let g (ω : Φ × (ι → Bool × X × ℝ)) : ℝ≥0∞ :=
    ∏ i, ENNReal.ofReal (if (ω.2 i).1 then π ω.1 (ω.2 i).2.1 else 1 - π ω.1 (ω.2 i).2.1)
  let g₀ (o : ι → Bool × X × ℝ) : ℝ≥0∞ :=
    ∏ i, ENNReal.ofReal (if (o i).1 then π₀ (o i).2.1 else 1 - π₀ (o i).2.1)
  have hg : Measurable g := measurable_prod_propensityFactor hπ
  have hg₀ : Measurable g₀ :=
    (measurable_prod_propensityFactor (π := fun _ : Unit ↦ π₀) (hπ₀.comp measurable_snd)).comp
      (measurable_prodMk_left (x := ()))
  have hg₀0 (o) : g₀ o ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ (ENNReal.ofReal_pos.2 ?_).ne'
    split_ifs
    exacts [(hπ₀01 _).1, sub_pos.2 (hπ₀01 _).2]
  have hg₀top (o) : g₀ o ≠ ∞ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  refine condDistrib_fst_ae_eq_of_withDensity_mul (pθ := pθ) (pφ := pφ) (μ := μ)
    (g := fun ω ↦ g ω / g₀ ω.2)
    (L := fun ω ↦ g₀ ω.2 * ∏ i, ENNReal.ofReal (ignorableDensity ρ (f ω.1) (ω.2 i)))
    (hg.div (hg₀.comp measurable_snd))
    ((hg₀.comp measurable_snd).mul (measurable_ignorableLikelihood hf)) ?_ ?_
  · simp_rw [hJ, prod_ofReal_observedDensity hf0, ← mul_assoc,
      ENNReal.div_mul_cancel (hg₀0 _) (hg₀top _), g]
  · simp_rw [hJign, prod_ofReal_observedDensity hf0, g₀]

end TauCeti
