/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli

import Mathlib.Probability.Decision.Risk.Basic

/-!
# Lower bounds on Bayes risks from the relative entropy

Consider an estimation problem with a measurable loss `ℓ : Θ → Y → ℝ≥0∞` bounded by `1`. A prior `π`
and an experiment `Q : Kernel Θ X` determine the joint law `π ⊗ₘ Q` of the parameter and the
observation, and a Bayes risk `R(Q, π)`. If two pairs `(Q, π)` and `(P, ξ)` have close joint laws,
then their Bayes risks are close:
`klBin (R(Q, π)) (R(P, ξ)) ≤ klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P)`,
where `klBin` is the binary relative entropy. The chain rule
`InformationTheory.klDiv_compProd_eq_add` writes the right side as
`klDiv π ξ + klDiv (π ⊗ₘ Q) (π ⊗ₘ P)`.

The loss of one estimator is a `[0, 1]`-valued function of the parameter and the observation, whose
means under the two joint laws are its two average risks, so its average risks satisfy this bound by
data processing. No Bayes estimator need exist. It is enough to bound the two infima over the
estimators separately, by `TauCeti.klDiv_bernoulliMeasure_le_of_isGLB`.

When `P` is the constant experiment with law `ζ`, the observation says nothing about the parameter,
and `R(P, π)` is the least risk `R₀` of an estimate made without observation, for every `ζ`. This
gives **Fano's inequality** for an arbitrary bounded loss,
`R ≥ 1 - (klDiv (π ⊗ₘ P) (π.prod ζ) + log 2) / (-log (1 - R₀))`.
The best choice of `ζ` is the law `P ∘ₘ π` of the observation, for which the divergence is the
mutual information of the parameter and the observation. For the uniform prior on `M` hypotheses and
the 0–1 loss, `1 - R₀` is `1 / M`, and this is the classical inequality, which
`TauCeti.fano_average_of_klDiv_ne_top` states for the average error of a test.

## Main statements

* `TauCeti.avgRisk_eq_lintegral_compProd`: the average risk is an integral for the joint law.
* `TauCeti.klDiv_bernoulliMeasure_avgRisk_le`, `TauCeti.klDiv_bernoulliMeasure_bayesRisk_le`: the
  relative entropy of the Bernoulli laws whose parameters are the average risks of an estimator, or
  the Bayes risks, is at most that of the joint laws.
* `TauCeti.ofReal_klBin_avgRisk_le_klDiv`, `TauCeti.ofReal_klBin_bayesRisk_le_klDiv`: the same
  bounds for the binary relative entropy `klBin`.
* `TauCeti.ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv`,
  `TauCeti.ofReal_klBin_bayesRisk_discard_bayesRisk_le_klDiv`: comparison with the risk without
  observation, with the two orders of the arguments.
* `TauCeti.one_sub_div_neg_log_le_toReal_bayesRisk`: Fano's inequality for a bounded loss.

## References

* X. Chen, A. Guntuboyina, Y. Zhang, *On Bayes risk lower bounds*, J. Mach. Learn. Res. 17 (2016),
  no. 218, 1–58, Lemma 3.3 and Theorem 3.2, for losses with values in `{0, 1}`.
* S. Gerchinovitz, P. Ménard, G. Stoltz, *Fano's inequality for random variables*, Statist. Sci. 35
  (2020), 178–201, for the reduction of `[0, 1]`-valued functions to Bernoulli laws.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, files by
Rémy Degenne: `Statlib/ForMathlib/Probability/Decision/Risk/Basic.lean`, declarations
`measurable_lintegral_loss` and `avgRisk_eq_lintegral_compProd`;
`Statlib/Divergence/FDiv/Estimation.lean`, declarations `fDiv_bernoulliMeasure_avgRisk_le` and
`fDiv_bernoulliMeasure_bayesRisk_le`; `Statlib/Divergence/KullbackLeibler/Estimation.lean`,
declarations `klDiv_bernoulliMeasure_bayesRisk_le` and `ofReal_klBerReal_bayesRisk_le_klDiv`; and
`Statlib/Divergence/MutualInformation/Estimation.lean`, declarations
`ofReal_klBerReal_bayesRisk_le_mutualInfoLeft` and `ofReal_klBerReal_bayesRisk_le_mutualInfoRight`.
The statements are those of Statlib for the relative entropy. The passage from estimators to Bayes
risks is different: Statlib uses the continuity of binary `f`-divergences.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Function Set unitInterval
open scoped ENNReal

namespace TauCeti

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {ℓ : Θ → Y → ℝ≥0∞}

/-! ### Average risks as integrals for the joint law -/

/-- The expected loss `∫⁻ y, ℓ θ y ∂κ x` of an estimator `κ` is a measurable function of the
parameter `θ` and the observation `x`. -/
theorem measurable_lintegral_loss (hℓ : Measurable (uncurry ℓ)) (κ : Kernel X Y)
    [IsSFiniteKernel κ] : Measurable fun z : Θ × X ↦ ∫⁻ y, ℓ z.1 y ∂κ z.2 := by
  have h := (hℓ.comp (measurable_fst.fst.prodMk measurable_snd)).lintegral_kernel_prod_right'
    (κ := κ.comap Prod.snd measurable_snd)
  simpa [Kernel.comap_apply] using h

/-- The average risk of an estimator is the integral of its expected loss for the joint law
`π ⊗ₘ P` of the parameter and the observation. -/
theorem avgRisk_eq_lintegral_compProd (hℓ : Measurable (uncurry ℓ)) (P : Kernel Θ X)
    [IsSFiniteKernel P] (κ : Kernel X Y) [IsSFiniteKernel κ] (π : Measure Θ) [SFinite π] :
    avgRisk ℓ P κ π = ∫⁻ z, ∫⁻ y, ℓ z.1 y ∂κ z.2 ∂(π ⊗ₘ P) := by
  rw [avgRisk, Measure.lintegral_compProd (measurable_lintegral_loss hℓ κ)]
  congr with θ
  rw [Kernel.lintegral_comp _ _ _ hℓ.of_uncurry_left]

/-! ### Losses bounded by `1` -/

/-- For a loss bounded by `1`, the average risk of an estimator lies in `[0, 1]`. -/
theorem toReal_avgRisk_mem_unitInterval (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (P : Kernel Θ X)
    [IsMarkovKernel P] (κ : Kernel X Y) [IsMarkovKernel κ] (π : Measure Θ)
    [IsProbabilityMeasure π] : (avgRisk ℓ P κ π).toReal ∈ I :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top
    (avgRisk_le_mul P κ π (C := 1) (by simpa))⟩

/-- For a loss bounded by `1`, the Bayes risk lies in `[0, 1]`. If `Y` is empty the Bayes risk is
`∞` or `0`, and its real value is `0`. -/
theorem toReal_bayesRisk_mem_unitInterval (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (P : Kernel Θ X)
    [IsMarkovKernel P] (π : Measure Θ) [IsProbabilityMeasure π] :
    (bayesRisk ℓ P π).toReal ∈ I := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rcases isEmpty_or_nonempty X with hX | hX <;> simp
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top
    (bayesRisk_le_mul P π (C := 1) (by simpa))⟩

/-- For a loss bounded by `1`, the real Bayes risk is the greatest lower bound of the real average
risks. -/
private theorem isGLB_range_toReal_avgRisk [Nonempty Y] (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (P : Kernel Θ X)
    [IsMarkovKernel P] (π : Measure Θ) [IsProbabilityMeasure π] :
    IsGLB (range fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦ (avgRisk ℓ P κ π).toReal)
      (bayesRisk ℓ P π).toReal := by
  have hle (κ : {κ : Kernel X Y // IsMarkovKernel κ}) : avgRisk ℓ P κ π ≠ ∞ := by
    have := κ.property
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (avgRisk_le_mul P κ.val π (C := 1) (by simpa))
  have : Nonempty {κ : Kernel X Y // IsMarkovKernel κ} :=
    ⟨Kernel.const X (Measure.dirac (Classical.arbitrary Y)), inferInstance⟩
  rw [bayesRisk, iInf_subtype', ENNReal.toReal_iInf hle]
  exact isGLB_ciInf ⟨0, by rintro _ ⟨κ, rfl⟩; exact ENNReal.toReal_nonneg⟩

section Comparison

variable {π ξ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure ξ]
  {P Q : Kernel Θ X} [IsMarkovKernel P] [IsMarkovKernel Q]

/-- **Average risks and relative entropy.** For a loss bounded by `1` and an estimator `κ`, let `p`
be its average risk for the experiment `Q` and the prior `π`, and `q` that for `P` and `ξ`. The
divergence of `Ber p` from `Ber q` is at most that of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. -/
theorem klDiv_bernoulliMeasure_avgRisk_le (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1)
    (κ : Kernel X Y) [IsMarkovKernel κ] {p q : I} (hp : (p : ℝ) = (avgRisk ℓ Q κ π).toReal)
    (hq : (q : ℝ) = (avgRisk ℓ P κ ξ).toReal) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) := by
  have hle (z : Θ × X) : ∫⁻ y, ℓ z.1 y ∂κ z.2 ≤ 1 := (lintegral_mono (hℓ1 z.1)).trans (by simp)
  have hmeas := measurable_lintegral_loss hℓ κ
  have hrisk (ρ : Measure Θ) [IsProbabilityMeasure ρ] (R : Kernel Θ X) [IsMarkovKernel R] :
      (avgRisk ℓ R κ ρ).toReal = ∫ z, (∫⁻ y, ℓ z.1 y ∂κ z.2).toReal ∂(ρ ⊗ₘ R) := by
    rw [avgRisk_eq_lintegral_compProd hℓ, integral_toReal hmeas.aemeasurable
      (ae_of_all _ fun z ↦ (hle z).trans_lt ENNReal.one_lt_top)]
  exact Measure.klDiv_bernoulliMeasure_le_klDiv_of_eq_integral _ _
    hmeas.ennreal_toReal.aemeasurable
    (ae_of_all _ fun z ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (hle z)⟩)
    (hp.trans (hrisk π Q)) (hq.trans (hrisk ξ P)) true false

/-- **Bayes risks and relative entropy.** For a loss bounded by `1`, let `p` be the Bayes risk for
the experiment `Q` and the prior `π`, and `q` that for `P` and `ξ`. The divergence of `Ber p` from
`Ber q` is at most that of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. In particular, if the divergence of
the joint laws is finite and `q = 0`, then `p = 0`. -/
theorem klDiv_bernoulliMeasure_bayesRisk_le (hℓ : Measurable (uncurry ℓ))
    (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) {p q : I} (hp : (p : ℝ) = (bayesRisk ℓ Q π).toReal)
    (hq : (q : ℝ) = (bayesRisk ℓ P ξ).toReal) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · -- Without actions, both real risks are `0`.
    have hpq : p = q := by
      ext
      rw [hp, hq]
      rcases isEmpty_or_nonempty X with hX | hX <;> simp
    simp [hpq]
  refine klDiv_bernoulliMeasure_le_of_isGLB
    (a := fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
      ⟨_, have := κ.property; toReal_avgRisk_mem_unitInterval hℓ1 Q κ.val π⟩)
    (b := fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
      ⟨_, have := κ.property; toReal_avgRisk_mem_unitInterval hℓ1 P κ.val ξ⟩)
    (hp ▸ isGLB_range_toReal_avgRisk hℓ1 Q π) (hq ▸ isGLB_range_toReal_avgRisk hℓ1 P ξ) fun κ ↦ ?_
  have := κ.property
  exact klDiv_bernoulliMeasure_avgRisk_le hℓ hℓ1 κ.val rfl rfl

variable (π ξ P Q)

/-- For a loss bounded by `1` and an estimator `κ`, the binary relative entropy of its average risk
for the experiment `Q` and the prior `π` from that for `P` and `ξ` is at most the relative entropy
of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. -/
theorem ofReal_klBin_avgRisk_le_klDiv (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    ENNReal.ofReal (klBin (avgRisk ℓ Q κ π).toReal (avgRisk ℓ P κ ξ).toReal) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) :=
  (ofReal_klBin_le_klDiv_bernoulliMeasure (measurableSet_singleton true) rfl (by simp)
    ⟨_, toReal_avgRisk_mem_unitInterval hℓ1 Q κ π⟩
    ⟨_, toReal_avgRisk_mem_unitInterval hℓ1 P κ ξ⟩).trans
    (klDiv_bernoulliMeasure_avgRisk_le hℓ hℓ1 κ rfl rfl)

/-- **Lower bound on Bayes risks.** For a loss bounded by `1`, the binary relative entropy of the
Bayes risk for the experiment `Q` and the prior `π` from that for `P` and `ξ` is at most the
relative entropy of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. If the second Bayes risk is `0` or `1` the
left side is `0`, and `TauCeti.klDiv_bernoulliMeasure_bayesRisk_le` says more. -/
theorem ofReal_klBin_bayesRisk_le_klDiv (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ Q π).toReal (bayesRisk ℓ P ξ).toReal) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) :=
  (ofReal_klBin_le_klDiv_bernoulliMeasure (measurableSet_singleton true) rfl (by simp)
    ⟨_, toReal_bayesRisk_mem_unitInterval hℓ1 Q π⟩
    ⟨_, toReal_bayesRisk_mem_unitInterval hℓ1 P ξ⟩).trans
    (klDiv_bernoulliMeasure_bayesRisk_le hℓ hℓ1 rfl rfl)

end Comparison

/-! ### Comparison with the risk without observation -/

section Discard

variable (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]
  (ζ : Measure X) [IsProbabilityMeasure ζ]

/-- For a loss bounded by `1`, the binary relative entropy of the Bayes risk from the Bayes risk
without observation is at most the relative entropy of the joint law `π ⊗ₘ P` from the product
`π.prod ζ`, for every probability measure `ζ`. For `ζ = P ∘ₘ π` the right side is the mutual
information of the parameter and the observation. -/
theorem ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv (hℓ : Measurable (uncurry ℓ))
    (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ P π).toReal (bayesRisk ℓ (Kernel.discard Θ) π).toReal) ≤
      klDiv (π ⊗ₘ P) (π.prod ζ) := by
  rw [bayesRisk_discard hℓ, ← bayesRisk_const hℓ ζ, ← Measure.compProd_const]
  exact ofReal_klBin_bayesRisk_le_klDiv π π (Kernel.const Θ ζ) P hℓ hℓ1

/-- For a loss bounded by `1`, the binary relative entropy of the Bayes risk without observation
from the Bayes risk is at most the relative entropy of the product `π.prod ζ` from the joint law
`π ⊗ₘ P`, for every probability measure `ζ`. -/
theorem ofReal_klBin_bayesRisk_discard_bayesRisk_le_klDiv (hℓ : Measurable (uncurry ℓ))
    (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ (Kernel.discard Θ) π).toReal (bayesRisk ℓ P π).toReal) ≤
      klDiv (π.prod ζ) (π ⊗ₘ P) := by
  rw [bayesRisk_discard hℓ, ← bayesRisk_const hℓ ζ, ← Measure.compProd_const]
  exact ofReal_klBin_bayesRisk_le_klDiv π π P (Kernel.const Θ ζ) hℓ hℓ1

/-- **Fano's inequality for a bounded loss.** Let `r₀` be the Bayes risk without observation, for a
loss bounded by `1`, and suppose that `0 < r₀ < 1`. If `D = klDiv (π ⊗ₘ P) (π.prod ζ)` is finite,
the Bayes risk is at least `1 - (D + log 2) / (-log (1 - r₀))`. -/
theorem one_sub_div_neg_log_le_toReal_bayesRisk (hℓ : Measurable (uncurry ℓ))
    (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) {r₀ : ℝ}
    (hr₀ : r₀ = (bayesRisk ℓ (Kernel.discard Θ : Kernel Θ Unit) π).toReal) (h01 : r₀ ∈ Ioo 0 1)
    (hζ : klDiv (π ⊗ₘ P) (π.prod ζ) ≠ ∞) :
    1 - ((klDiv (π ⊗ₘ P) (π.prod ζ)).toReal + Real.log 2) / -Real.log (1 - r₀) ≤
      (bayesRisk ℓ P π).toReal := by
  have h := (ENNReal.ofReal_le_iff_le_toReal hζ).1
    (ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv π P ζ hℓ hℓ1)
  rw [← hr₀] at h
  have hlog : 0 < -Real.log (1 - r₀) :=
    neg_pos.2 (Real.log_neg (sub_pos.2 h01.2) (sub_lt_self 1 h01.1))
  have hlow := neg_mul_log_sub_log_two_le_klBin
    (Icc.one_sub_mem (toReal_bayesRisk_mem_unitInterval hℓ1 P π))
    (Icc.one_sub_mem (Ioo_subset_Icc_self h01))
  rw [klBin_one_sub_one_sub] at hlow
  rw [sub_le_comm, le_div_iff₀ hlog]
  linarith

end Discard

end TauCeti
