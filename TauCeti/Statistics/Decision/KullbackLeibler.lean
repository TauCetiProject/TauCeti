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
public import TauCeti.InformationTheory.MutualInformation.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Decision.Risk.Basic
import TauCeti.Statistics.Decision.Risk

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

An estimator is a Markov kernel `κ` from observations to actions, so its loss may also depend on the
sampled action. Its conditional expected loss `∫⁻ y, ℓ θ y ∂κ x`, given the parameter `θ` and the
observation `x`, is a `[0, 1]`-valued function of `(θ, x)`, whose means under the two joint laws are
the two average risks of `κ`, so these satisfy the bound by data processing. No Bayes estimator need
exist. It is enough to bound the two infima over the estimators separately, by
`IsGLB.klDiv_bernoulliMeasure_le`.

Now compare an arbitrary experiment `P` with the constant experiment `Kernel.const Θ ζ` of law `ζ`,
under the same prior `π`. The observation of the constant experiment says nothing about the
parameter, so its Bayes risk is, for every `ζ`, the infimum `R₀` of the average risks of the
estimates made without observation, and its joint law is `π.prod ζ`. If `0 < R₀ < 1` and
`klDiv (π ⊗ₘ P) (π.prod ζ)` is finite, this gives **Fano's inequality** for an arbitrary measurable
loss bounded by `1`,
`R(P, π) ≥ 1 - (klDiv (π ⊗ₘ P) (π.prod ζ) + log 2) / (-log (1 - R₀))`.
The best choice of `ζ` is the law `P ∘ₘ π` of the observation, for which the divergence is the
mutual information `I` of the parameter and the observation, so that
`ENNReal.ofReal (klBin (R(P, π)) R₀) ≤ I`; the left side is `0` if `R₀` is `0` or `1`. For the
uniform prior on `M ≥ 2` hypotheses and the 0–1 loss, `1 - R₀` is `1 / M`, and this is the classical
inequality, which `TauCeti.fano_average_of_klDiv_ne_top` states for the average error of a test.

## Main statements

* `Measurable.klDiv_bernoulliMeasure_avgRisk_le`,
  `Measurable.klDiv_bernoulliMeasure_bayesRisk_le`: the relative entropy of the Bernoulli laws whose
  parameters are the average risks of an estimator, or the Bayes risks, is at most that of the joint
  laws.
* `MeasureTheory.Measure.ofReal_klBin_avgRisk_le_klDiv`,
  `MeasureTheory.Measure.ofReal_klBin_bayesRisk_le_klDiv`: the same bounds for the binary relative
  entropy `klBin`.
* `MeasureTheory.Measure.ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv`,
  `MeasureTheory.Measure.ofReal_klBin_bayesRisk_discard_bayesRisk_le_klDiv`: comparison with the
  risk without observation, with the two orders of the arguments.
* `MeasureTheory.Measure.ofReal_klBin_bayesRisk_le_mutualInfo`: **Fano's inequality** with the
  mutual information of the parameter and the observation, for `ENNReal.ofReal` of the real-valued
  `klBin`, which vanishes at the reference endpoints `0` and `1`.
* `MeasureTheory.Measure.one_sub_div_neg_log_le_toReal_bayesRisk`: Fano's inequality for a loss
  bounded by `1`.

## References

* X. Chen, A. Guntuboyina, Y. Zhang, *On Bayes risk lower bounds*, J. Mach. Learn. Res. 17 (2016),
  no. 218, 1–58, Lemma 3.3 and Theorem 3.2, for losses with values in `{0, 1}`.
* S. Gerchinovitz, P. Ménard, G. Stoltz, *Fano's inequality for random variables*, Statist. Sci. 35
  (2020), 178–201, for the reduction of `[0, 1]`-valued functions to Bernoulli laws.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, files by
Rémy Degenne: `Statlib/Divergence/FDiv/Estimation.lean`, declarations
`fDiv_bernoulliMeasure_avgRisk_le` and `fDiv_bernoulliMeasure_bayesRisk_le`;
`Statlib/Divergence/KullbackLeibler/Estimation.lean`,
declarations `klDiv_bernoulliMeasure_bayesRisk_le` and `ofReal_klBerReal_bayesRisk_le_klDiv`; and
`Statlib/Divergence/MutualInformation/Estimation.lean`, declarations
`ofReal_klBerReal_bayesRisk_le_mutualInfoLeft`, `ofReal_klBerReal_bayesRisk_le_mutualInfoRight`
and `ofReal_klBerReal_bayesRisk_le_mutualInfo`.
The statements are those of Statlib for the relative entropy. The passage from estimators to Bayes
risks is different: Statlib uses the continuity of binary `f`-divergences.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Function Set unitInterval
open scoped ENNReal

namespace TauCeti

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {ℓ : Θ → Y → ℝ≥0∞}

section Comparison

variable {π ξ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure ξ]
  {P Q : Kernel Θ X} [IsMarkovKernel P] [IsMarkovKernel Q]

/-- **Average risks and relative entropy.** For a loss bounded by `1` and an estimator `κ`, let `p`
be its average risk for the experiment `Q` and the prior `π`, and `q` that for `P` and `ξ`. The
divergence of `Ber p` from `Ber q` is at most that of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. -/
theorem _root_.Measurable.klDiv_bernoulliMeasure_avgRisk_le
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (κ : Kernel X Y) [IsMarkovKernel κ]
    {p q : I} (hp : (p : ℝ) = (avgRisk ℓ Q κ π).toReal) (hq : (q : ℝ) = (avgRisk ℓ P κ ξ).toReal) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) := by
  have hle (z : Θ × X) : ∫⁻ y, ℓ z.1 y ∂κ z.2 ≤ 1 := lintegral_le_const (ae_of_all _ (hℓ1 z.1))
  have hmeas := hℓ.lintegral_loss κ
  have hrisk (ρ : Measure Θ) [IsProbabilityMeasure ρ] (R : Kernel Θ X) [IsMarkovKernel R] :
      (avgRisk ℓ R κ ρ).toReal = ∫ z, (∫⁻ y, ℓ z.1 y ∂κ z.2).toReal ∂(ρ ⊗ₘ R) := by
    rw [hℓ.avgRisk_eq_lintegral_compProd, integral_toReal hmeas.aemeasurable
      (ae_of_all _ fun z ↦ (hle z).trans_lt ENNReal.one_lt_top)]
  exact Measure.klDiv_bernoulliMeasure_le_klDiv_of_eq_integral _ _
    hmeas.ennreal_toReal.aemeasurable
    (ae_of_all _ fun z ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (hle z)⟩)
    (hp.trans (hrisk π Q)) (hq.trans (hrisk ξ P)) true false

/-- **Bayes risks and relative entropy.** For a loss bounded by `1`, let `p` be the real Bayes
risk for the experiment `Q` and the prior `π`, and `q` that for `P` and `ξ`. The divergence of
`Ber p` from `Ber q` is at most that of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. In particular, if the
divergence of the joint laws is finite and `q = 0`, then `p = 0`. -/
theorem _root_.Measurable.klDiv_bernoulliMeasure_bayesRisk_le
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) {p q : I}
    (hp : (p : ℝ) = (bayesRisk ℓ Q π).toReal) (hq : (q : ℝ) = (bayesRisk ℓ P ξ).toReal) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · -- Without actions, both real risks are `0`.
    have hpq : p = q := by
      ext
      rw [hp, hq]
      rcases isEmpty_or_nonempty X with hX | hX <;> simp
    simp [hpq]
  refine IsGLB.klDiv_bernoulliMeasure_le
    (a := fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
      ⟨_, have := κ.property; toReal_avgRisk_mem_unitInterval hℓ1 Q κ.val π⟩)
    (b := fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦
      ⟨_, have := κ.property; toReal_avgRisk_mem_unitInterval hℓ1 P κ.val ξ⟩)
    (hp ▸ isGLB_range_toReal_avgRisk (C := 1) (by simpa) Q π)
    (hq ▸ isGLB_range_toReal_avgRisk (C := 1) (by simpa) P ξ) fun κ ↦ ?_
  have := κ.property
  exact hℓ.klDiv_bernoulliMeasure_avgRisk_le hℓ1 κ.val rfl rfl

variable (π ξ P Q)

/-- For a loss bounded by `1` and an estimator `κ`, the binary relative entropy of its average risk
for the experiment `Q` and the prior `π` from that for `P` and `ξ` is at most the relative entropy
of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. -/
theorem _root_.MeasureTheory.Measure.ofReal_klBin_avgRisk_le_klDiv
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ENNReal.ofReal (klBin (avgRisk ℓ Q κ π).toReal (avgRisk ℓ P κ ξ).toReal) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) :=
  ((measurableSet_singleton true).ofReal_klBin_le_klDiv_bernoulliMeasure rfl (by simp)
    ⟨_, toReal_avgRisk_mem_unitInterval hℓ1 Q κ π⟩
    ⟨_, toReal_avgRisk_mem_unitInterval hℓ1 P κ ξ⟩).trans
    (hℓ.klDiv_bernoulliMeasure_avgRisk_le hℓ1 κ rfl rfl)

/-- **Lower bound on Bayes risks.** For a loss bounded by `1`, the binary relative entropy of the
Bayes risk for the experiment `Q` and the prior `π` from that for `P` and `ξ` is at most the
relative entropy of the joint law `π ⊗ₘ Q` from `ξ ⊗ₘ P`. If the second Bayes risk is `0` or `1` the
left side is `0`, and `Measurable.klDiv_bernoulliMeasure_bayesRisk_le` says more. -/
theorem _root_.MeasureTheory.Measure.ofReal_klBin_bayesRisk_le_klDiv
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ Q π).toReal (bayesRisk ℓ P ξ).toReal) ≤
      klDiv (π ⊗ₘ Q) (ξ ⊗ₘ P) :=
  ((measurableSet_singleton true).ofReal_klBin_le_klDiv_bernoulliMeasure rfl (by simp)
    ⟨_, toReal_bayesRisk_mem_unitInterval hℓ1 Q π⟩
    ⟨_, toReal_bayesRisk_mem_unitInterval hℓ1 P ξ⟩).trans
    (hℓ.klDiv_bernoulliMeasure_bayesRisk_le hℓ1 rfl rfl)

end Comparison

/-! ### Comparison with the risk without observation -/

section Discard

variable (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]
  (ζ : Measure X) [IsProbabilityMeasure ζ]

/-- For a loss bounded by `1`, the binary relative entropy of the Bayes risk from the Bayes risk
without observation is at most the relative entropy of the joint law `π ⊗ₘ P` from the product
`π.prod ζ`, for every probability measure `ζ`. For `ζ = P ∘ₘ π` the right side is the mutual
information of the parameter and the observation. -/
theorem _root_.MeasureTheory.Measure.ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ P π).toReal (bayesRisk ℓ (Kernel.discard Θ) π).toReal) ≤
      klDiv (π ⊗ₘ P) (π.prod ζ) := by
  rw [bayesRisk_discard hℓ, ← bayesRisk_const hℓ ζ, ← Measure.compProd_const]
  exact Measure.ofReal_klBin_bayesRisk_le_klDiv π π (Kernel.const Θ ζ) P hℓ hℓ1

/-- For a loss bounded by `1`, the binary relative entropy of the Bayes risk without observation
from the Bayes risk is at most the relative entropy of the product `π.prod ζ` from the joint law
`π ⊗ₘ P`, for every probability measure `ζ`. -/
theorem _root_.MeasureTheory.Measure.ofReal_klBin_bayesRisk_discard_bayesRisk_le_klDiv
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ (Kernel.discard Θ) π).toReal (bayesRisk ℓ P π).toReal) ≤
      klDiv (π.prod ζ) (π ⊗ₘ P) := by
  rw [bayesRisk_discard hℓ, ← bayesRisk_const hℓ ζ, ← Measure.compProd_const]
  exact Measure.ofReal_klBin_bayesRisk_le_klDiv π π P (Kernel.const Θ ζ) hℓ hℓ1

/-- **Fano's inequality**: for a loss bounded by `1`, the real-valued binary divergence `klBin` of
the Bayes risk from the Bayes risk without observation, converted by `ENNReal.ofReal`, is at most
the mutual information of the parameter and the observation. If the Bayes risk without observation
is `0` or `1` the left side is `0`, even where the divergence of the two Bernoulli laws is infinite,
and `Measurable.klDiv_bernoulliMeasure_bayesRisk_le` says more. -/
theorem _root_.MeasureTheory.Measure.ofReal_klBin_bayesRisk_le_mutualInfo
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) :
    ENNReal.ofReal (klBin (bayesRisk ℓ P π).toReal (bayesRisk ℓ (Kernel.discard Θ) π).toReal) ≤
      Measure.mutualInfo (π ⊗ₘ P) := by
  rw [Measure.mutualInfo_compProd]
  exact Measure.ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv π P (P ∘ₘ π) hℓ hℓ1

/-- **Fano's inequality for a bounded loss.** Let `r₀` be the Bayes risk without observation, for a
loss bounded by `1`, and suppose that `0 < r₀ < 1`. If `D = klDiv (π ⊗ₘ P) (π.prod ζ)` is finite,
the Bayes risk is at least `1 - (D + log 2) / (-log (1 - r₀))`. -/
theorem _root_.MeasureTheory.Measure.one_sub_div_neg_log_le_toReal_bayesRisk
    (hℓ : Measurable (uncurry ℓ)) (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) {r₀ : ℝ}
    (hr₀ : r₀ = (bayesRisk ℓ (Kernel.discard Θ : Kernel Θ Unit) π).toReal) (h01 : r₀ ∈ Ioo 0 1)
    (hζ : klDiv (π ⊗ₘ P) (π.prod ζ) ≠ ∞) :
    1 - ((klDiv (π ⊗ₘ P) (π.prod ζ)).toReal + Real.log 2) / -Real.log (1 - r₀) ≤
      (bayesRisk ℓ P π).toReal := by
  have h := (ENNReal.ofReal_le_iff_le_toReal hζ).1
    (Measure.ofReal_klBin_bayesRisk_bayesRisk_discard_le_klDiv π P ζ hℓ hℓ1)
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
