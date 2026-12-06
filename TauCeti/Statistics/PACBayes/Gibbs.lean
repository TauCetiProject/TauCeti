/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Statistics.PACBayes.Catoni
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The Gibbs posterior

For a loss `ℓ`, a prior `π` on the hypotheses, an inverse temperature `β` and a sample `S`, the
*Gibbs posterior* `gibbsPosterior ℓ π β S` is the measure with density
`exp (-β r(θ, S)) / ∫ exp (-β r) dπ` with respect to `π`, where `r(θ, S)` is the empirical risk of
the hypothesis `θ` on `S`. It is Mathlib's exponentially tilted measure
`π.tilted fun θ ↦ -(β * empiricalRisk ℓ S θ)`.

The *Catoni objective* of a posterior `ρ` is `r(ρ) + KL(ρ‖π) / β`, the empirical risk averaged over
`ρ` penalised by the relative entropy to the prior. The relative entropy enters through `toReal`,
so the penalty is `0` when `KL(ρ‖π) = ∞`: the objective has its intended meaning only for
posteriors of finite relative entropy, which is why the minimisation results range over that set.
For a loss with values in `[0, 1]` and `β > 0`, the Gibbs posterior is its unique minimiser
among the posteriors of finite relative entropy, with minimum `-log (∫ exp (-β r) dπ) / β`. This
is the Gibbs variational identity `TauCeti.toReal_klDiv_tilted_right`, which writes `β` times the
objective at `ρ` as `KL(ρ‖G) - log ∫ exp (-β r) dπ`, read through the vanishing of the relative
entropy `KL(ρ‖G)` only at `ρ = G`.

Together with Catoni's bounds on the risk and on the empirical risk at confidence `δ / 2`, this
gives an oracle inequality: with probability at least `1 − δ`, the risk of the Gibbs posterior
exceeds the risk of every posterior `ρ` of finite relative entropy by at most
`β / (4n) + 2 (KL(ρ‖π) + log (2 / δ)) / β`.

There is also an oracle inequality in expectation: the mean over samples of the risk of the Gibbs
posterior exceeds the risk of every posterior `ρ` of finite relative entropy by at most
`β / (8n) + KL(ρ‖π) / β`. On each sample, the Donsker–Varadhan inequality at the Gibbs posterior
and its minimality bound `β R(G)` by `β r(ρ) + KL(ρ‖π) + log ∫ exp (β (R - r)) dπ`. Averaging over
samples, the logarithm is bounded by its tangent line and Hoeffding's exponential moment bound
controls the mean of `∫ exp (β (R - r)) dπ`, while the mean of `r(ρ)` is `R(ρ)`.

## Main definitions

* `TauCeti.PACBayes.gibbsPosterior`: the Gibbs posterior.
* `TauCeti.PACBayes.catoniObjective`: the Catoni objective `r(ρ) + KL(ρ‖π) / β`.

## Main results

* `TauCeti.PACBayes.catoniObjective_eq_toReal_klDiv_gibbsPosterior`: the objective at `ρ` is
  `(KL(ρ‖G) - log ∫ exp (-β r) dπ) / β`.
* `TauCeti.PACBayes.gibbsPosterior_isLeast`: the least value of the objective over posteriors of
  finite relative entropy is `-log (∫ exp (-β r) dπ) / β`, attained at the Gibbs posterior.
* `TauCeti.PACBayes.catoniObjective_gibbsPosterior_lt`: every other posterior of finite relative
  entropy has a strictly larger objective.
* `TauCeti.PACBayes.gibbsPosterior_oracle`: the oracle inequality in probability.
* `TauCeti.PACBayes.mul_integral_risk_gibbsPosterior_le`: the oracle inequality on a fixed sample,
  with the exponential moment of `β (R - r)` under the prior as its price.
* `TauCeti.PACBayes.integral_risk_gibbsPosterior_le`: the oracle inequality in expectation.

## References

* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, Definition 2.1 and Corollary 2.3,
  Theorem 4.1, and Theorem 4.2 with its proof.
* O. Catoni, *PAC-Bayesian supervised classification: the thermodynamics of statistical
  learning*, IMS Lecture Notes Monograph Series 56 (2007), arXiv:0712.0248, Lemma 1.1.3.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Function
open Real (exp log)
open scoped ENNReal

namespace TauCeti.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] {ℓ : Θ → Z → ℝ} {π : Measure Θ} {β : ℝ} {n : ℕ}
  {S : Fin n → Z}

/-- The Gibbs posterior of the loss `ℓ` with prior `π` at inverse temperature `β` on the sample
`S`: the measure with density `exp (-β r(θ, S)) / ∫ exp (-β r) dπ` with respect to `π`, where
`r(θ, S) = empiricalRisk ℓ S θ`. -/
noncomputable def gibbsPosterior (ℓ : Θ → Z → ℝ) (π : Measure Θ) (β : ℝ) (S : Fin n → Z) :
    Measure Θ :=
  π.tilted fun θ ↦ -(β * empiricalRisk ℓ S θ)

/-- The Gibbs posterior is the prior tilted by `-β` times the empirical risk. -/
theorem gibbsPosterior_def (ℓ : Θ → Z → ℝ) (π : Measure Θ) (β : ℝ) (S : Fin n → Z) :
    gibbsPosterior ℓ π β S = π.tilted fun θ ↦ -(β * empiricalRisk ℓ S θ) := (rfl)

/-- At inverse temperature `0` the Gibbs posterior is the prior. -/
@[simp]
theorem gibbsPosterior_zero (ℓ : Θ → Z → ℝ) (π : Measure Θ) [IsProbabilityMeasure π]
    (S : Fin n → Z) : gibbsPosterior ℓ π 0 S = π := by
  simp [gibbsPosterior_def]

/-- On the empty sample the Gibbs posterior is the prior. -/
@[simp]
theorem gibbsPosterior_fin_zero (ℓ : Θ → Z → ℝ) (π : Measure Θ) [IsProbabilityMeasure π]
    (β : ℝ) (S : Fin 0 → Z) : gibbsPosterior ℓ π β S = π := by
  simp [gibbsPosterior_def]

/-- The Gibbs posterior is a probability measure or the zero measure; it is the zero measure only
when the Gibbs weight `exp (-β r(θ, S))` is not `π`-integrable or `π = 0`. -/
instance (ℓ : Θ → Z → ℝ) (π : Measure Θ) (β : ℝ) (S : Fin n → Z) :
    IsZeroOrProbabilityMeasure (gibbsPosterior ℓ π β S) := by
  rw [gibbsPosterior_def]
  infer_instance

/-- The Catoni objective of the posterior `ρ`: its average empirical risk on the sample `S`
penalised by its relative entropy to the prior `π` at inverse temperature `β`,
`∫ empiricalRisk ℓ S θ dρ(θ) + (klDiv ρ π).toReal / β`. This is the intended objective only when
`klDiv ρ π ≠ ∞` and `β ≠ 0`; otherwise, under Lean's conventions for `ENNReal.toReal` and
division by `0`, the penalty is `0`. -/
noncomputable def catoniObjective (ℓ : Θ → Z → ℝ) (π : Measure Θ) (β : ℝ) (S : Fin n → Z)
    (ρ : Measure Θ) : ℝ :=
  ∫ θ, empiricalRisk ℓ S θ ∂ρ + (klDiv ρ π).toReal / β

/-- The formula defining the Catoni objective. -/
theorem catoniObjective_def (ℓ : Θ → Z → ℝ) (π : Measure Θ) (β : ℝ) (S : Fin n → Z)
    (ρ : Measure Θ) :
    catoniObjective ℓ π β S ρ = ∫ θ, empiricalRisk ℓ S θ ∂ρ + (klDiv ρ π).toReal / β := (rfl)

variable [MeasurableSpace Z]

/-- For a jointly measurable loss with values in `[0, 1]`, the Gibbs weight
`exp (-β r(θ, S))` is integrable against every finite prior. -/
private lemma integrable_exp_neg_mul_empiricalRisk [IsFiniteMeasure π]
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) (S : Fin n → Z) :
    Integrable (fun θ ↦ exp (-(β * empiricalRisk ℓ S θ))) π := by
  simpa only [neg_mul] using integrable_exp_mul_of_mem_Icc (X := (empiricalRisk ℓ S ·)) (t := -β)
    ((measurable_empiricalRisk hℓ).comp measurable_prodMk_right).aemeasurable
    (ae_of_all _ fun θ ↦
      ⟨empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S, empiricalRisk_le_one (fun z ↦ (hb θ z).2) S⟩)

/-- For a jointly measurable loss with values in `[0, 1]`, the potential `-β r(θ, S)` of the Gibbs
posterior is integrable against every finite measure. -/
private lemma integrable_neg_mul_empiricalRisk {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) (S : Fin n → Z) :
    Integrable (fun θ ↦ -(β * empiricalRisk ℓ S θ)) ρ :=
  ((integrable_empiricalRisk_of_norm_le hℓ (norm_le_one_of_mem_Icc hb) S).const_mul β).neg

/-- For a jointly measurable loss with values in `[0, 1]` and a probability prior, the Gibbs
posterior is a probability measure at every inverse temperature. -/
theorem isProbabilityMeasure_gibbsPosterior [IsProbabilityMeasure π]
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) (S : Fin n → Z) :
    IsProbabilityMeasure (gibbsPosterior ℓ π β S) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_mul_empiricalRisk hℓ hb β S)

/-- For a jointly measurable loss with values in `[0, 1]` and a finite prior `π`, every finite
measure `ρ` of finite relative entropy to `π` has finite relative entropy to the Gibbs posterior,
at every inverse temperature. -/
theorem klDiv_gibbsPosterior_right_ne_top [IsFiniteMeasure π] (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) (S : Fin n → Z) {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (hρ : klDiv ρ π ≠ ∞) :
    klDiv ρ (gibbsPosterior ℓ π β S) ≠ ∞ :=
  klDiv_tilted_right_ne_top (integrable_neg_mul_empiricalRisk hℓ hb β S)
    (integrable_exp_neg_mul_empiricalRisk hℓ hb β S) hρ

/-- For a jointly measurable loss with values in `[0, 1]` and a σ-finite prior `π`, the Gibbs
posterior has finite relative entropy to `π`, at every inverse temperature. -/
theorem klDiv_gibbsPosterior_left_ne_top [SigmaFinite π] (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) (S : Fin n → Z) :
    klDiv (gibbsPosterior ℓ π β S) π ≠ ∞ :=
  klDiv_tilted_left_ne_top (integrable_neg_mul_empiricalRisk hℓ hb β S)

/-- **The Gibbs variational identity for the Gibbs posterior.** For a jointly measurable loss with
values in `[0, 1]` and a probability prior `π`, every probability measure `ρ` of finite relative
entropy to `π` satisfies `β r(ρ) + KL(ρ‖π) = KL(ρ‖G) - log ∫ exp (-β r) dπ`, where `G` is the Gibbs
posterior at inverse temperature `β` and `r` the empirical risk on `S`. -/
theorem mul_integral_empiricalRisk_add_toReal_klDiv [IsProbabilityMeasure π]
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) (S : Fin n → Z)
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] (hρ : klDiv ρ π ≠ ∞) :
    β * ∫ θ, empiricalRisk ℓ S θ ∂ρ + (klDiv ρ π).toReal =
      (klDiv ρ (gibbsPosterior ℓ π β S)).toReal -
        log (∫ θ, exp (-(β * empiricalRisk ℓ S θ)) ∂π) := by
  rw [gibbsPosterior_def, toReal_klDiv_tilted_right (f := fun θ ↦ -(β * empiricalRisk ℓ S θ))
    (integrable_neg_mul_empiricalRisk hℓ hb β S) (integrable_exp_neg_mul_empiricalRisk hℓ hb β S)
    hρ, integral_neg, integral_const_mul]
  ring

/-- For a jointly measurable loss with values in `[0, 1]`, a probability prior `π` and `β ≠ 0`, the
Catoni objective of every probability measure `ρ` of finite relative entropy to `π` is
`(KL(ρ‖G) - log ∫ exp (-β r) dπ) / β`, where `G` is the Gibbs posterior and `r` the empirical risk
on `S`. -/
theorem catoniObjective_eq_toReal_klDiv_gibbsPosterior [IsProbabilityMeasure π]
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : β ≠ 0) (S : Fin n → Z)
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] (hρ : klDiv ρ π ≠ ∞) :
    catoniObjective ℓ π β S ρ =
      ((klDiv ρ (gibbsPosterior ℓ π β S)).toReal -
        log (∫ θ, exp (-(β * empiricalRisk ℓ S θ)) ∂π)) / β := by
  rw [← mul_integral_empiricalRisk_add_toReal_klDiv hℓ hb β S hρ, catoniObjective_def,
    add_div, mul_div_cancel_left₀ _ hβ]

/-- For a jointly measurable loss with values in `[0, 1]`, a probability prior `π` and `β ≠ 0`, the
Catoni objective of the Gibbs posterior is `-log (∫ exp (-β r) dπ) / β`, where `r` is the empirical
risk on `S`. -/
theorem catoniObjective_gibbsPosterior [IsProbabilityMeasure π] (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : β ≠ 0) (S : Fin n → Z) :
    catoniObjective ℓ π β S (gibbsPosterior ℓ π β S) =
      -log (∫ θ, exp (-(β * empiricalRisk ℓ S θ)) ∂π) / β := by
  have := isProbabilityMeasure_gibbsPosterior (π := π) hℓ hb β S
  rw [catoniObjective_eq_toReal_klDiv_gibbsPosterior hℓ hb hβ S
    (klDiv_gibbsPosterior_left_ne_top hℓ hb β S), klDiv_self, ENNReal.toReal_zero, zero_sub]

/-- For a jointly measurable loss with values in `[0, 1]`, a probability prior `π` and `β > 0`, the
Gibbs posterior has a Catoni objective at most that of every probability measure of finite relative
entropy to `π`. -/
theorem catoniObjective_gibbsPosterior_le [IsProbabilityMeasure π] (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : 0 < β) (S : Fin n → Z) {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] (hρ : klDiv ρ π ≠ ∞) :
    catoniObjective ℓ π β S (gibbsPosterior ℓ π β S) ≤ catoniObjective ℓ π β S ρ := by
  rw [catoniObjective_gibbsPosterior hℓ hb hβ.ne' S,
    catoniObjective_eq_toReal_klDiv_gibbsPosterior hℓ hb hβ.ne' S hρ]
  gcongr
  linarith [ENNReal.toReal_nonneg (a := klDiv ρ (gibbsPosterior ℓ π β S))]

/-- **The Gibbs posterior is the unique minimiser of the Catoni objective.** For a jointly
measurable loss with values in `[0, 1]`, a probability prior `π` and `β > 0`, every probability
measure of finite relative entropy to `π` other than the Gibbs posterior has a strictly larger
Catoni objective. -/
theorem catoniObjective_gibbsPosterior_lt [IsProbabilityMeasure π] (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : 0 < β) (S : Fin n → Z) {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] (hρ : klDiv ρ π ≠ ∞) (hne : ρ ≠ gibbsPosterior ℓ π β S) :
    catoniObjective ℓ π β S (gibbsPosterior ℓ π β S) < catoniObjective ℓ π β S ρ := by
  rw [catoniObjective_gibbsPosterior hℓ hb hβ.ne' S,
    catoniObjective_eq_toReal_klDiv_gibbsPosterior hℓ hb hβ.ne' S hρ]
  gcongr
  have hpos : 0 < (klDiv ρ (gibbsPosterior ℓ π β S)).toReal :=
    ENNReal.toReal_pos (mt klDiv_eq_zero_iff.1 hne) (klDiv_gibbsPosterior_right_ne_top hℓ hb β S hρ)
  linarith

/-- **The Gibbs posterior minimises the Catoni objective.** For a jointly measurable loss with
values in `[0, 1]`, a probability prior `π` and `β > 0`, the least value of the Catoni objective
over the probability measures of finite relative entropy to `π` is `-log (∫ exp (-β r) dπ) / β`,
where `r` is the empirical risk on `S`. It is attained at the Gibbs posterior, and only there
(`TauCeti.PACBayes.catoniObjective_gibbsPosterior_lt`). -/
theorem gibbsPosterior_isLeast [IsProbabilityMeasure π] (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : 0 < β) (S : Fin n → Z) :
    IsLeast (catoniObjective ℓ π β S '' {ρ | IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞})
      (-log (∫ θ, exp (-(β * empiricalRisk ℓ S θ)) ∂π) / β) := by
  refine ⟨⟨gibbsPosterior ℓ π β S, ⟨isProbabilityMeasure_gibbsPosterior hℓ hb β S,
    klDiv_gibbsPosterior_left_ne_top hℓ hb β S⟩, catoniObjective_gibbsPosterior hℓ hb hβ.ne' S⟩,
    ?_⟩
  rintro _ ⟨ρ, ⟨hρ, hKL⟩, rfl⟩
  rw [← catoniObjective_gibbsPosterior hℓ hb hβ.ne' S]
  exact catoniObjective_gibbsPosterior_le hℓ hb hβ S hKL

/-- **The oracle inequality for the Gibbs posterior.** For a jointly measurable loss with values in
`[0, 1]`, a probability prior `π`, a sample of size `n ≠ 0` drawn from the product of `P`, an
inverse temperature `β > 0` and `δ > 0`, the samples on which some posterior `ρ` of finite relative
entropy to `π` has `R(ρ) + β / (4n) + 2 (KL(ρ‖π) + log (2 / δ)) / β < R(G)` have outer probability
at most `δ`, where `G` is the Gibbs posterior of the sample and `R` the risk averaged over a
posterior. -/
theorem gibbsPosterior_oracle (P : Measure Z) [IsProbabilityMeasure P] (π : Measure Θ)
    [IsProbabilityMeasure π] (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧
        ∫ θ, risk P ℓ θ ∂ρ + β / (4 * n) + 2 * ((klDiv ρ π).toReal + log (2 / δ)) / β <
          ∫ θ, risk P ℓ θ ∂(gibbsPosterior ℓ π β S)} ≤ ENNReal.ofReal δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (catoni_bound P π hn hℓ hb hβ hδ2)
      (catoni_bound_empiricalRisk P π hn hℓ hb hβ hδ2)).trans_eq ?_))
  · rintro S ⟨ρ, hρ, hKL, hbad⟩
    by_contra hS
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hS
    have := isProbabilityMeasure_gibbsPosterior (π := π) hℓ hb β S
    -- Catoni's bound for the Gibbs posterior, its minimality, and Catoni's bound for the
    -- empirical risk of `ρ`, each at confidence `δ / 2`.
    have hG := hS.1 _ this (klDiv_gibbsPosterior_left_ne_top hℓ hb β S)
    have hmin := catoniObjective_gibbsPosterior_le hℓ hb hβ S hKL
    have hρ' := hS.2 ρ hρ hKL
    rw [catoniObjective_def, catoniObjective_def] at hmin
    rw [one_div_div] at hG hρ'
    have h4 : β / (4 * n) = β / (8 * n) + β / (8 * n) := by
      field_simp
      ring
    simp only [add_div, mul_div_assoc] at hG hρ' hbad hmin
    linarith
  · rw [← ENNReal.ofReal_add hδ2.le hδ2.le, add_halves]

/-- For a jointly measurable loss and an s-finite prior, the average under the Gibbs posterior of a
measurable function of the hypothesis is measurable in the sample. -/
theorem measurable_integral_gibbsPosterior [SFinite π] (hℓ : Measurable (uncurry ℓ)) (β : ℝ)
    {g : Θ → ℝ} (hg : Measurable g) :
    Measurable fun S : Fin n → Z ↦ ∫ θ, g θ ∂(gibbsPosterior ℓ π β S) := by
  have hf : Measurable (uncurry fun θ (S : Fin n → Z) ↦ exp (-(β * empiricalRisk ℓ S θ))) :=
    ((measurable_empiricalRisk hℓ).const_mul β).neg.exp
  have hZ := (hf.stronglyMeasurable.integral_prod_left (μ := π)).measurable
  simp_rw [gibbsPosterior_def, integral_tilted]
  exact ((hf.div (hZ.comp measurable_snd)).smul
    (hg.comp measurable_fst)).stronglyMeasurable.integral_prod_left.measurable

/-- For a loss with values in `[0, 1]` and a finite prior, the exponential moment weight
`exp (β (R(θ) - r(θ, S)))` is integrable against the prior. -/
private lemma integrable_exp_mul_risk_sub_empiricalRisk (P : Measure Z) [IsProbabilityMeasure P]
    [IsFiniteMeasure π] (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ)
    (S : Fin n → Z) :
    Integrable (fun θ ↦ exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ))) π :=
  integrable_exp_mul_of_mem_Icc (a := -1) (b := 1) ((measurable_risk hℓ).sub
    ((measurable_empiricalRisk hℓ).comp measurable_prodMk_right)).aemeasurable
    (ae_of_all _ fun θ ↦ risk_sub_empiricalRisk_mem_Icc (hb θ) S)

/-- **The oracle inequality for the Gibbs posterior on a fixed sample.** For a jointly measurable
loss with values in `[0, 1]`, a probability prior `π`, every inverse temperature `β` and every
sample `S`, every probability measure `ρ` of finite relative entropy to `π` satisfies
`β R(G) ≤ β r(ρ) + KL(ρ‖π) + log ∫ exp (β (R(θ) - r(θ, S))) dπ(θ)`, where `G` is the Gibbs
posterior of `S`, `R` the risk and `r` the empirical risk on `S`. -/
theorem mul_integral_risk_gibbsPosterior_le (P : Measure Z) [IsProbabilityMeasure P]
    [IsProbabilityMeasure π] (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    (β : ℝ) (S : Fin n → Z) {ρ : Measure Θ} [IsProbabilityMeasure ρ] (hρ : klDiv ρ π ≠ ∞) :
    β * ∫ θ, risk P ℓ θ ∂(gibbsPosterior ℓ π β S) ≤
      β * ∫ θ, empiricalRisk ℓ S θ ∂ρ + (klDiv ρ π).toReal +
        log (∫ θ, exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ∂π) := by
  have := isProbabilityMeasure_gibbsPosterior (π := π) hℓ hb β S
  have hKL := klDiv_gibbsPosterior_left_ne_top (π := π) hℓ hb β S
  have hnorm := norm_le_one_of_mem_Icc hb
  have hR := integrable_risk (ρ := gibbsPosterior ℓ π β S) (P := P) hℓ
    fun θ ↦ ae_of_all _ (hnorm θ)
  have hr := integrable_empiricalRisk_of_norm_le (ρ := gibbsPosterior ℓ π β S) hℓ hnorm S
  -- the Donsker–Varadhan inequality for `β (R - r)` under the Gibbs posterior
  have hDV := (ENNReal.ofReal_le_iff_le_toReal hKL).1
    (ofReal_integral_sub_log_integral_exp_le_klDiv
      (f := fun θ ↦ β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ((hR.sub hr).const_mul β)
      (integrable_exp_mul_risk_sub_empiricalRisk P hℓ hb β S))
  rw [integral_const_mul, integral_sub hR hr] at hDV
  -- the Gibbs variational identity at the Gibbs posterior and at `ρ`
  have hG := mul_integral_empiricalRisk_add_toReal_klDiv hℓ hb β S hKL
  have hρG := mul_integral_empiricalRisk_add_toReal_klDiv hℓ hb β S hρ
  rw [klDiv_self, ENNReal.toReal_zero] at hG
  linarith [ENNReal.toReal_nonneg (a := klDiv ρ (gibbsPosterior ℓ π β S))]

/-- On a fixed sample, the oracle inequality `TauCeti.PACBayes.mul_integral_risk_gibbsPosterior_le`
with its logarithm bounded by the tangent line at `exp c`, which is linear in the exponential
moment and so can be averaged over samples. -/
private lemma integral_risk_gibbsPosterior_le_add_div (P : Measure Z) [IsProbabilityMeasure P]
    [IsProbabilityMeasure π] (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    (hβ : 0 < β) (S : Fin n → Z) {ρ : Measure Θ} [IsProbabilityMeasure ρ] (hρ : klDiv ρ π ≠ ∞)
    (c : ℝ) :
    ∫ θ, risk P ℓ θ ∂(gibbsPosterior ℓ π β S) ≤ ∫ θ, empiricalRisk ℓ S θ ∂ρ +
      ((klDiv ρ π).toReal + c - 1 +
        (∫ θ, exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ∂π) / exp c) / β := by
  set F := ∫ θ, exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ∂π
  have hF : 0 < F := integral_exp_pos (integrable_exp_mul_risk_sub_empiricalRisk P hℓ hb β S)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hF (Real.exp_pos c))
  rw [Real.log_div hF.ne' (Real.exp_pos c).ne', Real.log_exp] at hlog
  have h := mul_integral_risk_gibbsPosterior_le P hℓ hb β S hρ
  rw [← sub_le_iff_le_add', le_div_iff₀ hβ]
  linarith

/-- **The oracle inequality in expectation for the Gibbs posterior.** For a jointly measurable loss
with values in `[0, 1]`, a probability prior `π`, a sample of size `n ≠ 0` drawn from the product of
`P` and an inverse temperature `β > 0`, the mean over samples of the risk of the Gibbs posterior
exceeds the risk of every posterior `ρ` of finite relative entropy to `π` by at most
`β / (8n) + KL(ρ‖π) / β`. The risk of the Gibbs posterior is measurable in the sample
(`TauCeti.PACBayes.measurable_integral_gibbsPosterior`), so the left side is a genuine mean. -/
theorem integral_risk_gibbsPosterior_le (P : Measure Z) [IsProbabilityMeasure P] (π : Measure Θ)
    [IsProbabilityMeasure π] (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (hβ : 0 < β) {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hρ : klDiv ρ π ≠ ∞) :
    ∫ S, ∫ θ, risk P ℓ θ ∂(gibbsPosterior ℓ π β S) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      ∫ θ, risk P ℓ θ ∂ρ + β / (8 * n) + (klDiv ρ π).toReal / β := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  set c := β ^ 2 / (8 * n) with hc
  set K := (klDiv ρ π).toReal
  set F := fun S : Fin n → Z ↦ ∫ θ, exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ∂π
  have hnorm := norm_le_one_of_mem_Icc hb
  -- the three functions of the sample are bounded and measurable, hence integrable
  have hGint : Integrable (fun S ↦ ∫ θ, risk P ℓ θ ∂(gibbsPosterior ℓ π β S)) μ := by
    refine .of_bound (measurable_integral_gibbsPosterior hℓ β
      (measurable_risk hℓ)).aestronglyMeasurable 1 (ae_of_all _ fun S ↦ ?_)
    have := isProbabilityMeasure_gibbsPosterior (π := π) hℓ hb β S
    have hR (θ : Θ) : ‖risk P ℓ θ‖ ≤ 1 := by
      have := risk_mem_Icc (P := P) (ae_of_all _ (hb θ))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [this.1], this.2⟩
    simpa using norm_integral_le_of_norm_le_const (μ := gibbsPosterior ℓ π β S) (ae_of_all _ hR)
  have hrint : Integrable (fun S ↦ ∫ θ, empiricalRisk ℓ S θ ∂ρ) μ :=
    .of_bound ((measurable_empiricalRisk hℓ).stronglyMeasurable.integral_prod_left
      (μ := ρ)).aestronglyMeasurable 1 (ae_of_all _ fun S ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := ρ)
          (ae_of_all _ fun θ ↦ norm_empiricalRisk_le hn (hnorm θ) S))
  have hFint : Integrable F μ :=
    (integrable_exp_mul_risk_sub_empiricalRisk_prod hℓ hb β).integral_prod_left
  have hrest : Integrable (fun S ↦ (K + c - 1 + F S / exp c) / β) μ :=
    ((integrable_const _).add (hFint.div_const _)).div_const _
  -- average the bound on each sample; Hoeffding's bound controls the mean exponential moment
  calc _ ≤ ∫ S, (∫ θ, empiricalRisk ℓ S θ ∂ρ + (K + c - 1 + F S / exp c) / β) ∂μ :=
        integral_mono hGint (hrint.add hrest) fun S ↦
          integral_risk_gibbsPosterior_le_add_div P hℓ hb hβ S hρ c
    _ = ∫ θ, risk P ℓ θ ∂ρ + (K + c - 1 + (∫ S, F S ∂μ) / exp c) / β := by
        rw [integral_add hrint hrest, integral_div,
          integral_add (integrable_const _) (hFint.div_const _), integral_const, integral_div,
          integral_integral_empiricalRisk hn hℓ hnorm]
        simp
    _ ≤ ∫ θ, risk P ℓ θ ∂ρ + (K + c - 1 + exp c / exp c) / β := by
        gcongr
        exact integral_integral_exp_mul_risk_sub_empiricalRisk_le hn hℓ hb β
    _ = _ := by
        rw [div_self (Real.exp_pos c).ne', hc]
        field_simp
        ring

end TauCeti.PACBayes
