/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Statistics.PACBayes.Catoni
import TauCeti.InformationTheory.KullbackLeibler.Tilted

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

## References

* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, Definition 2.1 and Corollary 2.3, and
  Theorem 4.2 with its proof.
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
  refine .of_bound ?_ (exp |β|) (ae_of_all _ fun θ ↦ ?_)
  · exact ((measurable_empiricalRisk hℓ).comp measurable_prodMk_right).const_mul β |>.neg.exp
      |>.aestronglyMeasurable
  · have h0 := empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S
    have h1 := empiricalRisk_le_one (fun z ↦ (hb θ z).2) S
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, neg_le]
    calc -|β| ≤ -|β| * empiricalRisk ℓ S θ := by nlinarith [abs_nonneg β]
      _ ≤ β * empiricalRisk ℓ S θ := by nlinarith [neg_abs_le β]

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

end TauCeti.PACBayes
