/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Conditional

/-!
# Fairness criteria and impossibility theorems

Let `S : Ω → β` be a score, `A : Ω → α` a group attribute, and `Y : Ω → Bool` a binary outcome on a
standard Borel space `(Ω, μ)`. The three canonical observational fairness criteria (Barocas, Hardt
and Narayanan, Chapter 3) are expressed directly via Mathlib's independence and conditional
independence:

* **Independence** (demographic parity): `IndepFun S A μ`.
* **Separation** (equalized odds): `S ⟂ᵢ[Y, hY; μ] A`.
* **Sufficiency**: `Y ⟂ᵢ[S, hS; μ] A`.

For a binary outcome, sufficiency is equivalent to `P(Y = true | S, A) = P(Y = true | S)` almost
surely (`TauCeti.sufficiency_iff_condExp_prod_ae_eq`), so calibration within groups implies
sufficiency (`TauCeti.sufficiency_of_calibrated_within_groups`), and recalibrating a sufficient
score makes it calibrated within groups (`TauCeti.condExp_recalibration_eq_of_sufficiency`).
Under generic dependence assumptions, the criteria are pairwise incompatible:
independence and sufficiency force `IndepFun A Y μ` (`TauCeti.indepFun_of_indepFun_of_sufficiency`);
independence and separation force `IndepFun A Y μ ∨ IndepFun S Y μ`
(`TauCeti.indepFun_or_indepFun_of_indepFun_of_separation`); and separation and sufficiency (or
calibration within groups) under dependent `(A, Y)` force `Y =ᵐ[μ] g ∘ S` for a measurable `g`
(`TauCeti.exists_ae_eq_comp_of_separation_of_sufficiency`,
`TauCeti.exists_ae_eq_comp_of_calibrated_of_separation`).

## Main results

* `TauCeti.indepFun_bool_iff_mul_eq`, `TauCeti.indepFun_bool_iff_baseRate_eq`
* `TauCeti.sufficiency_iff_condExp_prod_ae_eq`, `TauCeti.sufficiency_of_calibrated_within_groups`,
  `TauCeti.condExp_recalibration_eq_of_sufficiency`
* `TauCeti.indepFun_of_indepFun_of_sufficiency`,
  `TauCeti.indepFun_or_indepFun_of_indepFun_of_separation`, `TauCeti.fairness_criteria`
* `TauCeti.exists_ae_eq_comp_of_separation_of_sufficiency`,
  `TauCeti.exists_ae_eq_comp_of_separation_of_sufficiency_of_baseRate_ne`,
  `TauCeti.exists_ae_eq_comp_of_calibrated_of_separation`

## References

* S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and
  Opportunities*, MIT Press, 2023, Chapter 3, Definitions 1–3 and Propositions 1–4, pp. 55–66.
* A. Chouldechova, *Fair prediction with disparate impact: A study of bias in recidivism
  prediction instruments*, Big Data 5 (2017), 153–163.
* J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent trade-offs in the fair determination of
  risk scores*, ITCS 2017.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open MeasurableSpace (comap)
open scoped ENNReal

namespace TauCeti

/-! ### Auxiliary lemmas on Boolean events and indicators -/

private theorem subset_bool_cases (s : Set Bool) :
    s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = univ := by
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · exact .inr (.inr (.inr (by ext b; cases b <;> simp [hf, ht])))
  · exact .inr (.inl (by ext b; cases b <;> simp [hf, ht]))
  · exact .inr (.inr (.inl (by ext b; cases b <;> simp [hf, ht])))
  · exact .inl (by ext b; cases b <;> simp [hf, ht])

private theorem boolIndicator_eq_indicator {Ω : Type*} (Y : Ω → Bool) :
    (fun ω ↦ if Y ω then (1 : ℝ) else 0) = (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) :=
  funext fun ω ↦ by simp [Set.indicator]

private theorem aemeasurable_of_aemeasurable_boolIndicator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Bool} (h : AEMeasurable (fun ω ↦ if Y ω then (1 : ℝ) else 0) μ) :
    AEMeasurable Y μ := by
  have hg : Measurable fun r : ℝ ↦ decide ((1 : ℝ) / 2 ≤ r) :=
    measurable_to_bool (by convert measurableSet_Ici (a := (1 : ℝ) / 2); ext r; simp)
  refine (hg.comp_aemeasurable h).congr (ae_of_all _ fun ω ↦ ?_)
  cases hY : Y ω <;> norm_num [hY]

private theorem preimage_singleton_false {Ω : Type*} (Z : Ω → Bool) :
    Z ⁻¹' {false} = (Z ⁻¹' {true})ᶜ := by
  ext ω
  cases Z ω <;> simp

private theorem measureReal_eq_add_bool {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Z : Ω → Bool} (hZ : AEMeasurable Z μ) (E : Set Ω) :
    μ.real E = μ.real (E ∩ Z ⁻¹' {false}) + μ.real (E ∩ Z ⁻¹' {true}) := by
  rw [preimage_singleton_false, ← Set.sdiff_eq, add_comm]
  exact (measureReal_inter_add_sdiff₀
    (hZ.nullMeasurableSet_preimage (measurableSet_singleton _))).symm

private theorem indepFun_bool_right_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {X : Ω → α} {Y : Ω → Bool}
    (hY : AEMeasurable Y μ) :
    IndepFun X Y μ ↔ ∀ s : Set α, MeasurableSet s →
      μ.real (X ⁻¹' s ∩ Y ⁻¹' {true}) = μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' {true}) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [indepFun_iff_measure_inter_preimage_eq_mul]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  refine ⟨fun h s hs ↦ ?_, fun h s t hs _ ↦ ?_⟩
  · simpa [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (h s {true} hs (measurableSet_singleton true))
  · rcases subset_bool_cases t with rfl | rfl | rfl | rfl
    · simp
    · have hreal : μ.real (X ⁻¹' s ∩ Y ⁻¹' {false}) =
          μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' {false}) := by
        have h1 := measureReal_eq_add_bool μ hY (X ⁻¹' s)
        have h2 : μ.real (Y ⁻¹' {false}) = 1 - μ.real (Y ⁻¹' {true}) := by
          have := measureReal_eq_add_bool μ hY univ
          simp only [univ_inter, probReal_univ] at this
          linarith
        rw [h2, mul_sub, mul_one, ← h s hs]
        linarith
      rw [← ofReal_measureReal, hreal, ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal]
    · rw [← ofReal_measureReal, h s hs, ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal]
    · simp only [preimage_univ, inter_univ, measure_univ, mul_one]

private theorem mul_eq_iff_baseRate_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A Y : Ω → Bool} (hY : AEMeasurable Y μ)
    (hApos : ∀ a, 0 < μ {ω | A ω = a}) :
    (μ.real {ω | A ω = false ∧ Y ω = true} * μ.real {ω | A ω = true ∧ Y ω = false} =
        μ.real {ω | A ω = true ∧ Y ω = true} * μ.real {ω | A ω = false ∧ Y ω = false}) ↔
      μ.real {ω | Y ω = true ∧ A ω = false} / μ.real {ω | A ω = false} =
        μ.real {ω | Y ω = true ∧ A ω = true} / μ.real {ω | A ω = true} := by
  have hpos (a : Bool) : 0 < μ.real {ω | A ω = a} :=
    ENNReal.toReal_pos (hApos a).ne' (measure_ne_top _ _)
  have ha (a : Bool) : μ.real {ω | A ω = a} =
      μ.real {ω | A ω = a ∧ Y ω = false} + μ.real {ω | A ω = a ∧ Y ω = true} :=
    measureReal_eq_add_bool μ hY (A ⁻¹' {a})
  have hswap (a : Bool) : {ω | Y ω = true ∧ A ω = a} = {ω | A ω = a ∧ Y ω = true} := by
    ext ω
    exact and_comm
  rw [hswap false, hswap true, div_eq_div_iff (hpos false).ne' (hpos true).ne', ha false, ha true]
  constructor <;> intro h <;> linarith

/-! ### Independence of two binary random variables and group base rates -/

/-- Under a zero or probability measure, two almost everywhere measurable Boolean random variables
`A` and `Y` are independent if and only if the `2 × 2` cross-product defect of their cell
probabilities vanishes. -/
theorem indepFun_bool_iff_mul_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {A Y : Ω → Bool} (hA : AEMeasurable A μ)
    (hY : AEMeasurable Y μ) :
    IndepFun A Y μ ↔
      μ.real {ω | A ω = false ∧ Y ω = true} * μ.real {ω | A ω = true ∧ Y ω = false} =
        μ.real {ω | A ω = true ∧ Y ω = true} * μ.real {ω | A ω = false ∧ Y ω = false} := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [indepFun_iff_measure_inter_preimage_eq_mul]
  have hcell (a y : Bool) : A ⁻¹' {a} ∩ Y ⁻¹' {y} = {ω | A ω = a ∧ Y ω = y} := rfl
  have hswap (a y : Bool) : Y ⁻¹' {y} ∩ A ⁻¹' {a} = {ω | A ω = a ∧ Y ω = y} := by
    ext ω
    simp [and_comm]
  have ha0 := measureReal_eq_add_bool μ hY (A ⁻¹' {false})
  have ha1 := measureReal_eq_add_bool μ hY (A ⁻¹' {true})
  have hy1 := measureReal_eq_add_bool μ hA (Y ⁻¹' {true})
  have htot := measureReal_eq_add_bool μ hA univ
  simp only [univ_inter, probReal_univ, hcell, hswap] at ha0 ha1 hy1 htot
  set a := μ.real {ω | A ω = false ∧ Y ω = false}; set b := μ.real {ω | A ω = false ∧ Y ω = true}
  set c := μ.real {ω | A ω = true ∧ Y ω = false}; set d := μ.real {ω | A ω = true ∧ Y ω = true}
  have hsum : a + b + c + d = 1 := by linarith
  rw [indepFun_bool_right_iff hY]
  refine ⟨fun h ↦ ?_, fun h s _ ↦ ?_⟩
  · have hf := h {false} (measurableSet_singleton false)
    rw [hcell, ha0, hy1] at hf
    have : b * c - d * a = b * (a + b + c + d) - (a + b) * (b + d) := by ring
    rw [hsum, mul_one, ← hf] at this
    linarith
  · rcases subset_bool_cases s with rfl | rfl | rfl | rfl
    · simp
    · rw [hcell, ha0, hy1]
      have : b - (a + b) * (b + d) = (b * c - d * a) + b * (1 - (a + b + c + d)) := by ring
      rw [hsum] at this
      linarith
    · rw [hcell, ha1, hy1]
      have : d - (c + d) * (b + d) = -(b * c - d * a) + d * (1 - (a + b + c + d)) := by ring
      rw [hsum] at this
      linarith
    · simp only [preimage_univ, univ_inter, probReal_univ, one_mul]

/-- Under a zero or probability measure where both binary groups have positive probability, two
almost everywhere measurable Boolean random variables `A` and `Y` are independent if and only if
the group base rates `P(Y = true | A = false)` and `P(Y = true | A = true)` are equal. -/
theorem indepFun_bool_iff_baseRate_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {A Y : Ω → Bool} (hA : AEMeasurable A μ)
    (hY : AEMeasurable Y μ) (hApos : ∀ a, 0 < μ {ω | A ω = a}) :
    IndepFun A Y μ ↔
      μ.real {ω | Y ω = true ∧ A ω = false} / μ.real {ω | A ω = false} =
        μ.real {ω | Y ω = true ∧ A ω = true} / μ.real {ω | A ω = true} :=
  (indepFun_bool_iff_mul_eq hA hY).trans (mul_eq_iff_baseRate_eq μ hY hApos)

/-! ### Sufficiency and calibration within groups -/

section Sufficiency

variable {Ω α β : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
  {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}

/-- For a binary outcome `Y`, sufficiency `Y ⟂ᵢ[S, hS; μ] A` is equivalent to the conditional
expectation identity `P(Y = true | S, A) = P(Y = true | S)` almost surely. -/
theorem sufficiency_iff_condExp_prod_ae_eq (hS : Measurable S) (hA : Measurable A)
    (hY : AEMeasurable Y μ) :
    Y ⟂ᵢ[S, hS; μ] A ↔
      μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ]
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] := by
  have hYmk : (fun ω ↦ if Y ω then (1 : ℝ) else 0) =ᵐ[μ]
      fun ω ↦ if hY.mk Y ω then (1 : ℝ) else 0 := hY.ae_eq_mk.mono fun ω h ↦ by simp [h]
  suffices h : ∀ {Z : Ω → Bool}, Measurable Z →
      (Z ⟂ᵢ[S, hS; μ] A ↔
        μ[fun ω ↦ if Z ω then (1 : ℝ) else 0 | comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ]
          μ[fun ω ↦ if Z ω then (1 : ℝ) else 0 | comap S inferInstance]) by
    refine ⟨fun hsuf ↦ (condExp_congr_ae hYmk).trans <|
        ((h hY.measurable_mk).1 (hsuf.congr hY.ae_eq_mk .rfl)).trans (condExp_congr_ae hYmk).symm,
      fun hdrop ↦ ((h hY.measurable_mk).2 ((condExp_congr_ae hYmk).symm.trans <|
        hdrop.trans (condExp_congr_ae hYmk))).congr hY.ae_eq_mk.symm .rfl⟩
  intro Z hZ
  have hprod : comap (fun ω ↦ (S ω, A ω)) inferInstance =
      comap S inferInstance ⊔ comap A inferInstance := MeasurableSpace.comap_prodMk S A
  rw [boolIndicator_eq_indicator, hprod, condIndepFun_iff_condIndep]
  refine ⟨fun hsuf ↦ ?_, fun hdrop ↦ ?_⟩
  · rw [sup_comm]
    exact Probability.condExp_indicator_sup_eq_of_condIndep hA.comap_le hS.comap_le hZ.comap_le
      hsuf.symm ⟨{true}, measurableSet_singleton true, rfl⟩
  · refine (Probability.condIndep_of_indicator_condExp_eq hA.comap_le hS.comap_le hZ.comap_le
      ?_).symm
    rintro _ ⟨U, -, rfl⟩
    rw [sup_comm]
    rcases subset_bool_cases U with rfl | rfl | rfl | rfl
    · simp
    · rw [preimage_singleton_false]
      have h1 := condExp_indicator_one_add_compl (μ := μ) (sup_le hS.comap_le hA.comap_le)
        (hZ (measurableSet_singleton true)).nullMeasurableSet
      have h2 := condExp_indicator_one_add_compl (μ := μ) hS.comap_le
        (hZ (measurableSet_singleton true)).nullMeasurableSet
      filter_upwards [h1, h2, hdrop] with ω h1 h2 h3
      change μ[(Z ⁻¹' {true}).indicator (1 : Ω → ℝ) | _] ω =
        μ[(Z ⁻¹' {true}).indicator (1 : Ω → ℝ) | _] ω at h3
      change μ[(Z ⁻¹' {true})ᶜ.indicator (1 : Ω → ℝ) | _] ω =
        μ[(Z ⁻¹' {true})ᶜ.indicator (1 : Ω → ℝ) | _] ω
      linarith
    · exact hdrop
    · rw [preimage_univ, Set.indicator_univ, condExp_const (sup_le hS.comap_le hA.comap_le),
        condExp_const hS.comap_le]

/-- If `P(Y = true | S, A)` agrees almost surely with `ℓ ∘ S` for a `μ.map S`-almost everywhere
measurable function `ℓ : β → ℝ`, then `S` is sufficient for `Y` with respect to `A`. -/
theorem sufficiency_of_condExp_prod_ae_eq_comp (hS : Measurable S) (hA : Measurable A)
    (hY : AEMeasurable Y μ) {ℓ : β → ℝ} (hℓ : AEMeasurable ℓ (μ.map S))
    (hcal : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] ℓ ∘ S) :
    Y ⟂ᵢ[S, hS; μ] A := by
  rw [sufficiency_iff_condExp_prod_ae_eq hS hA hY]
  have hcal' := hcal.trans (ae_of_ae_map hS.aemeasurable hℓ.ae_eq_mk)
  have hle : comap S inferInstance ≤ comap (fun ω ↦ (S ω, A ω)) inferInstance :=
    (MeasurableSpace.comap_prodMk S A).symm ▸ le_sup_left
  exact hcal'.trans (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_condExp_ae_eq hle
    (hS.prodMk hA).comap_le
    (hℓ.measurable_mk.stronglyMeasurable.comp_measurable (comap_measurable S)) hcal').symm

/-- A real score calibrated within groups (`P(Y = true | S, A) = S` almost surely) satisfies
sufficiency. -/
theorem sufficiency_of_calibrated_within_groups {S : Ω → ℝ} (hS : Measurable S) (hA : Measurable A)
    (hY : AEMeasurable Y μ)
    (hcal : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] S) :
    Y ⟂ᵢ[S, hS; μ] A :=
  sufficiency_of_condExp_prod_ae_eq_comp hS hA hY measurable_id.aemeasurable hcal

/-- **Recalibration of a sufficient score** (Barocas–Hardt–Narayanan, Proposition 1): if `S` is
sufficient and `ℓ ∘ S` is a version of `P(Y = true | S)`, then `ℓ ∘ S` is calibrated within groups,
that is `P(Y = true | ℓ(S), A) = ℓ(S)` almost surely. -/
theorem condExp_recalibration_eq_of_sufficiency (hS : Measurable S) (hA : Measurable A)
    (hsuf : Y ⟂ᵢ[S, hS; μ] A) {ℓ : β → ℝ} (hℓ : Measurable ℓ)
    (hce : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] =ᵐ[μ] ℓ ∘ S) :
    μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance] =ᵐ[μ] ℓ ∘ S := by
  by_cases hY : AEMeasurable Y μ
  · have hprod := ((sufficiency_iff_condExp_prod_ae_eq hS hA hY).1 hsuf).trans hce
    have hle : comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance ≤
        comap (fun ω ↦ (S ω, A ω)) inferInstance := by
      have h1 : comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance =
          comap (ℓ ∘ S) inferInstance ⊔ comap A inferInstance :=
        MeasurableSpace.comap_prodMk (ℓ ∘ S) A
      have h2 : comap (fun ω ↦ (S ω, A ω)) inferInstance =
          comap S inferInstance ⊔ comap A inferInstance := MeasurableSpace.comap_prodMk S A
      rw [h1, h2]
      refine sup_le_sup_right ?_ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hℓ.comap_le
    exact TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_condExp_ae_eq hle (hS.prodMk hA).comap_le
      (measurable_fst.stronglyMeasurable.comp_measurable (comap_measurable _)) hprod
  · have hnot : ¬ Integrable (fun ω ↦ if Y ω then (1 : ℝ) else 0) μ :=
      fun hint ↦ hY (aemeasurable_of_aemeasurable_boolIndicator hint.aemeasurable)
    rw [condExp_of_not_integrable hnot] at hce ⊢
    exact hce

end Sufficiency

/-! ### Independence versus sufficiency and separation -/

/-- **Independence and sufficiency** (Barocas–Hardt–Narayanan, Proposition 2): if `S` and `A` are
independent and `Y` is conditionally independent of `A` given `S`, then `A` and `Y` are
independent. This holds for arbitrary measurable spaces `α`, `β`, `γ`. -/
theorem indepFun_of_indepFun_of_sufficiency {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → γ}
    (hS : Measurable S) (hA : AEMeasurable A μ) (hY : AEMeasurable Y μ)
    (hind : IndepFun S A μ) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    IndepFun A Y μ := by
  suffices h : ∀ {A' : Ω → α} {Y' : Ω → γ}, Measurable A' → Measurable Y' →
      IndepFun S A' μ → Y' ⟂ᵢ[S, hS; μ] A' → IndepFun A' Y' μ from
    (h hA.measurable_mk hY.measurable_mk (hind.congr .rfl hA.ae_eq_mk)
      (hsuf.congr hY.ae_eq_mk hA.ae_eq_mk)).congr hA.ae_eq_mk.symm hY.ae_eq_mk.symm
  intro A' Y' hA' hY' hind' hsuf'
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hU hV
  have hreal : μ.real (A' ⁻¹' U ∩ Y' ⁻¹' V) = μ.real (A' ⁻¹' U) * μ.real (Y' ⁻¹' V) := by
    have hsplit := (condIndepFun_iff_condExp_inter_preimage_eq_mul hY' hA').1 hsuf' V U hV hU
    have hconst : μ[(A' ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] =ᵐ[μ]
        fun _ ↦ ∫ ω, (A' ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
      condExp_indep_eq hA'.comap_le hS.comap_le
        (stronglyMeasurable_const.indicator ⟨U, hU, rfl⟩) hind'.symm
    calc μ.real (A' ⁻¹' U ∩ Y' ⁻¹' V)
        = ∫ ω, (Y' ⁻¹' V ∩ A' ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            rw [Set.inter_comm, ← Pi.one_def, integral_indicator_one ((hY' hV).inter (hA' hU))]
      _ = ∫ ω, μ[(Y' ⁻¹' V ∩ A' ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) |
            comap S inferInstance] ω ∂μ := (integral_condExp hS.comap_le).symm
      _ = ∫ ω, μ[(Y' ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] ω *
            μ.real (A' ⁻¹' U) ∂μ := integral_congr_ae <| by
            filter_upwards [hsplit, hconst] with ω h1 h2
            rw [h1, h2, ← Pi.one_def, integral_indicator_one (hA' hU)]
      _ = μ.real (A' ⁻¹' U) * μ.real (Y' ⁻¹' V) := by
          rw [integral_mul_const, integral_condExp hS.comap_le, ← Pi.one_def,
            integral_indicator_one (hY' hV), mul_comm]
  rw [← ofReal_measureReal, hreal, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal]

private theorem condExpKernel_comap_bool_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → Bool}
    (hY : Measurable Y) :
    condExpKernel μ (comap Y inferInstance) =ᵐ[μ.trim hY.comap_le]
      (Kernel.ofFunOfCountable fun y ↦ μ[|Y ⁻¹' {y}]).comap Y (comap_measurable Y) := by
  let κ : @Kernel Ω Ω (comap Y inferInstance) mΩ :=
    (Kernel.ofFunOfCountable fun y ↦ μ[|Y ⁻¹' {y}]).comap Y (comap_measurable Y)
  have hκ_fin : IsFiniteKernel κ :=
    ⟨1, ENNReal.one_lt_top, fun ω ↦ by
      change μ[|Y ⁻¹' {Y ω}] univ ≤ 1
      by_cases h0 : μ (Y ⁻¹' {Y ω}) = 0
      · simp [ProbabilityTheory.cond, h0]
      · rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  refine Kernel.ae_eq_of_compProd_eq ?_
  rw [compProd_trim_condExpKernel hY.comap_le]
  let : MeasurableSpace (Ω × Ω) := (comap Y inferInstance).prod mΩ
  refine Measure.ext_prod (mα := comap Y inferInstance) (mβ := mΩ) fun {s t} hs ht ↦ ?_
  have hdiag : (@Measure.map Ω (Ω × Ω) mΩ ((comap Y inferInstance).prod mΩ) Function.diag μ)
      (s ×ˢ t) = μ (s ∩ t) :=
    Measure.map_apply (mβ := (comap Y inferInstance).prod mΩ) (f := Function.diag)
      ((measurable_id'' hY.comap_le).prodMk measurable_id) (hs.prod ht)
  rw [hdiag, Measure.compProd_apply_prod hs ht]
  have hfiber (y : Bool) : ∫⁻ ω in Y ⁻¹' {y}, κ ω t ∂(μ.trim hY.comap_le) = μ (Y ⁻¹' {y} ∩ t) := by
    rw [setLIntegral_congr_fun (m := comap Y inferInstance) (s := Y ⁻¹' {y})
        ⟨{y}, measurableSet_singleton y, rfl⟩ fun ω hω ↦ by
          change μ[|Y ⁻¹' {Y ω}] t = μ[|Y ⁻¹' {y}] t; rw [mem_singleton_iff.1 hω],
      setLIntegral_const, trim_measurableSet_eq hY.comap_le ⟨{y}, measurableSet_singleton y, rfl⟩]
    by_cases h0 : μ (Y ⁻¹' {y}) = 0
    · rw [h0, mul_zero, measure_mono_null Set.inter_subset_left h0]
    · rw [cond_apply (hY (measurableSet_singleton y)), mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  obtain ⟨U, -, rfl⟩ := hs
  rcases subset_bool_cases U with rfl | rfl | rfl | rfl
  · simp
  · exact (hfiber false).symm
  · exact (hfiber true).symm
  · have hunion : (univ : Set Ω) = Y ⁻¹' {false} ∪ Y ⁻¹' {true} :=
      preimage_singleton_false Y ▸ (compl_union_self _).symm
    have hdisj : Disjoint (Y ⁻¹' {false}) (Y ⁻¹' {true}) :=
      preimage_singleton_false Y ▸ disjoint_compl_left
    rw [preimage_univ, univ_inter, hunion,
      lintegral_union (m := comap Y inferInstance) ⟨{true}, measurableSet_singleton _, rfl⟩ hdisj,
      hfiber false, hfiber true, ← measure_union (hdisj.mono inter_subset_left inter_subset_left)
        ((hY (measurableSet_singleton true)).inter ht),
      ← union_inter_distrib_right, ← hunion, univ_inter]

private theorem measureReal_inter_inter_eq_of_separation {Ω α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}
    (hY : Measurable Y) (hsep : S ⟂ᵢ[Y, hY; μ] A)
    {U : Set β} (hU : MeasurableSet U) {V : Set α} (hV : MeasurableSet V) (y : Bool) :
    μ.real (Y ⁻¹' {y}) * μ.real (S ⁻¹' U ∩ A ⁻¹' V ∩ Y ⁻¹' {y}) =
      μ.real (S ⁻¹' U ∩ Y ⁻¹' {y}) * μ.real (A ⁻¹' V ∩ Y ⁻¹' {y}) := by
  by_cases hy : μ (Y ⁻¹' {y}) = 0
  · simp [Measure.real, hy, measure_mono_null Set.inter_subset_right hy]
  · have hcond := condExpKernel_comap_bool_ae_eq (μ := μ) hY
    have htrim : (μ.trim hY.comap_le) (Y ⁻¹' {y}) ≠ 0 := by
      rwa [trim_measurableSet_eq hY.comap_le ⟨{y}, measurableSet_singleton y, rfl⟩]
    have hmeas := Kernel.indepFun_iff_measure_inter_preimage_eq_mul.1 hsep U V hU hV
    have hex : ∃ ω ∈ Y ⁻¹' {y},
        μ[|Y ⁻¹' {y}] (S ⁻¹' U ∩ A ⁻¹' V) =
          μ[|Y ⁻¹' {y}] (S ⁻¹' U) * μ[|Y ⁻¹' {y}] (A ⁻¹' V) := by
      by_contra! hall
      refine htrim (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 (hcond.and hmeas)))
      rintro ⟨hc, hm⟩
      have hκ : condExpKernel μ (comap Y inferInstance) ω = μ[|Y ⁻¹' {y}] := by
        have hy' : Y ω = y := mem_singleton_iff.1 hω
        exact hc.trans (by change μ[|Y ⁻¹' {Y ω}] = μ[|Y ⁻¹' {y}]; rw [hy'])
      rw [hκ] at hm
      exact hall ω hω hm
    obtain ⟨_, _, heq⟩ := hex
    have happly (E : Set Ω) :
        (μ[|Y ⁻¹' {y}] E).toReal = (μ.real (Y ⁻¹' {y}))⁻¹ * μ.real (E ∩ Y ⁻¹' {y}) := by
      rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
        Measure.restrict_apply' (hY (measurableSet_singleton y)),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, happly, happly, happly] at hreal
    have hpos : μ.real (Y ⁻¹' {y}) ≠ 0 := (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
    field_simp [hpos] at hreal
    linarith

private theorem sep_indep_algebra {q0 q1 u0 u1 v0 v1 w0 w1 : ℝ} (hq : q0 + q1 = 1)
    (hind : w0 + w1 = (u0 + u1) * (v0 + v1)) (h0 : q0 * w0 = u0 * v0) (h1 : q1 * w1 = u1 * v1) :
    (u1 * q0 - u0 * q1) * (v1 * q0 - v0 * q1) = 0 := by
  have key : (u1 * q0 - u0 * q1) * (v1 * q0 - v0 * q1) =
      q0 * (u1 * v1) + q1 * (u0 * v0) - q0 * q1 * ((u0 + u1) * (v0 + v1)) +
        (q0 + q1 - 1) * (q0 * u1 * v1 + q1 * u0 * v0) := by ring
  rw [key, ← h0, ← h1, ← hind, hq]
  ring

/-- **Independence and separation** (Barocas–Hardt–Narayanan, Proposition 3): for a binary outcome
`Y`, if `S` and `A` are independent and conditionally independent given `Y`, then either `A` is
independent of `Y` or `S` is independent of `Y`. Neither `S` nor `A` needs to be measurable. -/
theorem indepFun_or_indepFun_of_indepFun_of_separation {Ω α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}
    (hY : Measurable Y) (hind : IndepFun S A μ) (hsep : S ⟂ᵢ[Y, hY; μ] A) :
    IndepFun A Y μ ∨ IndepFun S Y μ := by
  have := hind.isZeroOrProbabilityMeasure
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact .inl (by rw [indepFun_iff_measure_inter_preimage_eq_mul]; simp)
  have hq : μ.real (Y ⁻¹' {false}) + μ.real (Y ⁻¹' {true}) = 1 := by
    have := measureReal_eq_add_bool μ hY.aemeasurable univ
    simpa [probReal_univ] using this.symm
  by_contra hnot
  push Not at hnot
  obtain ⟨hAY, hSY⟩ := hnot
  rw [indepFun_bool_right_iff hY.aemeasurable] at hAY hSY
  push Not at hAY hSY
  obtain ⟨V, hV, hVne⟩ := hAY
  obtain ⟨U, hU, hUne⟩ := hSY
  have hUadd := measureReal_eq_add_bool μ hY.aemeasurable (S ⁻¹' U)
  have hVadd := measureReal_eq_add_bool μ hY.aemeasurable (A ⁻¹' V)
  have hUVadd := measureReal_eq_add_bool μ hY.aemeasurable (S ⁻¹' U ∩ A ⁻¹' V)
  have hUVind : μ.real (S ⁻¹' U ∩ A ⁻¹' V) = μ.real (S ⁻¹' U) * μ.real (A ⁻¹' V) := by
    simpa [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal ((indepFun_iff_measure_inter_preimage_eq_mul.1 hind) U V hU hV)
  have hdef (E : Set Ω) (hne : μ.real (E ∩ Y ⁻¹' {true}) ≠ μ.real E * μ.real (Y ⁻¹' {true})) :
      μ.real (E ∩ Y ⁻¹' {true}) * μ.real (Y ⁻¹' {false}) -
        μ.real (E ∩ Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) ≠ 0 := fun heq ↦ hne (by
    rw [measureReal_eq_add_bool μ hY.aemeasurable E]
    rw [show μ.real (Y ⁻¹' {false}) = 1 - μ.real (Y ⁻¹' {true}) by linarith] at heq
    linarith)
  exact mul_ne_zero (hdef _ hUne) (hdef _ hVne)
    (sep_indep_algebra hq (by rw [← hUVadd, hUVind, hUadd, hVadd])
      (measureReal_inter_inter_eq_of_separation hY hsep hU hV false)
      (measureReal_inter_inter_eq_of_separation hY hsep hU hV true))

/-- **Independence against the conditional criteria** (Barocas–Hardt–Narayanan, Propositions 1–3):
if `A` and `Y` are dependent, independence and sufficiency cannot both hold, nor (when `S` and `Y`
are also dependent) independence and separation; and a sufficient score recalibrated by
`ℓ(s) = P(Y = true | S = s)` is calibrated within groups. -/
theorem fairness_criteria {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y) :
    (¬ IndepFun A Y μ → ¬ (IndepFun S A μ ∧ Y ⟂ᵢ[S, hS; μ] A)) ∧
      (¬ IndepFun A Y μ → ¬ IndepFun S Y μ → ¬ (IndepFun S A μ ∧ S ⟂ᵢ[Y, hY; μ] A)) ∧
      (Y ⟂ᵢ[S, hS; μ] A → ∀ ℓ : β → ℝ, Measurable ℓ →
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] =ᵐ[μ] ℓ ∘ S →
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
            comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance] =ᵐ[μ] ℓ ∘ S) := by
  refine ⟨fun hAY ⟨hind, hsuf⟩ ↦ hAY
      (indepFun_of_indepFun_of_sufficiency hS hA.aemeasurable hY.aemeasurable hind hsuf),
    fun hAY hSY ⟨hind, hsep⟩ ↦ ?_,
    fun hsuf _ hℓ hce ↦ condExp_recalibration_eq_of_sufficiency hS hA hsuf hℓ hce⟩
  exact (indepFun_or_indepFun_of_indepFun_of_separation hY hind hsep).elim hAY hSY

/-! ### Separation and sufficiency force the score to determine the outcome -/

section SeparationSufficiency

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
  {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → β} {A Y : Ω → Bool}

private theorem mul_setIntegral_eq_of_separation [StandardBorelSpace Ω]
    (hS : AEMeasurable S μ) (hY : Measurable Y)
    (hsep : S ⟂ᵢ[Y, hY; μ] A) {η : β → ℝ} (hη : StronglyMeasurable η) (a y : Bool) :
    μ.real (Y ⁻¹' {y}) * ∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {y}, η (S ω) ∂μ =
      μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {y}) * ∫ ω in Y ⁻¹' {y}, η (S ω) ∂μ := by
  have hmeas : μ (Y ⁻¹' {y}) • ((μ.restrict (A ⁻¹' {a} ∩ Y ⁻¹' {y})).map S) =
      μ (A ⁻¹' {a} ∩ Y ⁻¹' {y}) • ((μ.restrict (Y ⁻¹' {y})).map S) := by
    ext U hU
    simp only [smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hS.restrict hU,
      Measure.restrict_apply₀ (hS.restrict.nullMeasurableSet_preimage hU)]
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← measureReal_def, ← measureReal_def, ← Set.inter_assoc,
      measureReal_inter_inter_eq_of_separation hY hsep hU (measurableSet_singleton a) y,
      mul_comm]
  have hint := congrArg (fun ν : Measure β ↦ ∫ s, η s ∂ν) hmeas
  simp only [integral_smul_measure, smul_eq_mul, ← measureReal_def] at hint
  rwa [integral_map hS.restrict hη.aestronglyMeasurable,
    integral_map hS.restrict hη.aestronglyMeasurable] at hint

private theorem setIntegral_group_eq_of_sufficiency [StandardBorelSpace Ω]
    (hS : Measurable S) (hA : AEMeasurable A μ) (hY : AEMeasurable Y μ)
    (hsuf : Y ⟂ᵢ[S, hS; μ] A) (a : Bool) :
    ∫ ω in A ⁻¹' {a},
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω ∂μ =
      μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) := by
  let A' := hA.mk A
  have hA' : Measurable A' := hA.measurable_mk
  have hprod := (sufficiency_iff_condExp_prod_ae_eq hS hA' hY).1 (hsuf.congr .rfl hA.ae_eq_mk)
  have hA_meas : MeasurableSet[comap (fun ω ↦ (S ω, A' ω)) inferInstance] (A' ⁻¹' {a}) :=
    ⟨univ ×ˢ {a}, MeasurableSet.univ.prod (measurableSet_singleton a), by ext ω; simp⟩
  have hset : A ⁻¹' {a} =ᵐ[μ] A' ⁻¹' {a} := hA.ae_eq_mk.preimage {a}
  calc ∫ ω in A ⁻¹' {a},
          μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω ∂μ
      = ∫ ω in A' ⁻¹' {a},
          μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω ∂μ :=
        setIntegral_congr_set hset
    _ = ∫ ω in A' ⁻¹' {a}, μ[(Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) |
          comap (fun ω ↦ (S ω, A' ω)) inferInstance] ω ∂μ := by
        rw [← boolIndicator_eq_indicator]
        exact (setIntegral_congr_ae (hA' (measurableSet_singleton a))
          (hprod.mono fun _ h _ ↦ h)).symm
    _ = μ.real (A' ⁻¹' {a} ∩ Y ⁻¹' {true}) := by
        rw [setIntegral_condExp_indicator_one (hS.prodMk hA').comap_le
          (hY.nullMeasurableSet_preimage (measurableSet_singleton true)) hA_meas, Set.inter_comm]
    _ = μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) := measureReal_congr (hset.symm.inter .rfl)

private theorem setIntegral_condExp_false_eq_true (hS : Measurable S) (hY : AEMeasurable Y μ) :
    ∫ ω in Y ⁻¹' {false},
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω ∂μ =
      ∫ ω in Y ⁻¹' {true},
        (1 - μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω) ∂μ := by
  have hnull : NullMeasurableSet (Y ⁻¹' {true}) μ :=
    hY.nullMeasurableSet_preimage (measurableSet_singleton true)
  have htot : ∫ ω, μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω ∂μ =
      μ.real (Y ⁻¹' {true}) := by
    rw [integral_condExp hS.comap_le, boolIndicator_eq_indicator, integral_indicator₀ hnull,
      setIntegral_const, smul_eq_mul, mul_one]
  have hadd := integral_add_compl₀ hnull (integrable_condExp (μ := μ)
    (m := comap S inferInstance) (f := fun ω ↦ if Y ω then (1 : ℝ) else 0))
  rw [← preimage_singleton_false, htot] at hadd
  rw [integral_sub (integrable_const 1).integrableOn integrable_condExp.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one]
  linarith

private theorem cell_balance_of_separation_of_sufficiency [StandardBorelSpace Ω]
    (hS : Measurable S) (hA : AEMeasurable A μ) (hY : Measurable Y)
    (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) (a : Bool) :
    (μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) * μ.real (Y ⁻¹' {false}) -
        μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true})) *
      (∫ ω in Y ⁻¹' {true},
        (1 - μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω) ∂μ) = 0 := by
  obtain ⟨η, hη, hη_eq⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[comap S inferInstance]
      (μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance])).exists_eq_measurable_comp
  have hη_int : Integrable (fun ω ↦ η (S ω)) μ := by
    change Integrable (η ∘ S) μ; rw [← hη_eq]; exact integrable_condExp
  have hsplit : μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) =
      (∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {false}, η (S ω) ∂μ) +
        (∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {true}, η (S ω) ∂μ) := by
    have hadd := integral_add_compl (μ := μ.restrict (A ⁻¹' {a}))
      (hY (measurableSet_singleton true)) hη_int.integrableOn
    rw [Measure.restrict_restrict (hY (measurableSet_singleton true)),
      Measure.restrict_restrict (hY (measurableSet_singleton true)).compl,
      ← preimage_singleton_false, Set.inter_comm (Y ⁻¹' {true}), Set.inter_comm (Y ⁻¹' {false}),
      add_comm] at hadd
    rw [← setIntegral_group_eq_of_sufficiency hS hA hY.aemeasurable hsuf a, hη_eq]
    exact hadd.symm
  have hsub : ∫ ω in Y ⁻¹' {true}, (1 - η (S ω)) ∂μ =
      μ.real (Y ⁻¹' {true}) - ∫ ω in Y ⁻¹' {true}, η (S ω) ∂μ := by
    rw [integral_sub (integrable_const 1).integrableOn hη_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
  have h0 := mul_setIntegral_eq_of_separation hS.aemeasurable hY hsep hη a false
  have h1 := mul_setIntegral_eq_of_separation hS.aemeasurable hY hsep hη a true
  have hmul := congrArg (fun x ↦ μ.real (Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) * x) hsplit
  have hIeq := setIntegral_condExp_false_eq_true (μ := μ) hS hY.aemeasurable
  rw [hη_eq] at hIeq ⊢
  simp only [Function.comp_apply] at hIeq ⊢
  have heq := calc
    μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) * μ.real (Y ⁻¹' {false}) *
        (∫ ω in Y ⁻¹' {true}, (1 - η (S ω)) ∂μ)
      = μ.real (Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) * μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) -
          μ.real (Y ⁻¹' {false}) * (μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) *
            ∫ ω in Y ⁻¹' {true}, η (S ω) ∂μ) := by rw [hsub]; ring
    _ = μ.real (Y ⁻¹' {true}) * (μ.real (Y ⁻¹' {false}) *
          ∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {false}, η (S ω) ∂μ) := by rw [hmul, ← h1]; ring
    _ = μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) *
          (∫ ω in Y ⁻¹' {false}, η (S ω) ∂μ) := by rw [h0]; ring
  rw [hIeq] at heq
  linarith

private theorem condExp_ae_eq_boolIndicator_of_integral_zero
    (hI : ∫ ω in Y ⁻¹' {true},
      (1 - μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω) ∂μ = 0) :
    μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] =ᵐ[μ]
      fun ω ↦ if Y ω then (1 : ℝ) else 0 := by
  let fY : Ω → ℝ := fun ω ↦ if Y ω then 1 else 0
  have hzero (h0 : μ[fY | comap S inferInstance] = 0) : μ[fY | comap S inferInstance] =ᵐ[μ] fY := by
    rw [h0] at hI ⊢
    simp only [Pi.zero_apply, sub_zero, setIntegral_const, smul_eq_mul, mul_one] at hI
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hI)] with ω hω
    cases h : Y ω <;> simp_all [fY]
  by_cases hS : Measurable S
  swap; · exact hzero (condExp_of_not_le (mt measurable_iff_comap_le.2 hS))
  by_cases hY : AEMeasurable Y μ
  swap; · exact hzero (condExp_of_not_integrable fun h ↦
    hY (aemeasurable_of_aemeasurable_boolIndicator h.aemeasurable))
  let Z := hY.mk Y
  let fZ : Ω → ℝ := fun ω ↦ if Z ω then 1 else 0
  let g := μ[fZ | comap S inferInstance]
  have hYZ : fY =ᵐ[μ] fZ := hY.ae_eq_mk.mono fun ω h ↦ by simp [fY, fZ, Z, h]
  have hce : μ[fY | comap S inferInstance] =ᵐ[μ] g := condExp_congr_ae hYZ
  have hI1 : ∫ ω in Z ⁻¹' {true}, (1 - g ω) ∂μ = 0 := by
    rw [← setIntegral_congr_set (hY.ae_eq_mk.preimage {true}),
      ← integral_congr_ae (ae_restrict_of_ae (hce.mono fun _ h ↦ congrArg (1 - ·) h))]
    exact hI
  have h0_le : 0 ≤ᵐ[μ] g :=
    condExp_nonneg (ae_of_all _ fun ω ↦ by dsimp [fZ]; split_ifs <;> norm_num)
  have hle_1 : g ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [← condExp_const (μ := μ) hS.comap_le (1 : ℝ)]
    exact condExp_mono (by simpa only [fZ, boolIndicator_eq_indicator] using
      (integrable_const 1).indicator (hY.measurable_mk (measurableSet_singleton true)))
      (integrable_const 1) (ae_of_all _ fun ω ↦ by dsimp [fZ]; split_ifs <;> norm_num)
  have hae0 : ∀ᵐ ω ∂μ, Z ω = false → g ω = 0 :=
    (ae_restrict_iff' (hY.measurable_mk (measurableSet_singleton false))).1
      ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae h0_le)
        integrable_condExp.integrableOn).1
          ((setIntegral_condExp_false_eq_true hS hY.measurable_mk.aemeasurable).trans hI1))
  have hae1 : ∀ᵐ ω ∂μ, Z ω = true → g ω = 1 :=
    ((ae_restrict_iff' (hY.measurable_mk (measurableSet_singleton true))).1
      ((integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (hle_1.mono fun _ h ↦ sub_nonneg.2 h))
        ((integrable_const 1).sub integrable_condExp).integrableOn).1 hI1)).mono
          fun _ hω hZt ↦ (sub_eq_zero.1 (hω hZt)).symm
  filter_upwards [hce, hYZ, hae0, hae1] with ω h1 h2 h0 h1'
  change μ[fY | comap S inferInstance] ω = fY ω
  rw [h1, h2]
  cases h : Z ω <;> simp [fZ, h, h0, h1']

private theorem ae_eq_indicator_of_integral_zero
    (hI : ∫ ω in Y ⁻¹' {true},
      (1 - μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] ω) ∂μ = 0) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S := by
  obtain ⟨η, hη, hη_eq⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[comap S inferInstance]
      (μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance])).exists_eq_measurable_comp
  refine ⟨fun s ↦ decide ((1 : ℝ) / 2 ≤ η s),
    measurable_to_bool (by simpa [Set.preimage] using hη.measurable measurableSet_Ici), ?_⟩
  filter_upwards [hη_eq ▸ condExp_ae_eq_boolIndicator_of_integral_zero hI] with ω hω
  change η (S ω) = if Y ω then (1 : ℝ) else 0 at hω
  cases h : Y ω <;> norm_num [h, hω]

end SeparationSufficiency

/-- **Separation and sufficiency under nonzero dependence defect** (finite-measure form): for a
finite measure `μ`, a binary outcome `Y`, and an almost everywhere measurable binary group `A` with
nonzero `2 × 2` cross-product defect, a measurable score `S : Ω → β` satisfying both separation and
sufficiency determines `Y` almost surely. -/
theorem exists_ae_eq_comp_of_separation_of_sufficiency_of_mul_ne {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → β} {A Y : Ω → Bool} (hS : Measurable S) (hA : AEMeasurable A μ) (hY : Measurable Y)
    (hmul : μ.real {ω | A ω = false ∧ Y ω = true} * μ.real {ω | A ω = true ∧ Y ω = false} ≠
      μ.real {ω | A ω = true ∧ Y ω = true} * μ.real {ω | A ω = false ∧ Y ω = false})
    (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S := by
  have hb0 := cell_balance_of_separation_of_sufficiency hS hA hY hsep hsuf false
  have hcell (a y : Bool) : A ⁻¹' {a} ∩ Y ⁻¹' {y} = {ω | A ω = a ∧ Y ω = y} := rfl
  have hswap (a y : Bool) : Y ⁻¹' {y} ∩ A ⁻¹' {a} = {ω | A ω = a ∧ Y ω = y} :=
    Set.ext fun _ ↦ and_comm
  have hq0 := measureReal_eq_add_bool μ hA (Y ⁻¹' {false})
  have hq1 := measureReal_eq_add_bool μ hA (Y ⁻¹' {true})
  simp only [hcell, hswap] at hb0 hq0 hq1
  have hdet : μ.real {ω | A ω = false ∧ Y ω = true} * μ.real (Y ⁻¹' {false}) -
      μ.real {ω | A ω = false ∧ Y ω = false} * μ.real (Y ⁻¹' {true}) ≠ 0 := by
    rw [hq0, hq1]
    intro h
    exact hmul (by linarith)
  exact ae_eq_indicator_of_integral_zero ((mul_eq_zero.1 hb0).resolve_left hdet)

/-- **Separation and sufficiency under unequal group base rates** (Chouldechova;
Kleinberg–Mullainathan–Raghavan; Barocas–Hardt–Narayanan, Proposition 4): for a finite measure
`μ` where both binary groups have positive mass and unequal outcome base rates, a measurable score
satisfying both separation and sufficiency determines the outcome almost surely. -/
theorem exists_ae_eq_comp_of_separation_of_sufficiency_of_baseRate_ne {Ω β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → β} {A Y : Ω → Bool} (hS : Measurable S) (hA : AEMeasurable A μ)
    (hY : Measurable Y) (hApos : ∀ a, 0 < μ {ω | A ω = a})
    (hbase : μ.real {ω | Y ω = true ∧ A ω = false} / μ.real {ω | A ω = false} ≠
      μ.real {ω | Y ω = true ∧ A ω = true} / μ.real {ω | A ω = true})
    (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S :=
  exists_ae_eq_comp_of_separation_of_sufficiency_of_mul_ne hS hA hY
    (fun h ↦ hbase ((mul_eq_iff_baseRate_eq μ hY.aemeasurable hApos).1 h)) hsep hsuf

/-- **Separation and sufficiency force the score to determine the outcome** (Chouldechova;
Kleinberg–Mullainathan–Raghavan; Barocas–Hardt–Narayanan, Proposition 4): on a standard Borel
space with a zero or probability measure, if the almost everywhere measurable group attribute
`A : Ω → α` and the binary outcome `Y : Ω → Bool` are dependent (`¬ IndepFun A Y μ`), then any
measurable score `S : Ω → β` satisfying both separation and sufficiency determines `Y` almost
surely. -/
theorem exists_ae_eq_comp_of_separation_of_sufficiency {Ω α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}
    (hS : Measurable S) (hA : AEMeasurable A μ) (hY : Measurable Y)
    (hdep : ¬ IndepFun A Y μ) (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S := by
  classical
  let A' := hA.mk A
  have hA' : Measurable A' := hA.measurable_mk
  have hdep' : ¬ IndepFun A' Y μ := fun h ↦ hdep (h.congr hA.ae_eq_mk.symm .rfl)
  rw [indepFun_bool_right_iff hY.aemeasurable] at hdep'
  push Not at hdep'
  obtain ⟨U, hU, hUne⟩ := hdep'
  let φ : α → Bool := fun a ↦ decide (a ∈ U)
  have hφ : Measurable φ := measurable_to_bool (by simpa [Set.preimage, φ] using hU)
  have hdepφ : ¬ IndepFun (φ ∘ A') Y μ := by
    rw [indepFun_bool_right_iff hY.aemeasurable]
    intro hind
    have h := hind {true} (measurableSet_singleton true)
    rw [show (φ ∘ A') ⁻¹' {true} = A' ⁻¹' U by ext ω; simp [φ]] at h
    exact hUne h
  rw [indepFun_bool_iff_mul_eq (hφ.comp hA').aemeasurable hY.aemeasurable] at hdepφ
  exact exists_ae_eq_comp_of_separation_of_sufficiency_of_mul_ne hS (hφ.comp hA').aemeasurable hY
    hdepφ ((hsep.congr .rfl hA.ae_eq_mk).comp measurable_id hφ)
    ((hsuf.congr .rfl hA.ae_eq_mk).comp measurable_id hφ)

/-- **Calibration within groups and separation force the score to determine the outcome**: on a
standard Borel space with a zero or probability measure and dependent `(A, Y)`, a real score that
is both calibrated within groups (`P(Y = true | S, A) = S` almost surely) and separated from `A`
given `Y` determines `Y` almost surely. -/
theorem exists_ae_eq_comp_of_calibrated_of_separation {Ω α : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    {S : Ω → ℝ} {A : Ω → α} {Y : Ω → Bool}
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hdep : ¬ IndepFun A Y μ) (hsep : S ⟂ᵢ[Y, hY; μ] A)
    (hcal : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] S) :
    ∃ g : ℝ → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S :=
  exists_ae_eq_comp_of_separation_of_sufficiency hS hA.aemeasurable hY hdep hsep
    (sufficiency_of_calibrated_within_groups hS hA hY.aemeasurable hcal)

/-! ### Sharpness checks and concrete examples -/

/-- A four-cell measure on `Bool × Bool` with weights `p00, p01, p10, p11`. -/
private def boolProdLaw (p00 p01 p10 p11 : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal p00 • Measure.dirac (false, false) +
    ENNReal.ofReal p01 • Measure.dirac (false, true) +
    ENNReal.ofReal p10 • Measure.dirac (true, false) +
    ENNReal.ofReal p11 • Measure.dirac (true, true)

private theorem isProbabilityMeasure_boolProdLaw {p00 p01 p10 p11 : ℝ}
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) :
    IsProbabilityMeasure (boolProdLaw p00 p01 p10 p11) := by
  refine ⟨?_⟩
  simp only [boolProdLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h00 h01, ← ENNReal.ofReal_add (by linarith) h10,
    ← ENNReal.ofReal_add (by linarith) h11, hsum, ENNReal.ofReal_one]

private theorem indepFun_boolProdLaw_iff {p00 p01 p10 p11 : ℝ}
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) :
    IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd (boolProdLaw p00 p01 p10 p11) ↔
      p01 * p10 = p11 * p00 := by
  have : IsProbabilityMeasure (boolProdLaw p00 p01 p10 p11) :=
    isProbabilityMeasure_boolProdLaw h00 h01 h10 h11 hsum
  rw [indepFun_bool_iff_mul_eq measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hcell (a y : Bool) : {p : Bool × Bool | p.fst = a ∧ p.snd = y} = {(a, y)} := by
    ext ⟨u, v⟩
    simp
  simp only [hcell, Measure.real, boolProdLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Prod.mk.injEq, smul_eq_mul, Pi.one_apply, and_self, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, mul_one, mul_zero, add_zero,
    zero_add, ENNReal.toReal_ofReal h00, ENNReal.toReal_ofReal h01, ENNReal.toReal_ofReal h10,
    ENNReal.toReal_ofReal h11]

private theorem not_ae_eq_comp_of_boolProdLaw {γ : Type*} {p00 p01 p10 p11 : ℝ}
    (h00 : 0 < p00) (h01 : 0 < p01) {S : Bool × Bool → γ}
    (heq : S (false, false) = S (false, true)) :
    ¬ ∃ g : γ → Bool, Prod.snd =ᵐ[boolProdLaw p00 p01 p10 p11] g ∘ S := by
  rintro ⟨g, hg⟩
  have hpos : 0 < boolProdLaw p00 p01 p10 p11 {(false, !g (S (false, false)))} := by
    cases g (S (false, false)) <;>
      simp [boolProdLaw, Measure.dirac_apply' _ (measurableSet_singleton _), h00, h01]
  refine hpos.ne' (measure_mono_null (fun p hp ↦ ?_) (ae_iff.1 hg))
  rcases mem_singleton_iff.1 hp with rfl
  cases h : g (S (false, false)) <;> simp [h, ← heq]

/-- **Sharpness under unequal base rates (`0.4` and `0.8`):** `S = Y` satisfies both separation
and sufficiency (which coincide as `Y ⟂ᵢ[Y] A`, so the conclusion cannot be strengthened to
`False`); `S = A` satisfies sufficiency while failing separation and failing to determine `Y`; and
constant `S = 0` satisfies independence and separation while failing sufficiency. -/
example :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ),
      ¬ IndepFun Prod.fst Prod.snd μ ∧
        (Prod.snd ⟂ᵢ[Prod.snd, measurable_snd; μ] Prod.fst) ∧
        (Prod.snd ⟂ᵢ[Prod.fst, measurable_fst; μ] Prod.fst ∧
          ¬ (Prod.fst ⟂ᵢ[Prod.snd, measurable_snd; μ] Prod.fst) ∧
          ¬ ∃ g : Bool → Bool, Prod.snd =ᵐ[μ] g ∘ Prod.fst) ∧
        (IndepFun (fun _ : Bool × Bool ↦ (0 : ℝ)) Prod.fst μ ∧
          (fun _ : Bool × Bool ↦ (0 : ℝ)) ⟂ᵢ[Prod.snd, measurable_snd; μ] Prod.fst ∧
          ¬ (Prod.snd ⟂ᵢ[(fun _ : Bool × Bool ↦ (0 : ℝ)), measurable_const; μ] Prod.fst)) := by
  set μ := boolProdLaw (3 / 10) (2 / 10) (1 / 10) (4 / 10)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_boolProdLaw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdep : ¬ IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd μ := by
    rw [indepFun_boolProdLaw_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  have hsufA := condIndepFun_self_right (μ := μ) measurable_snd measurable_fst
  have hnoA := not_ae_eq_comp_of_boolProdLaw (p00 := 3 / 10) (p01 := 2 / 10) (p10 := 1 / 10)
    (p11 := 4 / 10) (by norm_num) (by norm_num) (S := Prod.fst) rfl
  have hind0 : IndepFun (fun _ : Bool × Bool ↦ (0 : ℝ)) Prod.fst μ :=
    indepFun_const_left (0 : ℝ) Prod.fst
  refine ⟨μ, hprob, hdep, condIndepFun_self_left measurable_fst measurable_snd,
    ⟨hsufA, fun hsep ↦ hnoA ?_, hnoA⟩,
    ⟨hind0, condIndepFun_const_left (0 : ℝ) Prod.fst, fun hsuf ↦ hdep
      (indepFun_of_indepFun_of_sufficiency measurable_const measurable_fst.aemeasurable
        measurable_snd.aemeasurable hind0 hsuf)⟩⟩
  obtain ⟨g, _, hg⟩ := exists_ae_eq_comp_of_separation_of_sufficiency measurable_fst
    measurable_fst.aemeasurable measurable_snd hdep hsep hsufA
  exact ⟨g, hg⟩

/-- **Sharpness (dropping `¬ IndepFun A Y`):** with independent fair coins and constant score `S`,
independence, separation, and sufficiency all hold while `Y` is not a function of `S`. -/
example :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ),
      IndepFun (fun _ : Bool × Bool ↦ (0 : ℝ)) Prod.fst μ ∧
        (fun _ : Bool × Bool ↦ (0 : ℝ)) ⟂ᵢ[Prod.snd, measurable_snd; μ] Prod.fst ∧
        Prod.snd ⟂ᵢ[(fun _ : Bool × Bool ↦ (0 : ℝ)), measurable_const; μ] Prod.fst ∧
        ¬ ∃ g : ℝ → Bool, Prod.snd =ᵐ[μ] g ∘ fun _ ↦ (0 : ℝ) := by
  set μ := boolProdLaw (1 / 4) (1 / 4) (1 / 4) (1 / 4)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_boolProdLaw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hindAY : IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd μ := by
    rw [indepFun_boolProdLaw_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  have hsuf : Prod.snd ⟂ᵢ[(fun _ : Bool × Bool ↦ (0 : ℝ)), measurable_const; μ] Prod.fst := by
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_snd measurable_fst]
    intro U V hU hV
    rw [MeasurableSpace.comap_const, condExp_bot, condExp_bot, condExp_bot]
    filter_upwards with _
    simp_rw [← Pi.one_def, integral_indicator_one ((measurable_snd hU).inter (measurable_fst hV)),
      integral_indicator_one (measurable_snd hU), integral_indicator_one (measurable_fst hV)]
    simpa [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal ((indepFun_iff_measure_inter_preimage_eq_mul.1 hindAY.symm) U V hU hV)
  exact ⟨μ, hprob, indepFun_const_left (0 : ℝ) Prod.fst, condIndepFun_const_left (0 : ℝ) Prod.fst,
    hsuf, not_ae_eq_comp_of_boolProdLaw (p00 := 1 / 4) (p01 := 1 / 4) (p10 := 1 / 4) (p11 := 1 / 4)
      (by norm_num) (by norm_num) (S := fun _ ↦ (0 : ℝ)) rfl⟩

end TauCeti
