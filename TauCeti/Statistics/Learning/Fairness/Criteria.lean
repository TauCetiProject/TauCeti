/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Fairness criteria and impossibility theorems

Let `S : Ω → β` be a measurable score, `A : Ω → α` a measurable group attribute, and
`Y : Ω → Bool` a binary outcome on a standard Borel space `(Ω, μ)`. The three canonical
observational fairness criteria (Barocas, Hardt and Narayanan, Chapter 3) are expressed directly
via Mathlib's independence and conditional independence:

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

private theorem comap_prodMk_eq_sup {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Ω → β) (g : Ω → α) :
    comap (fun ω ↦ (f ω, g ω)) inferInstance = comap f inferInstance ⊔ comap g inferInstance :=
  MeasurableSpace.comap_prodMk f g

private theorem subset_bool_cases (s : Set Bool) :
    s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = univ := by
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · exact .inr (.inr (.inr (by ext b; cases b <;> simp [hf, ht])))
  · exact .inr (.inl (by ext b; cases b <;> simp [hf, ht]))
  · exact .inr (.inr (.inl (by ext b; cases b <;> simp [hf, ht])))
  · exact .inl (by ext b; cases b <;> simp [hf, ht])

private theorem measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    Measurable fun x ↦ decide (P x) := by
  intro s _
  rcases subset_bool_cases s with rfl | rfl | rfl | rfl
  · simp
  · simpa [Set.preimage, Set.compl_def] using hP.compl
  · simpa [Set.preimage] using hP
  · rw [preimage_univ]; exact MeasurableSet.univ

private theorem boolIndicator_eq_indicator {Ω : Type*} (Y : Ω → Bool) :
    (fun ω ↦ if Y ω then (1 : ℝ) else 0) = (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) :=
  funext fun ω ↦ by simp [Set.indicator]

private theorem integral_indicator_const_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real E := by
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]

private theorem mul_indicator_one {Ω : Type*} (s : Set Ω) (φ : Ω → ℝ) :
    φ * s.indicator (fun _ ↦ (1 : ℝ)) = s.indicator φ :=
  funext fun ω ↦ by rw [Pi.mul_apply, ← Set.indicator_mul_right]; simp

private theorem disjoint_inter_bool {Ω : Type*} (E : Set Ω) (Z : Ω → Bool) :
    Disjoint (E ∩ Z ⁻¹' {false}) (E ∩ Z ⁻¹' {true}) :=
  Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
    Bool.false_ne_true ((mem_singleton_iff.1 h1).symm.trans (mem_singleton_iff.1 h2))

private theorem union_inter_bool {Ω : Type*} (E : Set Ω) (Z : Ω → Bool) :
    E = (E ∩ Z ⁻¹' {false}) ∪ (E ∩ Z ⁻¹' {true}) := by
  ext ω; cases h : Z ω <;> simp [h]

private theorem measureReal_eq_add_bool {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Z : Ω → Bool} (hZ : Measurable Z) {E : Set Ω} (hE : MeasurableSet E) :
    μ.real E = μ.real (E ∩ Z ⁻¹' {false}) + μ.real (E ∩ Z ⁻¹' {true}) := by
  conv_lhs => rw [union_inter_bool E Z]
  exact measureReal_union (disjoint_inter_bool E Z) (hE.inter (hZ (measurableSet_singleton _)))

private theorem measureReal_bool_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {Z : Ω → Bool} (hZ : Measurable Z) :
    μ.real (Z ⁻¹' {false}) + μ.real (Z ⁻¹' {true}) = μ.real univ := by
  simpa using (measureReal_eq_add_bool μ hZ MeasurableSet.univ).symm

private theorem isProbabilityMeasure_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → β} {A : Ω → α} (hSA : IndepFun S A μ) (hμ : μ ≠ 0) :
    IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := (indepFun_iff_measure_inter_preimage_eq_mul.1 hSA) univ univ .univ .univ
  simp only [preimage_univ, inter_univ] at h
  have h0 : μ univ ≠ 0 := by rwa [ne_eq, Measure.measure_univ_eq_zero]
  exact ((ENNReal.mul_right_inj h0 (measure_ne_top μ univ)).1 (by simpa using h)).symm

private theorem measure_inter_eq_mul_of_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : μ.real (s ∩ t) = μ.real s * μ.real t) :
    μ (s ∩ t) = μ s * μ t := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
  rwa [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def]

private theorem indepFun_bool_right_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y μ ↔ ∀ s : Set α, MeasurableSet s →
      μ.real (X ⁻¹' s ∩ Y ⁻¹' {true}) = μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' {true}) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  refine ⟨fun h s hs ↦ ?_, fun h s t hs _ ↦ ?_⟩
  · simpa [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (h s {true} hs (measurableSet_singleton true))
  · rcases subset_bool_cases t with rfl | rfl | rfl | rfl
    · simp
    · refine measure_inter_eq_mul_of_real ?_
      have h1 := measureReal_eq_add_bool μ hY (hX hs)
      have h2 : μ.real (Y ⁻¹' {false}) = 1 - μ.real (Y ⁻¹' {true}) := by
        have := measureReal_bool_add μ hY; rw [probReal_univ] at this; linarith
      rw [h2, mul_sub, mul_one, ← h s hs]; linarith
    · exact measure_inter_eq_mul_of_real (h s hs)
    · simp only [preimage_univ, inter_univ, measure_univ, mul_one]

private theorem mul_eq_iff_baseRate_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A Y : Ω → Bool} (hA : Measurable A) (hY : Measurable Y)
    (hApos : ∀ a, 0 < μ {ω | A ω = a}) :
    (μ.real {ω | A ω = false ∧ Y ω = true} * μ.real {ω | A ω = true ∧ Y ω = false} =
        μ.real {ω | A ω = true ∧ Y ω = true} * μ.real {ω | A ω = false ∧ Y ω = false}) ↔
      μ.real {ω | Y ω = true ∧ A ω = false} / μ.real {ω | A ω = false} =
        μ.real {ω | Y ω = true ∧ A ω = true} / μ.real {ω | A ω = true} := by
  have hpos (a : Bool) : 0 < μ.real {ω | A ω = a} :=
    ENNReal.toReal_pos (hApos a).ne' (measure_ne_top _ _)
  have ha (a : Bool) : μ.real {ω | A ω = a} =
      μ.real {ω | A ω = a ∧ Y ω = false} + μ.real {ω | A ω = a ∧ Y ω = true} :=
    measureReal_eq_add_bool μ hY (hA (measurableSet_singleton a))
  have hswap (a : Bool) : {ω | Y ω = true ∧ A ω = a} = {ω | A ω = a ∧ Y ω = true} := by
    ext ω; exact and_comm
  rw [hswap false, hswap true, div_eq_div_iff (hpos false).ne' (hpos true).ne', ha false, ha true]
  constructor <;> intro h <;> linarith

/-! ### Independence of two binary random variables and group base rates -/

/-- Under a probability measure, two measurable Boolean random variables `A` and `Y` are
independent if and only if the `2 × 2` cross-product defect of their cell probabilities vanishes. -/
theorem indepFun_bool_iff_mul_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A Y : Ω → Bool} (hA : Measurable A) (hY : Measurable Y) :
    IndepFun A Y μ ↔
      μ.real {ω | A ω = false ∧ Y ω = true} * μ.real {ω | A ω = true ∧ Y ω = false} =
        μ.real {ω | A ω = true ∧ Y ω = true} * μ.real {ω | A ω = false ∧ Y ω = false} := by
  have hcell (a y : Bool) : A ⁻¹' {a} ∩ Y ⁻¹' {y} = {ω | A ω = a ∧ Y ω = y} := rfl
  have hswap (a y : Bool) : Y ⁻¹' {y} ∩ A ⁻¹' {a} = {ω | A ω = a ∧ Y ω = y} := by
    ext ω; simp [and_comm]
  have ha0 := measureReal_eq_add_bool μ hY (hA (measurableSet_singleton false))
  have ha1 := measureReal_eq_add_bool μ hY (hA (measurableSet_singleton true))
  have hy1 := measureReal_eq_add_bool μ hA (hY (measurableSet_singleton true))
  have htot := measureReal_bool_add μ hA; rw [probReal_univ] at htot
  simp only [hcell, hswap] at ha0 ha1 hy1
  set a := μ.real {ω | A ω = false ∧ Y ω = false}; set b := μ.real {ω | A ω = false ∧ Y ω = true}
  set c := μ.real {ω | A ω = true ∧ Y ω = false}; set d := μ.real {ω | A ω = true ∧ Y ω = true}
  have hsum : a + b + c + d = 1 := by linarith
  rw [indepFun_bool_right_iff hA hY]
  refine ⟨fun h ↦ ?_, fun h s _ ↦ ?_⟩
  · have hf := h {false} (measurableSet_singleton false); rw [hcell, ha0, hy1] at hf
    have : b * c - d * a = b * (a + b + c + d) - (a + b) * (b + d) := by ring
    rw [hsum, mul_one, ← hf] at this; linarith
  · rcases subset_bool_cases s with rfl | rfl | rfl | rfl
    · simp
    · rw [hcell, ha0, hy1]
      have : b - (a + b) * (b + d) = (b * c - d * a) + b * (1 - (a + b + c + d)) := by ring
      rw [hsum] at this; linarith
    · rw [hcell, ha1, hy1]
      have : d - (c + d) * (b + d) = -(b * c - d * a) + d * (1 - (a + b + c + d)) := by ring
      rw [hsum] at this; linarith
    · simp only [preimage_univ, univ_inter, probReal_univ, one_mul]

/-- Under a probability measure where both binary groups have positive probability, `A` and `Y`
are independent if and only if the group base rates `P(Y = true | A = false)` and
`P(Y = true | A = true)` are equal. -/
theorem indepFun_bool_iff_baseRate_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A Y : Ω → Bool} (hA : Measurable A) (hY : Measurable Y)
    (hApos : ∀ a, 0 < μ {ω | A ω = a}) :
    IndepFun A Y μ ↔
      μ.real {ω | Y ω = true ∧ A ω = false} / μ.real {ω | A ω = false} =
        μ.real {ω | Y ω = true ∧ A ω = true} / μ.real {ω | A ω = true} :=
  (indepFun_bool_iff_mul_eq μ hA hY).trans (mul_eq_iff_baseRate_eq μ hA hY hApos)

/-! ### Sufficiency and calibration within groups -/

section Sufficiency

variable {Ω α β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}

private theorem setIntegral_condExp_eq_on_inter [StandardBorelSpace Ω]
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y) (hsuf : Y ⟂ᵢ[S, hS; μ] A)
    {tS tA : Set Ω} (htS : MeasurableSet[comap S inferInstance] tS)
    (htA : MeasurableSet[comap A inferInstance] tA) :
    ∫ ω in tS ∩ tA, μ[(Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] ω ∂μ =
      ∫ ω in tS ∩ tA, (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  let f : Ω → ℝ := (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := tA.indicator (fun _ ↦ (1 : ℝ))
  have htAΩ : MeasurableSet[mΩ] tA := hA.comap_le _ htA
  have hfg : f * g = (Y ⁻¹' {true} ∩ tA).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [mul_indicator_one, Set.indicator_indicator, Set.inter_comm]
  have hint_ceg : Integrable (μ[f | comap S inferInstance] * g) μ :=
    (mul_indicator_one tA _).symm ▸ integrable_condExp.indicator htAΩ
  have hsplit : μ[f * g | comap S inferInstance] =ᵐ[μ]
      μ[f | comap S inferInstance] * μ[g | comap S inferInstance] :=
    hfg ▸ (condIndepFun_iff _ hS.comap_le Y A hY hA μ).1 hsuf _ tA
      ⟨{true}, measurableSet_singleton true, rfl⟩ htA
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := comap S inferInstance)
    stronglyMeasurable_condExp hint_ceg ((integrable_const (1 : ℝ)).indicator htAΩ)
  calc ∫ ω in tS ∩ tA, μ[f | comap S inferInstance] ω ∂μ
      = ∫ ω in tS, (μ[f | comap S inferInstance] * g) ω ∂μ := by
          rw [mul_indicator_one, setIntegral_indicator htAΩ, Set.inter_comm]
    _ = ∫ ω in tS, μ[μ[f | comap S inferInstance] * g | comap S inferInstance] ω ∂μ :=
          (setIntegral_condExp hS.comap_le hint_ceg htS).symm
    _ = ∫ ω in tS, μ[f * g | comap S inferInstance] ω ∂μ := setIntegral_congr_ae (hS.comap_le _ htS)
          (by filter_upwards [hpull, hsplit] with ω h1 h2 _; rw [h1, h2])
    _ = ∫ ω in tS, (f * g) ω ∂μ := setIntegral_condExp hS.comap_le
        (hfg ▸ (integrable_const 1).indicator ((hY (measurableSet_singleton true)).inter htAΩ)) htS
    _ = ∫ ω in tS ∩ tA, f ω ∂μ := by
          rw [mul_indicator_one, setIntegral_indicator htAΩ, Set.inter_comm]

private theorem setIntegral_condExp_eq_on_sup [StandardBorelSpace Ω]
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y) (hsuf : Y ⟂ᵢ[S, hS; μ] A)
    {s : Set Ω} (hs : MeasurableSet[comap S inferInstance ⊔ comap A inferInstance] s) :
    ∫ ω in s, μ[(Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] ω ∂μ =
      ∫ ω in s, (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  let f : Ω → ℝ := (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ))
  have hmSA : comap S inferInstance ⊔ comap A inferInstance ≤ mΩ := sup_le hS.comap_le hA.comap_le
  have hf_int : Integrable f μ := (integrable_const 1).indicator (hY (measurableSet_singleton true))
  have hce_int : Integrable (μ[f | comap S inferInstance]) μ := integrable_condExp
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ ∫ ω in t, μ[f | comap S inferInstance] ω ∂μ = ∫ ω in t, f ω ∂μ)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet _ _)
    (MeasurableSpace.isPiSystem_inter_measurableSet _ _) (by simp)
    (fun _ ⟨_, _, htS, htA, h⟩ ↦ h ▸ setIntegral_condExp_eq_on_inter hS hA hY hsuf htS htA)
    (fun t ht hteq ↦ by
      have h1 := integral_add_compl₀ (hmSA _ ht).nullMeasurableSet hce_int
      have h2 := integral_add_compl₀ (hmSA _ ht).nullMeasurableSet hf_int
      have htot : ∫ ω, μ[f | comap S inferInstance] ω ∂μ = ∫ ω, f ω ∂μ :=
        integral_condExp hS.comap_le
      linarith)
    (fun t hdisj ht hteq ↦ (hasSum_integral_iUnion (fun i ↦ hmSA _ (ht i)) hdisj
      hce_int.integrableOn).unique ((funext hteq : (fun i ↦
        ∫ ω in t i, μ[f | comap S inferInstance] ω ∂μ) = fun i ↦ ∫ ω in t i, f ω ∂μ) ▸
          hasSum_integral_iUnion (fun i ↦ hmSA _ (ht i)) hdisj hf_int.integrableOn)) s hs

private theorem condExp_inter_indicator_of_condExp_sup_eq
    (hS : Measurable S) (hA : Measurable A) {E F : Set Ω} (hE : MeasurableSet[mΩ] E)
    (hF : MeasurableSet[comap A inferInstance] F)
    (hdrop : μ[E.indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance ⊔ comap A inferInstance] =ᵐ[μ]
      μ[E.indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance]) :
    μ[(E ∩ F).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] =ᵐ[μ]
      μ[E.indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] *
        μ[F.indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] := by
  let f : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := F.indicator (fun _ ↦ (1 : ℝ))
  have hFΩ : MeasurableSet[mΩ] F := hA.comap_le _ hF
  have hfg : (E ∩ F).indicator (fun _ ↦ (1 : ℝ)) = f * g := by
    rw [mul_indicator_one, Set.indicator_indicator, Set.inter_comm]
  rw [hfg]
  exact (condExp_condExp_of_le (μ := μ) le_sup_left (sup_le hS.comap_le hA.comap_le)).symm.trans <|
    (condExp_congr_ae <| (condExp_mul_of_stronglyMeasurable_right
      (m := comap S inferInstance ⊔ comap A inferInstance)
      ((stronglyMeasurable_const.indicator hF).mono le_sup_right)
      (hfg ▸ (integrable_const 1).indicator (hE.inter hFΩ))
      ((integrable_const 1).indicator hE)).trans (hdrop.mul .rfl)).trans <|
      condExp_mul_of_stronglyMeasurable_left (m := comap S inferInstance) stronglyMeasurable_condExp
        ((mul_indicator_one F _).symm ▸ integrable_condExp.indicator hFΩ)
        ((integrable_const (1 : ℝ)).indicator hFΩ)

private theorem condExp_false_eq_of_condExp_true_eq
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hdrop : μ[(Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) |
        comap S inferInstance ⊔ comap A inferInstance] =ᵐ[μ]
      μ[(Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance]) :
    μ[(Y ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) |
        comap S inferInstance ⊔ comap A inferInstance] =ᵐ[μ]
      μ[(Y ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] := by
  have hsub : (Y ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - (Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) :=
    funext fun ω ↦ by cases h : Y ω <;> simp [Set.indicator, h]
  have hintT : Integrable ((Y ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hY (measurableSet_singleton true))
  rw [hsub]
  refine (condExp_sub (integrable_const 1) hintT _).trans <|
    (Filter.EventuallyEq.sub ?_ hdrop).trans (condExp_sub (integrable_const 1) hintT _).symm
  rw [condExp_const (sup_le hS.comap_le hA.comap_le), condExp_const hS.comap_le]

/-- For a binary outcome `Y`, sufficiency `Y ⟂ᵢ[S, hS; μ] A` is equivalent to the conditional
expectation identity `P(Y = true | S, A) = P(Y = true | S)` almost surely. -/
theorem sufficiency_iff_condExp_prod_ae_eq [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y) :
    Y ⟂ᵢ[S, hS; μ] A ↔
      μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ]
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] := by
  rw [boolIndicator_eq_indicator, comap_prodMk_eq_sup]
  refine ⟨fun hsuf ↦ ?_, fun hdrop ↦ ?_⟩
  · exact (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hS.comap_le hA.comap_le)
      ((integrable_const 1).indicator (hY (measurableSet_singleton true)))
      (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun s hs _ ↦ setIntegral_condExp_eq_on_sup hS hA hY hsuf hs)
      (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_left)).symm
  · rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hY hA]
    intro U V _ hV
    rcases subset_bool_cases U with rfl | rfl | rfl | rfl
    · simp
    · exact condExp_inter_indicator_of_condExp_sup_eq hS hA
        (hY (measurableSet_singleton false)) ⟨V, hV, rfl⟩
        (condExp_false_eq_of_condExp_true_eq hS hA hY hdrop)
    · exact condExp_inter_indicator_of_condExp_sup_eq hS hA
        (hY (measurableSet_singleton true)) ⟨V, hV, rfl⟩ hdrop
    · rw [preimage_univ, univ_inter, Set.indicator_univ]
      change μ[(A ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) | _] =ᵐ[μ]
        fun ω ↦ μ[(fun _ ↦ (1 : ℝ)) | _] ω * μ[(A ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) | _] ω
      rw [condExp_const hS.comap_le]; simp

/-- If `P(Y = true | S, A)` agrees almost surely with a measurable function `ℓ ∘ S` of the score
alone, then `S` is sufficient for `Y` with respect to `A`. -/
theorem sufficiency_of_condExp_prod_ae_eq_comp [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    {ℓ : β → ℝ} (hℓ : Measurable ℓ)
    (hcal : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] ℓ ∘ S) :
    Y ⟂ᵢ[S, hS; μ] A := by
  rw [sufficiency_iff_condExp_prod_ae_eq μ hS hA hY]
  have hle : comap S inferInstance ≤ comap (fun ω ↦ (S ω, A ω)) inferInstance :=
    (comap_prodMk_eq_sup S A).symm ▸ le_sup_left
  have hce : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] =ᵐ[μ] ℓ ∘ S :=
    (condExp_condExp_of_le hle (hS.prodMk hA).comap_le).symm.trans <|
      (condExp_congr_ae hcal).trans <| by
        rw [condExp_of_stronglyMeasurable hS.comap_le
          (hℓ.stronglyMeasurable.comp_measurable (comap_measurable S))
          (integrable_condExp.congr hcal)]
  exact hcal.trans hce.symm

/-- A real score calibrated within groups (`P(Y = true | S, A) = S` almost surely) satisfies
sufficiency. -/
theorem sufficiency_of_calibrated_within_groups [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hcal : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] S) :
    Y ⟂ᵢ[S, hS; μ] A :=
  sufficiency_of_condExp_prod_ae_eq_comp μ hS hA hY measurable_id hcal

/-- **Recalibration of a sufficient score** (Barocas–Hardt–Narayanan, Proposition 1): if `S` is
sufficient and `ℓ ∘ S` is a version of `P(Y = true | S)`, then `ℓ ∘ S` is calibrated within groups,
that is `P(Y = true | ℓ(S), A) = ℓ(S)` almost surely. -/
theorem condExp_recalibration_eq_of_sufficiency [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hsuf : Y ⟂ᵢ[S, hS; μ] A) {ℓ : β → ℝ} (hℓ : Measurable ℓ)
    (hce : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] =ᵐ[μ] ℓ ∘ S) :
    μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance] =ᵐ[μ] ℓ ∘ S := by
  have hprod := ((sufficiency_iff_condExp_prod_ae_eq μ hS hA hY).1 hsuf).trans hce
  have hle : comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance ≤
      comap (fun ω ↦ (S ω, A ω)) inferInstance := by
    rw [comap_prodMk_eq_sup, comap_prodMk_eq_sup]
    refine sup_le_sup_right ?_ _
    change comap (ℓ ∘ S) inferInstance ≤ comap S inferInstance
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hℓ.comap_le
  have hsm : StronglyMeasurable[comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance] (ℓ ∘ S) :=
    measurable_fst.stronglyMeasurable.comp_measurable (comap_measurable fun ω ↦ (ℓ (S ω), A ω))
  have hmeas : Measurable fun ω ↦ (ℓ (S ω), A ω) := (hℓ.comp hS).prodMk hA
  exact (condExp_condExp_of_le hle (hS.prodMk hA).comap_le).symm.trans <|
    (condExp_congr_ae hprod).trans <| by
      rw [condExp_of_stronglyMeasurable hmeas.comap_le hsm (integrable_condExp.congr hce)]

end Sufficiency

/-! ### Independence versus sufficiency and separation -/

/-- **Independence and sufficiency** (Barocas–Hardt–Narayanan, Proposition 2): if `S` and `A` are
independent and `Y` is conditionally independent of `A` given `S`, then `A` and `Y` are
independent. This holds for arbitrary measurable spaces `α`, `β`, `γ`. -/
theorem indepFun_of_indepFun_of_sufficiency {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → γ}
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hind : IndepFun S A μ) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    IndepFun A Y μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro U V hU hV
  refine measure_inter_eq_mul_of_real ?_
  have hsplit := (condIndepFun_iff_condExp_inter_preimage_eq_mul hY hA).1 hsuf V U hV hU
  have hconst : μ[(A ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] =ᵐ[μ]
      fun _ ↦ ∫ ω, (A ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    condExp_indep_eq hA.comap_le hS.comap_le
      (stronglyMeasurable_const.indicator ⟨U, hU, rfl⟩) hind.symm
  calc μ.real (A ⁻¹' U ∩ Y ⁻¹' V)
      = ∫ ω, (Y ⁻¹' V ∩ A ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [Set.inter_comm, integral_indicator_const_one ((hY hV).inter (hA hU))]
    _ = ∫ ω, μ[(Y ⁻¹' V ∩ A ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] ω ∂μ :=
          (integral_condExp hS.comap_le).symm
    _ = ∫ ω, μ[(Y ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) | comap S inferInstance] ω *
          μ.real (A ⁻¹' U) ∂μ := integral_congr_ae <| by
          filter_upwards [hsplit, hconst] with ω h1 h2
          rw [h1, h2, integral_indicator_const_one (hA hU)]
    _ = μ.real (A ⁻¹' U) * μ.real (Y ⁻¹' V) := by
        rw [integral_mul_const, integral_condExp hS.comap_le, integral_indicator_const_one (hY hV),
          mul_comm]

private theorem condExp_comap_bool_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → Bool} (hY : Measurable Y) {E : Set Ω} (hE : MeasurableSet E)
    {y : Bool} (hy : μ (Y ⁻¹' {y}) ≠ 0) {ω : Ω} (hω : Y ω = y) :
    μ[E.indicator (fun _ ↦ (1 : ℝ)) | comap Y inferInstance] ω =
      μ.real (E ∩ Y ⁻¹' {y}) / μ.real (Y ⁻¹' {y}) := by
  have hset : ∫ x in Y ⁻¹' {y},
      μ[E.indicator (fun _ ↦ (1 : ℝ)) | comap Y inferInstance] x ∂μ = μ.real (E ∩ Y ⁻¹' {y}) := by
    rw [setIntegral_condExp hY.comap_le ((integrable_const 1).indicator hE)
        ⟨{y}, measurableSet_singleton y, rfl⟩,
      setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [setIntegral_congr_fun (hY (measurableSet_singleton y))
      (fun x hx ↦ stronglyMeasurable_condExp.factorsThrough (hx.trans hω.symm)),
    setIntegral_const, smul_eq_mul] at hset
  have hpos : μ.real (Y ⁻¹' {y}) ≠ 0 := (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
  exact (eq_div_iff hpos).2 (by linarith)

private theorem measureReal_inter_inter_eq_of_separation {Ω α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hsep : S ⟂ᵢ[Y, hY; μ] A) {U : Set β} (hU : MeasurableSet U) {V : Set α}
    (hV : MeasurableSet V) (y : Bool) :
    μ.real (Y ⁻¹' {y}) * μ.real (S ⁻¹' U ∩ A ⁻¹' V ∩ Y ⁻¹' {y}) =
      μ.real (S ⁻¹' U ∩ Y ⁻¹' {y}) * μ.real (A ⁻¹' V ∩ Y ⁻¹' {y}) := by
  by_cases hy : μ (Y ⁻¹' {y}) = 0
  · simp [Measure.real, hy, measure_mono_null Set.inter_subset_right hy]
  · have hsplit := (condIndepFun_iff_condExp_inter_preimage_eq_mul hS hA).1 hsep U V hU hV
    have hex : ∃ ω ∈ Y ⁻¹' {y},
        μ[(S ⁻¹' U ∩ A ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) | comap Y inferInstance] ω =
        μ[(S ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | comap Y inferInstance] ω *
        μ[(A ⁻¹' V).indicator (fun _ ↦ (1 : ℝ)) | comap Y inferInstance] ω := by
      by_contra! hall; exact hy (measure_mono_null (fun ω hω ↦ hall ω hω) (ae_iff.1 hsplit))
    obtain ⟨ω, hω, heq⟩ := hex
    rw [condExp_comap_bool_apply hY ((hS hU).inter (hA hV)) hy hω,
      condExp_comap_bool_apply hY (hS hU) hy hω,
      condExp_comap_bool_apply hY (hA hV) hy hω] at heq
    have hpos : μ.real (Y ⁻¹' {y}) ≠ 0 := (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
    field_simp [hpos] at heq; linarith

private theorem indepFun_bool_of_measureReal_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → Bool}
    (hX : Measurable X) (hY : Measurable Y)
    (h0 : μ.real (Y ⁻¹' {false}) = 0 ∨ μ.real (Y ⁻¹' {true}) = 0) :
    IndepFun X Y μ := by
  rw [indepFun_bool_right_iff hX hY]; intro s hs
  have hadd := measureReal_eq_add_bool μ hY (hX hs)
  have htot := measureReal_bool_add μ hY; rw [probReal_univ] at htot
  have hz (y : Bool) (hy : μ.real (Y ⁻¹' {y}) = 0) : μ.real (X ⁻¹' s ∩ Y ⁻¹' {y}) = 0 :=
    le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hy) measureReal_nonneg
  rcases h0 with hf | ht
  · have := hz false hf; rw [show μ.real (Y ⁻¹' {true}) = 1 by linarith, mul_one]; linarith
  · rw [hz true ht, ht, mul_zero]

private theorem sep_indep_algebra {q0 q1 u0 u1 v0 v1 w0 w1 : ℝ} (hq : q0 + q1 = 1)
    (hind : w0 + w1 = (u0 + u1) * (v0 + v1)) (h0 : q0 * w0 = u0 * v0) (h1 : q1 * w1 = u1 * v1) :
    (u1 * q0 - u0 * q1) * (v1 * q0 - v0 * q1) = 0 := by
  have key : (u1 * q0 - u0 * q1) * (v1 * q0 - v0 * q1) =
      q0 * (u1 * v1) + q1 * (u0 * v0) - q0 * q1 * ((u0 + u1) * (v0 + v1)) +
        (q0 + q1 - 1) * (q0 * u1 * v1 + q1 * u0 * v0) := by ring
  rw [key, ← h0, ← h1, ← hind, hq]; ring

/-- **Independence and separation** (Barocas–Hardt–Narayanan, Proposition 3): for a binary outcome
`Y`, if `S` and `A` are independent and conditionally independent given `Y`, then either `A` is
independent of `Y` or `S` is independent of `Y`. -/
theorem indepFun_or_indepFun_of_indepFun_of_separation {Ω α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S : Ω → β} {A : Ω → α} {Y : Ω → Bool}
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hind : IndepFun S A μ) (hsep : S ⟂ᵢ[Y, hY; μ] A) :
    IndepFun A Y μ ∨ IndepFun S Y μ := by
  by_cases hμ : μ = 0
  · exact .inl (by rw [indepFun_iff_measure_inter_preimage_eq_mul]; simp [hμ])
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_indepFun hind hμ
  have hq : μ.real (Y ⁻¹' {false}) + μ.real (Y ⁻¹' {true}) = 1 := by
    simpa [probReal_univ] using measureReal_bool_add μ hY
  by_cases hq01 : μ.real (Y ⁻¹' {false}) = 0 ∨ μ.real (Y ⁻¹' {true}) = 0
  · exact .inl (indepFun_bool_of_measureReal_eq_zero hA hY hq01)
  by_contra hnot; push Not at hnot; obtain ⟨hAY, hSY⟩ := hnot
  rw [indepFun_bool_right_iff hA hY] at hAY; rw [indepFun_bool_right_iff hS hY] at hSY
  push Not at hAY hSY; obtain ⟨V, hV, hVne⟩ := hAY; obtain ⟨U, hU, hUne⟩ := hSY
  have hUadd := measureReal_eq_add_bool μ hY (hS hU)
  have hVadd := measureReal_eq_add_bool μ hY (hA hV)
  have hUVadd := measureReal_eq_add_bool μ hY ((hS hU).inter (hA hV))
  have hUVind : μ.real (S ⁻¹' U ∩ A ⁻¹' V) = μ.real (S ⁻¹' U) * μ.real (A ⁻¹' V) := by
    simpa [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal ((indepFun_iff_measure_inter_preimage_eq_mul.1 hind) U V hU hV)
  have hdef (E : Set Ω) (hE : MeasurableSet E)
      (hne : μ.real (E ∩ Y ⁻¹' {true}) ≠ μ.real E * μ.real (Y ⁻¹' {true})) :
      μ.real (E ∩ Y ⁻¹' {true}) * μ.real (Y ⁻¹' {false}) -
        μ.real (E ∩ Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) ≠ 0 := fun heq ↦ hne (by
    rw [measureReal_eq_add_bool μ hY hE]
    rw [show μ.real (Y ⁻¹' {false}) = 1 - μ.real (Y ⁻¹' {true}) by linarith] at heq; linarith)
  exact mul_ne_zero (hdef _ (hS hU) hUne) (hdef _ (hA hV) hVne)
    (sep_indep_algebra hq (by rw [← hUVadd, hUVind, hUadd, hVadd])
      (measureReal_inter_inter_eq_of_separation hS hA hY hsep hU hV false)
      (measureReal_inter_inter_eq_of_separation hS hA hY hsep hU hV true))

/-- **Independence against the conditional criteria** (Barocas–Hardt–Narayanan, Propositions 1–3):
if `A` and `Y` are dependent, independence and sufficiency cannot both hold, nor (when `S` and `Y`
are also dependent) independence and separation; and a sufficient score recalibrated by
`ℓ(s) = P(Y = true | S = s)` is calibrated within groups. -/
theorem fairness_criteria {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Ω → β) (A : Ω → α) (Y : Ω → Bool)
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y) :
    (¬ IndepFun A Y μ → ¬ (IndepFun S A μ ∧ Y ⟂ᵢ[S, hS; μ] A)) ∧
      (¬ IndepFun A Y μ → ¬ IndepFun S Y μ → ¬ (IndepFun S A μ ∧ S ⟂ᵢ[Y, hY; μ] A)) ∧
      (Y ⟂ᵢ[S, hS; μ] A → ∀ ℓ : β → ℝ, Measurable ℓ →
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] =ᵐ[μ] ℓ ∘ S →
        μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
            comap (fun ω ↦ (ℓ (S ω), A ω)) inferInstance] =ᵐ[μ] ℓ ∘ S) := by
  refine ⟨fun hAY ⟨hind, hsuf⟩ ↦ hAY (indepFun_of_indepFun_of_sufficiency μ hS hA hY hind hsuf),
    fun hAY hSY ⟨hind, hsep⟩ ↦ ?_,
    fun hsuf ℓ hℓ hce ↦ condExp_recalibration_eq_of_sufficiency μ hS hA hY hsuf hℓ hce⟩
  exact (indepFun_or_indepFun_of_indepFun_of_separation μ hS hA hY hind hsep).elim hAY hSY

/-! ### Separation and sufficiency force the score to determine the outcome -/

section SeparationSufficiency

variable {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β]
  {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → β} {A Y : Ω → Bool}

private theorem mul_setIntegral_eq_of_separation
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hsep : S ⟂ᵢ[Y, hY; μ] A) {η : β → ℝ} (hη : StronglyMeasurable η) (a y : Bool) :
    μ.real (Y ⁻¹' {y}) * ∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {y}, η (S ω) ∂μ =
      μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {y}) * ∫ ω in Y ⁻¹' {y}, η (S ω) ∂μ := by
  have hmeas : μ (Y ⁻¹' {y}) • ((μ.restrict (A ⁻¹' {a} ∩ Y ⁻¹' {y})).map S) =
      μ (A ⁻¹' {a} ∩ Y ⁻¹' {y}) • ((μ.restrict (Y ⁻¹' {y})).map S) := by
    ext U hU
    simp only [smul_apply, smul_eq_mul, Measure.map_apply hS hU, Measure.restrict_apply (hS hU)]
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ← measureReal_def, ← measureReal_def, ← Set.inter_assoc,
      measureReal_inter_inter_eq_of_separation hS hA hY hsep hU (measurableSet_singleton a) y,
      mul_comm]
  have hint := congrArg (fun ν : Measure β ↦ ∫ s, η s ∂ν) hmeas
  simp only [integral_smul_measure, smul_eq_mul, ← measureReal_def] at hint
  rwa [integral_map hS.aemeasurable hη.aestronglyMeasurable,
    integral_map hS.aemeasurable hη.aestronglyMeasurable] at hint

private theorem setIntegral_group_eq_of_sufficiency
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hsuf : Y ⟂ᵢ[S, hS; μ] A) {η : β → ℝ}
    (hη_eq : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] = η ∘ S) (a : Bool) :
    ∫ ω in A ⁻¹' {a}, η (S ω) ∂μ = μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) := by
  have hprod : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
      comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] η ∘ S :=
    hη_eq ▸ (sufficiency_iff_condExp_prod_ae_eq μ hS hA hY).1 hsuf
  have hA_meas : MeasurableSet[comap (fun ω ↦ (S ω, A ω)) inferInstance] (A ⁻¹' {a}) :=
    ⟨univ ×ˢ {a}, MeasurableSet.univ.prod (measurableSet_singleton a), by ext ω; simp⟩
  calc ∫ ω in A ⁻¹' {a}, η (S ω) ∂μ
      = ∫ ω in A ⁻¹' {a}, μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
          comap (fun ω ↦ (S ω, A ω)) inferInstance] ω ∂μ :=
        (setIntegral_congr_ae (hA (measurableSet_singleton a))
          (hprod.mono fun _ h _ ↦ h)).symm
    _ = ∫ ω in A ⁻¹' {a}, (if Y ω then (1 : ℝ) else 0) ∂μ :=
        setIntegral_condExp (hS.prodMk hA).comap_le (boolIndicator_eq_indicator Y ▸
          (integrable_const 1).indicator (hY (measurableSet_singleton true))) hA_meas
    _ = μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) := by
        rw [boolIndicator_eq_indicator, setIntegral_indicator (hY (measurableSet_singleton true)),
          setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

private theorem cell_balance_of_separation_of_sufficiency
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) {η : β → ℝ} (hη : StronglyMeasurable η)
    (hη_eq : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] = η ∘ S) (a : Bool) :
    μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) * μ.real (Y ⁻¹' {false}) *
        (∫ ω in Y ⁻¹' {true}, (1 - η (S ω)) ∂μ) =
      μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) *
        (∫ ω in Y ⁻¹' {false}, η (S ω) ∂μ) := by
  have hη_int : Integrable (fun ω ↦ η (S ω)) μ := by
    change Integrable (η ∘ S) μ; rw [← hη_eq]; exact integrable_condExp
  have hsplit : μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) =
      (∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {false}, η (S ω) ∂μ) +
        (∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {true}, η (S ω) ∂μ) := by
    rw [← setIntegral_group_eq_of_sufficiency hS hA hY hsuf hη_eq a]
    conv_lhs => rw [union_inter_bool (A ⁻¹' {a}) Y]
    exact setIntegral_union (disjoint_inter_bool _ Y)
      ((hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton true)))
      hη_int.integrableOn hη_int.integrableOn
  have hsub : ∫ ω in Y ⁻¹' {true}, (1 - η (S ω)) ∂μ =
      μ.real (Y ⁻¹' {true}) - ∫ ω in Y ⁻¹' {true}, η (S ω) ∂μ := by
    rw [integral_sub (integrable_const 1).integrableOn hη_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
  have h0 := mul_setIntegral_eq_of_separation hS hA hY hsep hη a false
  have h1 := mul_setIntegral_eq_of_separation hS hA hY hsep hη a true
  have hmul := congrArg (fun x ↦ μ.real (Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) * x) hsplit
  calc μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) * μ.real (Y ⁻¹' {false}) *
          (∫ ω in Y ⁻¹' {true}, (1 - η (S ω)) ∂μ)
      = μ.real (Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) * μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) -
          μ.real (Y ⁻¹' {false}) * (μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {true}) *
            ∫ ω in Y ⁻¹' {true}, η (S ω) ∂μ) := by rw [hsub]; ring
    _ = μ.real (Y ⁻¹' {true}) * (μ.real (Y ⁻¹' {false}) *
          ∫ ω in A ⁻¹' {a} ∩ Y ⁻¹' {false}, η (S ω) ∂μ) := by rw [hmul, ← h1]; ring
    _ = μ.real (A ⁻¹' {a} ∩ Y ⁻¹' {false}) * μ.real (Y ⁻¹' {true}) *
          (∫ ω in Y ⁻¹' {false}, η (S ω) ∂μ) := by rw [h0]; ring

omit [StandardBorelSpace Ω] in
private theorem ae_eq_indicator_of_integral_zero
    (hS : Measurable S) (hY : Measurable Y) {η : β → ℝ} (hη : StronglyMeasurable η)
    (hη_eq : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance] = η ∘ S)
    (hI0 : ∫ ω in Y ⁻¹' {false}, η (S ω) ∂μ = 0)
    (hI1 : ∫ ω in Y ⁻¹' {true}, (1 - η (S ω)) ∂μ = 0) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S := by
  have hη_int : Integrable (fun ω ↦ η (S ω)) μ := by
    change Integrable (η ∘ S) μ; rw [← hη_eq]; exact integrable_condExp
  have h0_le : 0 ≤ᵐ[μ] η ∘ S := hη_eq ▸
    condExp_nonneg (ae_of_all _ fun ω ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num)
  have hle_1 : η ∘ S ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [← hη_eq, ← condExp_const (μ := μ) hS.comap_le (1 : ℝ)]
    exact condExp_mono (boolIndicator_eq_indicator Y ▸
      (integrable_const 1).indicator (hY (measurableSet_singleton true))) (integrable_const 1)
      (ae_of_all _ fun ω ↦ by dsimp only; split_ifs <;> norm_num)
  have hae0 : ∀ᵐ ω ∂μ, Y ω = false → η (S ω) = 0 :=
    (ae_restrict_iff' (hY (measurableSet_singleton false))).1
      ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae h0_le) hη_int.integrableOn).1 hI0)
  have hae1 : ∀ᵐ ω ∂μ, Y ω = true → η (S ω) = 1 :=
    ((ae_restrict_iff' (hY (measurableSet_singleton true))).1
      ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (hle_1.mono fun _ h ↦ sub_nonneg.2 h))
        ((integrable_const 1).sub hη_int).integrableOn).1 hI1)).mono fun ω hω hYt ↦ by
      have : 1 - η (S ω) = 0 := hω hYt; linarith
  refine ⟨fun s ↦ decide ((1 : ℝ) / 2 ≤ η s),
    measurable_decide_of_measurableSet (hη.measurable measurableSet_Ici), ?_⟩
  filter_upwards [hae0, hae1] with ω hω0 hω1
  cases h : Y ω
  · simp [hω0 h]
  · simp [hω1 h]; norm_num

private theorem solve_linear_balance {p00 p01 p10 p11 q0 q1 x y : ℝ}
    (hp00 : 0 ≤ p00) (hp01 : 0 ≤ p01) (hp10 : 0 ≤ p10) (hp11 : 0 ≤ p11)
    (hq0 : q0 = p00 + p10) (hq1 : q1 = p01 + p11) (hdet : p01 * p10 ≠ p11 * p00)
    (hb0 : p01 * q0 * y = p00 * q1 * x) (hb1 : p11 * q0 * y = p10 * q1 * x) :
    x = 0 ∧ y = 0 := by
  have hdet' : p01 * p10 - p11 * p00 ≠ 0 := sub_ne_zero.2 hdet
  have h0 : q0 ≠ 0 := fun h ↦ hdet (by simp [show p00 = 0 by linarith, show p10 = 0 by linarith])
  have h1 : q1 ≠ 0 := fun h ↦ hdet (by simp [show p01 = 0 by linarith, show p11 = 0 by linarith])
  have hy0 : (p01 * p10 - p11 * p00) * (q0 * y) = 0 := by
    calc _ = p10 * (p01 * q0 * y) - p00 * (p11 * q0 * y) := by ring
      _ = 0 := by rw [hb0, hb1]; ring
  have hx0 : (p01 * p10 - p11 * p00) * (q1 * x) = 0 := by
    calc _ = p01 * (p10 * q1 * x) - p11 * (p00 * q1 * x) := by ring
      _ = 0 := by rw [← hb0, ← hb1]; ring
  exact ⟨(mul_eq_zero.1 ((mul_eq_zero.1 hx0).resolve_left hdet')).resolve_left h1,
    (mul_eq_zero.1 ((mul_eq_zero.1 hy0).resolve_left hdet')).resolve_left h0⟩

end SeparationSufficiency

/-- **Separation and sufficiency under nonzero dependence defect** (finite-measure form): for a
finite measure `μ` and binary `(A, Y)` with nonzero `2 × 2` cross-product defect, a measurable
score `S : Ω → β` satisfying both separation and sufficiency determines `Y` almost surely. -/
theorem exists_ae_eq_comp_of_separation_of_sufficiency_of_mul_ne {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace β] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Ω → β) (A Y : Ω → Bool) (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hmul : μ.real {ω | A ω = false ∧ Y ω = true} * μ.real {ω | A ω = true ∧ Y ω = false} ≠
      μ.real {ω | A ω = true ∧ Y ω = true} * μ.real {ω | A ω = false ∧ Y ω = false})
    (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S := by
  obtain ⟨η, hη, hη_eq⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[comap S inferInstance]
      (μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 | comap S inferInstance])).exists_eq_measurable_comp
  have hb0 := cell_balance_of_separation_of_sufficiency hS hA hY hsep hsuf hη hη_eq false
  have hb1 := cell_balance_of_separation_of_sufficiency hS hA hY hsep hsuf hη hη_eq true
  have hcell (a y : Bool) : A ⁻¹' {a} ∩ Y ⁻¹' {y} = {ω | A ω = a ∧ Y ω = y} := rfl
  have hswap (a y : Bool) : Y ⁻¹' {y} ∩ A ⁻¹' {a} = {ω | A ω = a ∧ Y ω = y} :=
    Set.ext fun _ ↦ and_comm
  have hq0 := measureReal_eq_add_bool μ hA (hY (measurableSet_singleton false))
  have hq1 := measureReal_eq_add_bool μ hA (hY (measurableSet_singleton true))
  simp only [hcell, hswap] at hb0 hb1 hq0 hq1
  obtain ⟨hI0, hI1⟩ := solve_linear_balance measureReal_nonneg measureReal_nonneg
    measureReal_nonneg measureReal_nonneg hq0 hq1 hmul hb0 hb1
  exact ae_eq_indicator_of_integral_zero hS hY hη hη_eq hI0 hI1

/-- **Separation and sufficiency under unequal group base rates** (Chouldechova;
Kleinberg–Mullainathan–Raghavan; Barocas–Hardt–Narayanan, Proposition 4): for a finite measure
`μ` where both binary groups have positive mass and unequal outcome base rates, a measurable score
satisfying both separation and sufficiency determines the outcome almost surely. -/
theorem exists_ae_eq_comp_of_separation_of_sufficiency_of_baseRate_ne {Ω β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : Ω → β) (A Y : Ω → Bool) (hS : Measurable S) (hA : Measurable A)
    (hY : Measurable Y) (hApos : ∀ a, 0 < μ {ω | A ω = a})
    (hbase : μ.real {ω | Y ω = true ∧ A ω = false} / μ.real {ω | A ω = false} ≠
      μ.real {ω | Y ω = true ∧ A ω = true} / μ.real {ω | A ω = true})
    (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S :=
  exists_ae_eq_comp_of_separation_of_sufficiency_of_mul_ne μ S A Y hS hA hY
    (fun h ↦ hbase ((mul_eq_iff_baseRate_eq μ hA hY hApos).1 h)) hsep hsuf

/-- **Separation and sufficiency force the score to determine the outcome** (Chouldechova;
Kleinberg–Mullainathan–Raghavan; Barocas–Hardt–Narayanan, Proposition 4): on a standard Borel
probability space, if the group attribute `A : Ω → α` and the binary outcome `Y : Ω → Bool` are
dependent (`¬ IndepFun A Y μ`), then any measurable score `S : Ω → β` satisfying both separation
and sufficiency determines `Y` almost surely. -/
theorem exists_ae_eq_comp_of_separation_of_sufficiency {Ω α β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Ω → β) (A : Ω → α) (Y : Ω → Bool)
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hdep : ¬ IndepFun A Y μ) (hsep : S ⟂ᵢ[Y, hY; μ] A) (hsuf : Y ⟂ᵢ[S, hS; μ] A) :
    ∃ g : β → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S := by
  classical
  rw [indepFun_bool_right_iff hA hY] at hdep; push Not at hdep
  obtain ⟨U, hU, hUne⟩ := hdep
  let φ : α → Bool := fun a ↦ decide (a ∈ U)
  have hφ : Measurable φ := measurable_decide_of_measurableSet hU
  have hdep' : ¬ IndepFun (φ ∘ A) Y μ := by
    rw [indepFun_bool_right_iff (hφ.comp hA) hY]
    intro hind
    have h := hind {true} (measurableSet_singleton true)
    rw [show (φ ∘ A) ⁻¹' {true} = A ⁻¹' U by ext ω; simp [φ]] at h; exact hUne h
  rw [indepFun_bool_iff_mul_eq μ (hφ.comp hA) hY] at hdep'
  exact exists_ae_eq_comp_of_separation_of_sufficiency_of_mul_ne μ S (φ ∘ A) Y
    hS (hφ.comp hA) hY hdep' (hsep.comp measurable_id hφ) (hsuf.comp measurable_id hφ)

/-- **Calibration within groups and separation force the score to determine the outcome**: on a
standard Borel probability space with dependent `(A, Y)`, a real score that is both calibrated
within groups (`P(Y = true | S, A) = S` almost surely) and separated from `A` given `Y` determines
`Y` almost surely. -/
theorem exists_ae_eq_comp_of_calibrated_of_separation {Ω α : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (A : Ω → α) (Y : Ω → Bool)
    (hS : Measurable S) (hA : Measurable A) (hY : Measurable Y)
    (hdep : ¬ IndepFun A Y μ) (hsep : S ⟂ᵢ[Y, hY; μ] A)
    (hcal : μ[fun ω ↦ if Y ω then (1 : ℝ) else 0 |
        comap (fun ω ↦ (S ω, A ω)) inferInstance] =ᵐ[μ] S) :
    ∃ g : ℝ → Bool, Measurable g ∧ Y =ᵐ[μ] g ∘ S :=
  exists_ae_eq_comp_of_separation_of_sufficiency μ S A Y hS hA hY hdep hsep
    (sufficiency_of_calibrated_within_groups μ hS hA hY hcal)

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
  rw [indepFun_bool_iff_mul_eq _ measurable_fst measurable_snd]
  have hcell (a y : Bool) : {p : Bool × Bool | p.fst = a ∧ p.snd = y} = {(a, y)} := by
    ext ⟨u, v⟩; simp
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

private theorem condIndepFun_const_cond_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (c : γ) (hXY : IndepFun X Y μ) :
    X ⟂ᵢ[(fun _ : Ω ↦ c), measurable_const; μ] Y := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY]
  intro U V hU hV
  rw [MeasurableSpace.comap_const, condExp_bot, condExp_bot, condExp_bot]
  filter_upwards with _
  rw [integral_indicator_const_one ((hX hU).inter (hY hV)), integral_indicator_const_one (hX hU),
    integral_indicator_const_one (hY hV)]
  simpa [Measure.real, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal ((indepFun_iff_measure_inter_preimage_eq_mul.1 hXY) U V hU hV)

/-- **Sharpness under unequal base rates (`0.4` and `0.8`):** `S = Y` satisfies both separation
and sufficiency (so the conclusion cannot be strengthened to `False`); `S = A` satisfies
sufficiency but fails separation and does not determine `Y`; and constant `S = 0` satisfies
independence and separation while failing sufficiency. -/
example :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ),
      ¬ IndepFun Prod.fst Prod.snd μ ∧
        (Prod.snd ⟂ᵢ[Prod.snd, measurable_snd; μ] Prod.fst ∧
          Prod.snd ⟂ᵢ[Prod.snd, measurable_snd; μ] Prod.fst) ∧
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
      (by norm_num) (by norm_num)]; norm_num
  have hsufA := condIndepFun_self_right (μ := μ) measurable_snd measurable_fst
  have hnoA := not_ae_eq_comp_of_boolProdLaw (p00 := 3 / 10) (p01 := 2 / 10) (p10 := 1 / 10)
    (p11 := 4 / 10) (by norm_num) (by norm_num) (S := Prod.fst) rfl
  have hind0 : IndepFun (fun _ : Bool × Bool ↦ (0 : ℝ)) Prod.fst μ :=
    indepFun_const_left (0 : ℝ) Prod.fst
  refine ⟨μ, hprob, hdep,
    ⟨condIndepFun_self_left measurable_fst measurable_snd,
      condIndepFun_self_left measurable_fst measurable_snd⟩,
    ⟨hsufA, fun hsep ↦ hnoA ?_, hnoA⟩,
    ⟨hind0, condIndepFun_const_left (0 : ℝ) Prod.fst, fun hsuf ↦ hdep
      (indepFun_of_indepFun_of_sufficiency μ measurable_const measurable_fst
        measurable_snd hind0 hsuf)⟩⟩
  obtain ⟨g, _, hg⟩ := exists_ae_eq_comp_of_separation_of_sufficiency μ Prod.fst Prod.fst
    Prod.snd measurable_fst measurable_fst measurable_snd hdep hsep hsufA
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
  exact ⟨μ, hprob, indepFun_const_left (0 : ℝ) Prod.fst, condIndepFun_const_left (0 : ℝ) Prod.fst,
    condIndepFun_const_cond_of_indepFun measurable_snd measurable_fst (0 : ℝ) hindAY.symm,
    not_ae_eq_comp_of_boolProdLaw (p00 := 1 / 4) (p01 := 1 / 4) (p10 := 1 / 4) (p11 := 1 / 4)
      (by norm_num) (by norm_num) (S := fun _ ↦ (0 : ℝ)) rfl⟩

end TauCeti
