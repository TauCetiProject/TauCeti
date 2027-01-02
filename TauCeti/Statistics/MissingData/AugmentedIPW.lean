/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Statistics.MissingData.MissingAtRandom
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L1Space.Division
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.PosPart
import TauCeti.Probability.Kernel.Disintegration.AEStronglyMeasurable

/-!
# Augmented inverse probability weighting and double robustness

For a regression function `m : X → ℝ` and a propensity `π : X → ℝ`, the augmented
inverse-probability-weighted estimating function of the mean of a response that may be missing
is `φ_{m,π}(r, x, y) = m(x) + r (y - m(x)) / π(x)`, evaluated on observed data, where a missing
response is the placeholder `0`. Let the full-data law `Q` be missing at random with propensity
`π₀`, let `Y` be integrable and `m₀(X)` a version of `E[Y | X]`. The identity
`E φ_{m,π} - E Y = E[(π₀ - π)(m₀ - m) / π]` holds for every `m` with `m(X)` integrable and every
measurable `π` bounded below almost surely by a positive constant. Double robustness is
the unbiasedness of the score when `m = m₀` or when `π = π₀`. In the latter case, almost sure
positivity of `π₀(X)` suffices even without a uniform lower bound. For Hölder
conjugates `p, q` the bias is at most `δ⁻¹ ‖π - π₀‖_p ‖m - m₀‖_q` when `π(X) ≥ δ` a.s.

## Main definitions

* `TauCeti.aipwScore m π`: the augmented inverse-probability-weighted estimating function.

## Main results

* `Measurable.aipwScore`, `MeasureTheory.Integrable.aipwScore_observe`: measurability and
  integrability of the estimating function.
* `AEMeasurable.exists_eLpNorm_aipwScore_sub_lt`: Lᵖ continuity for all exponents.
* `TauCeti.integral_aipwScore_sub`: the mixed-bias identity.
* `TauCeti.integral_aipwScore_eq`: double robustness.
* `TauCeti.abs_integral_aipwScore_sub_le`: the product bound on the bias.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley, 2019.

The proofs are adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Asymptotics/CrossFitting/FoldBounds.lean` (`enorm_integral_missingMeanScore_sub_le` and its
helpers `integral_mul_response_eq`, `enorm_integral_comp_mul_div_le` and
`integrable_ite_observed_of_norm_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The augmented inverse-probability-weighted estimating function
`m(x) + r (y - m(x)) / π(x)`, evaluated on observed data. -/
def aipwScore (m π : X → ℝ) (o : Bool × X × ℝ) : ℝ :=
  m o.2.1 + if o.1 then (o.2.2 - m o.2.1) / π o.2.1 else 0

/-- The defining formula of `aipwScore`. -/
theorem aipwScore_def (m π : X → ℝ) (o : Bool × X × ℝ) :
    aipwScore m π o = m o.2.1 + if o.1 then (o.2.2 - m o.2.1) / π o.2.1 else 0 := by
  rw [aipwScore]

/-- At an observed response, the augmented estimating function is `m(x) + (y - m(x)) / π(x)`. -/
@[simp]
theorem aipwScore_true (m π : X → ℝ) (x : X) (y : ℝ) :
    aipwScore m π (true, x, y) = m x + (y - m x) / π x := by
  simp [aipwScore_def]

/-- At a missing response, the augmented estimating function is `m(x)`. -/
@[simp]
theorem aipwScore_false (m π : X → ℝ) (x : X) (y : ℝ) : aipwScore m π (false, x, y) = m x := by
  simp [aipwScore_def]

/-- At a full observation, the augmented estimating function of the observed part is
`m(X) + 1{R = 1} (Y - m(X)) / π(X)`. -/
theorem aipwScore_observe (m π : X → ℝ) (w : Bool × X × ℝ) :
    aipwScore m π (observe w) =
      m w.2.1 + if w.1 then (w.2.2 - m w.2.1) / π w.2.1 else 0 := by
  obtain ⟨r, x, y⟩ := w
  cases r <;> simp

variable [MeasurableSpace X]

/-- The augmented estimating function is measurable in any parameter on which its argument and the
values of the regression and of the propensity at the covariate depend measurably. -/
@[fun_prop]
theorem _root_.Measurable.aipwScore {Z : Type*} [MeasurableSpace Z] {m π : Z → X → ℝ}
    {o : Z → Bool × X × ℝ} (hm : Measurable fun z ↦ m z (o z).2.1)
    (hπ : Measurable fun z ↦ π z (o z).2.1) (ho : Measurable o) :
    Measurable fun z ↦ aipwScore (m z) (π z) (o z) := by
  simp only [aipwScore_def]
  exact hm.add (.ite (measurableSet_eq_fun ho.fst measurable_const)
    ((ho.snd.snd.sub hm).div hπ) measurable_const)

/-- The inverse-probability-weighted residual `1{R = 1} (Y - m(X)) / π(X)` is integrable when
`Y` and `m(X)` are and `π(X)` is a.e. measurable with `π(X) ≥ δ > 0` almost surely. -/
private theorem integrable_ite_div {Q : Measure (Bool × X × ℝ)} {m π : X → ℝ}
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hm : Integrable (fun w : Bool × X × ℝ ↦ m w.2.1) Q)
    (hπm : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q) {δ : ℝ} (hδ : 0 < δ)
    (hπ : ∀ᵐ w ∂Q, δ ≤ π w.2.1) :
    Integrable (fun w : Bool × X × ℝ ↦ if w.1 then (w.2.2 - m w.2.1) / π w.2.1 else 0) Q := by
  have hb : ∀ᵐ w ∂Q, δ ≤ ‖π w.2.1‖ := hπ.mono fun w hw ↦ hw.trans (Real.le_norm_self _)
  exact (((hY.sub hm).div_of_ae_le_norm hπm.aestronglyMeasurable hδ hb).indicator
    (measurable_fst (measurableSet_singleton true))).congr
      (ae_of_all _ fun w ↦ by simp [Set.indicator])

/-- The augmented estimating function of the observed part is integrable when `Y` and `m(X)` are
and `π(X)` is a.e. measurable with `π(X) ≥ δ > 0` almost surely. -/
theorem _root_.MeasureTheory.Integrable.aipwScore_observe {Q : Measure (Bool × X × ℝ)} {m π : X → ℝ}
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hm : Integrable (fun w : Bool × X × ℝ ↦ m w.2.1) Q)
    (hπm : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q) {δ : ℝ} (hδ : 0 < δ)
    (hπ : ∀ᵐ w ∂Q, δ ≤ π w.2.1) :
    Integrable (fun w ↦ aipwScore m π (observe w)) Q := by
  simp only [TauCeti.aipwScore_observe]
  exact hm.add (integrable_ite_div hY hm hπm hδ hπ)

/-- Multiplying an integrable function by `π₀(X) / π(X)`, with `π₀ ∈ [0, 1]` a propensity and
`π(X)` a.e. measurable with `π(X) ≥ δ > 0` almost surely, keeps it integrable. -/
private theorem integrable_div_mul {Q : Measure (Bool × X × ℝ)} {π₀ π : X → ℝ}
    (hmar : IsMissingAtRandom Q π₀)
    (hπm : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q) {δ : ℝ} (hδ : 0 < δ)
    (hπ : ∀ᵐ w ∂Q, δ ≤ π w.2.1) {f : Bool × X × ℝ → ℝ} (hf : Integrable f Q) :
    Integrable (fun w ↦ π₀ w.2.1 / π w.2.1 * f w) Q := by
  refine hf.bdd_mul (c := δ⁻¹)
    (((hmar.measurable.comp (by fun_prop)).aemeasurable).div hπm).aestronglyMeasurable
    (hπ.mono fun w hw ↦ ?_)
  have hπ0 : 0 < π w.2.1 := hδ.trans_le hw
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hmar.nonneg _) hπ0.le),
    div_le_iff₀ hπ0]
  calc π₀ w.2.1 ≤ 1 := hmar.le_one _
    _ = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
    _ ≤ δ⁻¹ * π w.2.1 := by gcongr

/-- **The mixed-bias identity.** Let `Q` be missing at random with propensity `π₀`, let `Y` be
integrable, and let `m₀(X)` be an integrable version of `E[Y | X]`. For every `m` with `m(X)`
integrable and every a.e. measurable `π(X)` with `π(X) ≥ δ > 0` almost surely,
`E φ_{m,π} - E Y = E[(π₀ - π)(m₀ - m) / π]`. -/
theorem integral_aipwScore_sub (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π₀ m₀ m π : X → ℝ) (hmar : IsMissingAtRandom Q π₀)
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hreg : ∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q)
    (hm : Integrable (fun w : Bool × X × ℝ ↦ m w.2.1) Q)
    (hπm : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q)
    (δ : ℝ) (hδ : 0 < δ) (hπ : ∀ᵐ w ∂Q, δ ≤ π w.2.1)
    (hm₀i : Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q) :
    ∫ w, aipwScore m π (observe w) ∂Q - ∫ w, w.2.2 ∂Q =
      ∫ w, (π₀ w.2.1 - π w.2.1) * (m₀ w.2.1 - m w.2.1) / π w.2.1 ∂Q := by
  have hkb : ∀ {f : Bool × X × ℝ → ℝ}, Integrable f Q →
      Integrable (fun w ↦ π₀ w.2.1 / π w.2.1 * f w) Q := integrable_div_mul hmar hπm hδ hπ
  have hitei := integrable_ite_div hY hm hπm hδ hπ
  -- Missingness at random: `E[1{R = 1} (Y - m(X)) / π(X)] = E[π₀(X) (Y - m(X)) / π(X)]`.
  have h1 : ∫ w, (if w.1 then (w.2.2 - m w.2.1) / π w.2.1 else 0) ∂Q =
      ∫ w, π₀ w.2.1 / π w.2.1 * w.2.2 ∂Q - ∫ w, π₀ w.2.1 / π w.2.1 * m w.2.1 ∂Q := by
    rw [← integral_sub (hkb hY) (hkb hm),
      hmar.integral_ite_eq (fun p ↦ (p.2 - m p.1) / π p.1)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [smul_eq_mul]
    ring
  -- The regression identities: `E[π₀(X) Y / π(X)] = E[π₀(X) m₀(X) / π(X)]` and `E Y = E m₀(X)`.
  have hX : Measurable fun w : Bool × X × ℝ ↦ w.2.1 := by fun_prop
  obtain ⟨g, hg, he⟩ := hm₀i.aestronglyMeasurable.exists_stronglyMeasurable_ae_eq_snd_fst
  obtain ⟨q, hq, heq⟩ := hπm.aestronglyMeasurable.exists_stronglyMeasurable_ae_eq_snd_fst
  have hw : ∀ᵐ w ∂Q, π₀ w.2.1 / π w.2.1 * w.2.2 = π₀ w.2.1 / q w.2.1 * w.2.2 :=
    heq.mono fun w h ↦ by rw [h]
  have h2 := MeasureTheory.integral_comp_mul_eq_of_forall_setIntegral_preimage_eq hX hY
    hg.measurable
    (hm₀i.congr he) (fun A hA ↦ (hreg A hA).trans (integral_congr_ae (ae_restrict_of_ae he)))
    (f := fun x ↦ π₀ x / q x) (hmar.measurable.div hq.measurable) ((hkb hY).congr hw)
  have h2' : ∫ w, π₀ w.2.1 / π w.2.1 * w.2.2 ∂Q =
      ∫ w, π₀ w.2.1 / π w.2.1 * m₀ w.2.1 ∂Q := by
    refine (integral_congr_ae hw).trans (h2.trans (integral_congr_ae ?_))
    filter_upwards [he, heq] with w h₁ h₂
    simp only [h₁, h₂]
  have h3 : ∫ w, w.2.2 ∂Q = ∫ w, m₀ w.2.1 ∂Q := by
    simpa using hreg Set.univ MeasurableSet.univ
  have hrhs : ∫ w, (π₀ w.2.1 - π w.2.1) * (m₀ w.2.1 - m w.2.1) / π w.2.1 ∂Q =
      ∫ w, π₀ w.2.1 / π w.2.1 * m₀ w.2.1 ∂Q - ∫ w, π₀ w.2.1 / π w.2.1 * m w.2.1 ∂Q -
        ∫ w, m₀ w.2.1 ∂Q + ∫ w, m w.2.1 ∂Q := by
    have hA : Integrable (fun w : Bool × X × ℝ ↦
        π₀ w.2.1 / π w.2.1 * m₀ w.2.1 - π₀ w.2.1 / π w.2.1 * m w.2.1) Q :=
      (hkb hm₀i).sub (hkb hm)
    have hB : Integrable (fun w : Bool × X × ℝ ↦
        π₀ w.2.1 / π w.2.1 * m₀ w.2.1 - π₀ w.2.1 / π w.2.1 * m w.2.1 - m₀ w.2.1) Q :=
      hA.sub hm₀i
    rw [← integral_sub (hkb hm₀i) (hkb hm), ← integral_sub hA hm₀i, ← integral_add hB hm]
    refine integral_congr_ae (hπ.mono fun w hw ↦ ?_)
    field_simp [(hδ.trans_le hw).ne']
    ring
  simp_rw [aipwScore_observe]
  rw [integral_add hm hitei, h1, h2', hrhs, h3]
  ring

/-- **Double robustness.** Let `Q` be missing at random with propensity `π₀`, let `Y` be
integrable. With the correct propensity positive almost surely,
the score is unbiased for every integrable `m(X)`. With an integrable regression
`m₀(X) = E[Y | X]`, it is unbiased for every a.e. measurable `π(X)` bounded below almost surely
by a positive constant, without a lower bound on `π₀`. -/
theorem integral_aipwScore_eq (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π₀ : X → ℝ) (hmar : IsMissingAtRandom Q π₀)
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q) :
    ((∀ᵐ w ∂Q, 0 < π₀ w.2.1) → ∀ m : X → ℝ,
      Integrable (fun w : Bool × X × ℝ ↦ m w.2.1) Q →
        ∫ w, aipwScore m π₀ (observe w) ∂Q = ∫ w, w.2.2 ∂Q) ∧
    ∀ m₀ : X → ℝ, (∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q) →
    Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q →
    ∀ π : X → ℝ, AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q →
      ∀ δ' > 0, (∀ᵐ w ∂Q, δ' ≤ π w.2.1) →
      ∫ w, aipwScore m₀ π (observe w) ∂Q = ∫ w, w.2.2 ∂Q := by
  refine ⟨fun hπ₀ m hm ↦ ?_, fun m₀ hreg hm₀i π hπm δ' hδ' hπ ↦ ?_⟩
  · let g (p : X × ℝ) := (p.2 - m p.1) / π₀ p.1
    have he : (fun w ↦ π₀ w.2.1 • g w.2) =ᵐ[Q] fun w ↦ w.2.2 - m w.2.1 :=
      hπ₀.mono fun _ hw ↦ mul_div_cancel₀ _ hw.ne'
    have hc := (hmar.integrable_cond_iff g).2 ((hY.sub hm).congr he.symm)
    have hi : Integrable (fun w ↦ if w.1 then g w.2 else 0) Q := by
      rw [ProbabilityTheory.integrable_cond_iff (measure_ne_top Q _)] at hc
      refine ((integrable_indicator_iff (measurable_fst (measurableSet_singleton true))).2
        hc).congr (ae_of_all _ fun w ↦ ?_)
      simp [Set.indicator]
    simp_rw [aipwScore_observe]
    rw [integral_add hm hi, hmar.integral_ite_eq g, integral_congr_ae he, integral_sub hY hm,
      add_sub_cancel]
  · have := integral_aipwScore_sub Q π₀ m₀ m₀ π hmar hY hreg hm₀i hπm δ' hδ' hπ hm₀i
    simpa [sub_eq_zero] using this

/-- **The product bound on the bias.** Under the hypotheses of the mixed-bias identity,
`|E φ_{m,π} - E Y| ≤ δ⁻¹ ‖π - π₀‖_p ‖m - m₀‖_q` for Hölder conjugates `p, q`, with both norms
taken under `Q` in `ℝ≥0∞`. -/
theorem abs_integral_aipwScore_sub_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π₀ m₀ m π : X → ℝ) (hmar : IsMissingAtRandom Q π₀)
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hreg : ∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q)
    (hm : Integrable (fun w : Bool × X × ℝ ↦ m w.2.1) Q)
    (hπm : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q)
    (δ : ℝ) (hδ : 0 < δ) (hπ : ∀ᵐ w ∂Q, δ ≤ π w.2.1)
    (hm₀i : Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q) :
    ENNReal.ofReal |∫ w, aipwScore m π (observe w) ∂Q - ∫ w, w.2.2 ∂Q| ≤
      ENNReal.ofReal δ⁻¹ * eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) p Q *
        eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) q Q := by
  have hπ₀m := hmar.measurable
  have hmd : AEStronglyMeasurable (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) Q :=
    (hm.sub hm₀i).aestronglyMeasurable
  rw [integral_aipwScore_sub Q π₀ m₀ m π hmar hY hreg hm hπm δ hδ hπ hm₀i,
    ← Real.eNorm_eq_ofReal_abs]
  calc ‖∫ w, (π₀ w.2.1 - π w.2.1) * (m₀ w.2.1 - m w.2.1) / π w.2.1 ∂Q‖ₑ
      ≤ ∫⁻ w, ‖(π₀ w.2.1 - π w.2.1) * (m₀ w.2.1 - m w.2.1) / π w.2.1‖ₑ ∂Q :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ w, ENNReal.ofReal δ⁻¹ * ‖(π w.2.1 - π₀ w.2.1) * (m w.2.1 - m₀ w.2.1)‖ₑ ∂Q := by
        refine lintegral_mono_ae (hπ.mono fun w hw ↦ ?_)
        rw [div_eq_mul_inv, eNorm_mul, mul_comm, ← neg_sub (π w.2.1), ← neg_sub (m w.2.1),
          neg_mul_neg]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 (hδ.trans_le hw))]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ hw)
    _ ≤ ENNReal.ofReal δ⁻¹ * (eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) p Q *
        eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) q Q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [eNorm_mul]
        exact mul_le_mul_right (lintegral_enorm_mul_enorm_le (p := p) (q := q)
          (hπm.sub (hπ₀m.comp (by fun_prop)).aemeasurable).aestronglyMeasurable hmd) _
    _ = _ := by rw [mul_assoc]

omit [MeasurableSpace X] in
/-- The pointwise bound of the difference of two estimating functions, with the residual
`y - m₀(x)` truncated at the level `M`. -/
private theorem abs_aipwScore_observe_sub_le {m π m₀ π₀ : X → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) {w : Bool × X × ℝ} (hπ : δ ≤ π w.2.1) (hπ₀ : δ ≤ π₀ w.2.1) :
    |aipwScore m π (observe w) - aipwScore m₀ π₀ (observe w)| ≤
      (1 + δ⁻¹) * ‖m w.2.1 - m₀ w.2.1‖ + M * (δ⁻¹ * δ⁻¹) * ‖π w.2.1 - π₀ w.2.1‖ +
        δ⁻¹ * ‖{w : Bool × X × ℝ | M ≤ ‖w.2.2 - m₀ w.2.1‖₊}.indicator
          (fun w ↦ w.2.2 - m₀ w.2.1) w‖ := by
  obtain ⟨r, x, y⟩ := w
  dsimp only at hπ hπ₀
  have hp : 0 < π x := hδ.trans_le hπ
  have hp₀ : 0 < π₀ x := hδ.trans_le hπ₀
  have hδi : 0 ≤ δ⁻¹ := (inv_pos.2 hδ).le
  cases r with
  | false =>
    rw [observe_false, aipwScore_false, aipwScore_false, ← Real.norm_eq_abs, add_assoc]
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hδi)).trans
      (le_add_of_nonneg_right (by positivity))
  | true =>
    have h : aipwScore m π (observe (true, x, y)) - aipwScore m₀ π₀ (observe (true, x, y)) =
        (1 - (π x)⁻¹) * (m x - m₀ x) + ((π x)⁻¹ - (π₀ x)⁻¹) * (y - m₀ x) := by
      rw [observe_true, aipwScore_true, aipwScore_true]
      ring
    have hi := inv_anti₀ hδ hπ
    have hi₀ := inv_anti₀ hδ hπ₀
    rw [h, ← Real.norm_eq_abs, add_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one, norm_inv, Real.norm_of_nonneg hp.le]
      gcongr
    · rw [norm_mul]
      by_cases hy : M ≤ ‖y - m₀ x‖₊
      · rw [Set.indicator_of_mem (by exact hy)]
        refine le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact abs_sub_le_of_nonneg_of_le (inv_pos.2 hp).le hi (inv_pos.2 hp₀).le hi₀
      · have hd : ‖(π x)⁻¹ - (π₀ x)⁻¹‖ ≤ δ⁻¹ * δ⁻¹ * ‖π x - π₀ x‖ := by
          rw [← dist_eq_norm, dist_inv_inv₀ hp.ne' hp₀.ne', dist_eq_norm,
            Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hp₀.le, div_eq_inv_mul, mul_inv]
          gcongr
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        calc ‖(π x)⁻¹ - (π₀ x)⁻¹‖ * ‖y - m₀ x‖ ≤ δ⁻¹ * δ⁻¹ * ‖π x - π₀ x‖ * M := by
              gcongr
              exact (not_le.1 hy).le
          _ = M * (δ⁻¹ * δ⁻¹) * ‖π x - π₀ x‖ := by ring

variable {Q : Measure (Bool × X × ℝ)} {m₀ π₀ : X → ℝ} {δ : ℝ}

/-- The difference of two estimating functions is almost everywhere measurable if the residual
`Y - m₀(X)`, the propensity `π₀(X)` and the differences of the nuisances are. -/
private theorem aestronglyMeasurable_aipwScore_sub {m π : X → ℝ}
    (hres : AEMeasurable (fun w : Bool × X × ℝ ↦ w.2.2 - m₀ w.2.1) Q)
    (hπ₀ : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q)
    (hm : AEMeasurable (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) Q)
    (hπ : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) Q) :
    AEStronglyMeasurable
      (fun w ↦ aipwScore m π (observe w) - aipwScore m₀ π₀ (observe w)) Q := by
  refine ((hm.add ((((hres.sub hm).div (hπ.add hπ₀)).sub (hres.div hπ₀)).indicator
    (measurable_fst (measurableSet_singleton true)))).congr
      (ae_of_all _ fun w ↦ ?_)).aestronglyMeasurable
  obtain ⟨_ | _, x, y⟩ := w <;> simp [Set.indicator]
  ring

/-- **Continuity of the estimating function in the nuisances.** Let the residual `Y - m₀(X)` be
in `Lᵖ(Q)`, `π₀(X)` a.e. measurable and `δ > 0`. Then `φ_{m,π}` is close to `φ_{m₀,π₀}`
in `Lᵖ(Q)` when `m(X)` and `π(X)` are close to `m₀(X)` and `π₀(X)` in `Lᵖ(Q)` and
`π(X) ≥ δ` almost surely. -/
theorem _root_.AEMeasurable.exists_eLpNorm_aipwScore_sub_lt
    (hπ₀ : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q)
    {p : ℝ≥0∞}
    (hres : MemLp (fun w : Bool × X × ℝ ↦ w.2.2 - m₀ w.2.1) p Q) (hδ : 0 < δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ m π : X → ℝ, (∀ᵐ w ∂Q, δ ≤ π w.2.1) →
      eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) p Q < η →
      eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) p Q < η →
        eLpNorm (fun w ↦ aipwScore m π (observe w) - aipwScore m₀ π₀ (observe w)) p Q < ε := by
  -- if `π₀(X) ≥ δ` fails, then no `π(X) ≥ δ` is close to `π₀(X)`
  by_cases h0 : eLpNorm (fun w : Bool × X × ℝ ↦ max (δ - π₀ w.2.1) 0) p Q = 0
  swap
  · exact ⟨_, pos_iff_ne_zero.2 h0, fun _ _ hπδ _ hv ↦
      absurd (hπ₀.eLpNorm_max_sub_le hπδ) hv.not_ge⟩
  obtain ⟨r, hr, hrε⟩ := exists_Lp_half ℝ Q p hε.ne'
  obtain ⟨s, hs, hsr⟩ := exists_Lp_half ℝ Q p hr.ne'
  -- truncate the residual at a level `M` with a small tail
  obtain ⟨M, hM, htail⟩ := hres.eLpNorm_indicator_norm_ge_pos_le
    (ENNReal.div_pos hr.ne' (ENNReal.ofReal_ne_top (r := δ⁻¹)))
  refine ⟨min (s / ENNReal.ofReal (1 + δ⁻¹)) (s / ENNReal.ofReal (M * (δ⁻¹ * δ⁻¹))),
    lt_min (ENNReal.div_pos hs.ne' ENNReal.ofReal_ne_top)
      (ENNReal.div_pos hs.ne' ENNReal.ofReal_ne_top), fun m π hπδ hu hv ↦ ?_⟩
  have hum := (aestronglyMeasurable_of_eLpNorm_lt_top (hu.trans_le le_top)).aemeasurable
  have hvm := (aestronglyMeasurable_of_eLpNorm_lt_top (hv.trans_le le_top)).aemeasurable
  have hscore := aestronglyMeasurable_aipwScore_sub hres.aestronglyMeasurable.aemeasurable
    hπ₀ hum hvm
  by_cases hp : p = 0
  · rwa [hp, eLpNorm_exponent_zero hscore]
  have hπ₀δ := ae_le_of_eLpNorm_max_sub_eq_zero hp h0
  set T := {w : Bool × X × ℝ | M ≤ ‖w.2.2 - m₀ w.2.1‖₊}.indicator fun w ↦ w.2.2 - m₀ w.2.1
  have hr := hres.aestronglyMeasurable
  have hT : AEStronglyMeasurable T Q := hr.indicator₀
    (nullMeasurableSet_le aemeasurable_const hr.aemeasurable.nnNorm.coe_nnreal_real)
  have hmul {c x t : ℝ≥0∞} (h : x ≤ t / c) : c * x ≤ t :=
    (mul_le_mul_right h _).trans ENNReal.mul_div_le
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hscore ?_) (hrε _ _
    (hsr _ _
      ((eLpNorm_const_mul_norm (c := 1 + δ⁻¹) (by positivity) hum.aestronglyMeasurable).trans_le
        (hmul (hu.le.trans (min_le_left _ _))))
      ((eLpNorm_const_mul_norm (c := M * (δ⁻¹ * δ⁻¹)) (by positivity)
        hvm.aestronglyMeasurable).trans_le (hmul (hv.le.trans (min_le_right _ _))))).le
    ((eLpNorm_const_mul_norm (inv_pos.2 hδ).le hT).trans_le (hmul htail)))
  filter_upwards [hπδ, hπ₀δ] with w h h₀
  exact abs_aipwScore_observe_sub_le hδ hM.le h h₀

/-- The product bound on the bias, for a multiple `t` of the bias that is at least `ε`. -/
theorem IsMissingAtRandom.ofReal_mul_le_of_le_mul_abs_integral_aipwScore_sub
    {p q : ℝ≥0∞} [p.HolderConjugate q] [IsFiniteMeasure Q]
    (hmar : IsMissingAtRandom Q π₀) (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hm₀i : Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q)
    (hreg : ∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q)
    {m π : X → ℝ} (hπ : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1) Q)
    (hδ : 0 < δ) (hπδ : ∀ᵐ w ∂Q, δ ≤ π w.2.1)
    (hm : Integrable (fun w : Bool × X × ℝ ↦ m w.2.1) Q) {t ε : ℝ}
    (h : ε ≤ t * |∫ w, aipwScore m π (observe w) ∂Q - ∫ w, w.2.2 ∂Q|) :
    ENNReal.ofReal (δ * ε) ≤
      ENNReal.ofReal t * eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) q Q *
        eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) p Q := by
  have hbias := abs_integral_aipwScore_sub_le (p := p) (q := q) Q π₀ m₀ m π hmar hY hreg
    hm hπ δ hδ hπδ hm₀i
  have hδδ : ENNReal.ofReal δ * ENNReal.ofReal δ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hδ.le, mul_inv_cancel₀ hδ.ne', ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul hδ.le]
  grw [h, ENNReal.ofReal_mul' (abs_nonneg _), hbias]
  refine le_of_eq (Eq.trans ?_ (one_mul _))
  rw [← hδδ]
  ring

end TauCeti
