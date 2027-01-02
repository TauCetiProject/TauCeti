/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Rademacher.Bounded
public import TauCeti.Statistics.Learning.Risk.Margin
import TauCeti.Statistics.Learning.Rademacher.Symmetrization

/-!
# The margin bound

Let `f : T → X → ℝ` be a pointwise separable class of measurable scores, `P` a probability measure
on the labelled points `X × Bool`, and `z` an i.i.d. sample of size `n ≥ 1` from `P`. Write
`R̂(z)` for the empirical Rademacher complexity of the class on the features `(z i).1` of the
sample. For a margin parameter `ρ ≥ 0` and `δ > 0`, the margin error `P(Y f_t(X) ≤ 0)` of every
member is bounded by its empirical margin loss:

* with probability at least `1 - δ`, for all `t`,
  `marginError P (f t) ≤ empiricalMarginLoss ρ (f t) z + (2 / ρ) E R̂ + √(log (1 / δ) / (2 n))`,
  when the class has an integrable envelope;
* with probability at least `1 - δ`, for all `t`,
  `marginError P (f t) ≤ empiricalMarginLoss ρ (f t) z + (2 / ρ) R̂(z) + 3 √(log (2 / δ) / (2 n))`,
  when the class is bounded at almost every point.

The ramp loss `TauCeti.rampLoss ρ` is `|ρ|⁻¹`-Lipschitz, so Talagrand's contraction inequality
`TauCeti.empiricalRademacherComplexity_comp_le` bounds the empirical Rademacher complexity of the
class of ramp losses of the margins by `|ρ|⁻¹ R̂(z)`, the labels being absorbed by the symmetry of
the Rademacher signs. The margin bound is the one-sided Rademacher bound for this class, with
values in `[0, 1]`, together with `TauCeti.marginError_le_integral_rampLoss`. For `ρ = 0` the
empirical margin loss is `1` and the bounds are trivial.

## Main results

* `TauCeti.empiricalRademacherComplexity_rampLoss_le`: the contraction bound for the class of
  ramp losses.
* `MeasureTheory.Measure.measureReal_exists_add_integral_lt_marginError_le`: the margin bound with
  the expected complexity, for a class with an integrable envelope.
* `MeasureTheory.Measure.measureReal_exists_add_lt_marginError_le`: the margin bound with the
  empirical complexity of the sample, for a class bounded at almost every point.
* `MeasureTheory.Measure.marginError_le_empiricalMarginLoss`: both bounds for a uniformly bounded
  class.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018: Thm. 5.8, p. 94, with the proof on pp. 94–95.

The proof of the margin bound with the expected complexity follows B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Generalization/Margin.lean`
(`measure_margin_generalization_error_le`, for finite classes of bounded scores): contraction for
the ramp losses, the one-sided deviation bound, and the comparison of the margin error with the
ramp risk.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {T X : Type*} {n : ℕ}

/-- **Contraction for the margin losses.** For a class `f : T → X → ℝ` of scores and a labelled
sample `z : Fin n → X × Bool`, the class of ramp losses `rampLoss ρ (labelSign y * f t x)` of the
margins has empirical Rademacher complexity at most `|ρ|⁻¹` times the complexity of `f` on the
features `(z i).1` of the sample. -/
theorem empiricalRademacherComplexity_rampLoss_le (f : T → X → ℝ) (ρ : ℝ)
    (z : Fin n → X × Bool) :
    empiricalRademacherComplexity (fun t w ↦ rampLoss ρ (labelSign w.2 * f t w.1)) z ≤
      ((|ρ|⁻¹ : ℝ) : EReal) * empiricalRademacherComplexity f fun i ↦ (z i).1 := by
  have h := empiricalRademacherComplexity_comp_le (fun t (w : X × Bool) ↦ labelSign w.2 * f t w.1)
    (fun _ ↦ rampLoss ρ) ‖ρ‖₊⁻¹ (fun _ ↦ lipschitzWith_rampLoss ρ) z
  rwa [empiricalRademacherComplexity_labelSign_mul (fun t (w : X × Bool) ↦ f t w.1) Prod.snd,
    empiricalRademacherComplexity_comp_right, NNReal.coe_inv, coe_nnNorm,
    Real.norm_eq_abs] at h

/-- The contraction bound for the ramp losses in real values: for a class of scores bounded at
every point of the sample, the complexity of the class of ramp losses is at most `|ρ|⁻¹` times that
of the class. -/
private theorem toReal_empiricalRademacherComplexity_rampLoss_le {f : T → X → ℝ} (ρ : ℝ)
    {z : Fin n → X × Bool} (hf : ∀ i, BddAbove (range fun t ↦ |f t (z i).1|)) :
    (empiricalRademacherComplexity (fun t w ↦ rampLoss ρ (labelSign w.2 * f t w.1)) z).toReal ≤
      |ρ|⁻¹ * (empiricalRademacherComplexity f fun i ↦ (z i).1).toReal := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have h := empiricalRademacherComplexity_rampLoss_le f ρ z
  rw [← coe_toReal_empiricalRademacherComplexity hf,
    ← coe_toReal_empiricalRademacherComplexity fun i ↦ ⟨1, forall_mem_range.2 fun t ↦
      abs_rampLoss_le_one ρ (labelSign (z i).2 * f t (z i).1)⟩, ← EReal.coe_mul] at h
  exact EReal.coe_le_coe_iff.1 h

variable {f : T → X → ℝ}

/-- The ramp losses of the margins of a pointwise separable class form a pointwise separable
class. -/
private theorem isPointwiseSeparable_rampLoss (hsep : IsPointwiseSeparable f) (ρ : ℝ) :
    IsPointwiseSeparable fun t (w : X × Bool) ↦ rampLoss ρ (labelSign w.2 * f t w.1) :=
  hsep.comp (g := fun (w : X × Bool) u ↦ rampLoss ρ (labelSign w.2 * u)) (fun _ ↦ by fun_prop)
    Prod.fst

variable [MeasurableSpace X] {ρ δ : ℝ}

/-- A member whose margin error exceeds its empirical margin loss by more than `c` makes the
largest deviation of the ramp risks from the empirical margin losses exceed `c`. -/
private theorem lt_iSup_integral_rampLoss_sub_empiricalMean (P : Measure (X × Bool))
    [IsFiniteMeasure P] (hf : ∀ t, Measurable (f t)) (hρ : 0 ≤ ρ) {z : Fin n → X × Bool}
    {c : ℝ} {t : T} (h : empiricalMarginLoss ρ (f t) z + c < marginError P (f t)) :
    c < ⨆ t, (∫ w, rampLoss ρ (labelSign w.2 * f t w.1) ∂P -
      empiricalMean (fun w ↦ rampLoss ρ (labelSign w.2 * f t w.1)) z) := by
  have hbdd : BddAbove (range fun t ↦ ∫ w, rampLoss ρ (labelSign w.2 * f t w.1) ∂P -
      empiricalMean (fun w ↦ rampLoss ρ (labelSign w.2 * f t w.1)) z) := by
    refine ⟨1 * P.real univ, forall_mem_range.2 fun t ↦ ?_⟩
    rw [← empiricalMarginLoss_eq_empiricalMean]
    refine (sub_le_self _ (empiricalMarginLoss_nonneg _ _ _)).trans ((Real.le_norm_self _).trans
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun w ↦ ?_)))
    exact (Real.norm_eq_abs _).trans_le (abs_rampLoss_le_one _ _)
  refine lt_of_lt_of_le ?_ (le_ciSup hbdd t)
  rw [← empiricalMarginLoss_eq_empiricalMean]
  linarith [marginError_le_integral_rampLoss P (hf t) hρ]

/-- **The margin bound with the empirical complexity.** Let `f` be a pointwise separable class of
measurable scores and `P` a probability measure on the labelled points, such that the class is
bounded at `P`-almost every point, and let `ρ ≥ 0` and `δ > 0`. For an i.i.d. sample `z` of size
`n ≥ 1` from `P`, with probability at least `1 - δ` every member has
margin error at most `empiricalMarginLoss ρ (f t) z + (2 / ρ) R̂(z) + 3 √(log (2 / δ) / (2 n))`,
where `R̂(z)` is the empirical Rademacher complexity of the class on the features of the sample. -/
theorem _root_.MeasureTheory.Measure.measureReal_exists_add_lt_marginError_le
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) (hbdd : ∀ᵐ w ∂P, BddAbove (range fun t ↦ |f t w.1|))
    (hρ : 0 ≤ ρ) (hn : 0 < n) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ t,
      empiricalMarginLoss ρ (f t) z +
          2 / ρ * (empiricalRademacherComplexity f fun i ↦ (z i).1).toReal +
            3 * √(Real.log (2 / δ) / (2 * n)) <
        marginError P (f t)} ≤ δ := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simpa using hδ.le
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (P.measureReal_lt_iSup_integral_sub_empiricalMean_le (n := n)
      (isPointwiseSeparable_rampLoss hsep ρ) (fun t ↦ by fun_prop)
      (fun t w ↦ rampLoss_mem_Icc ρ _) hn hδ)
  filter_upwards [ae_all_iff.2 fun _ : Fin n ↦ Measure.tendsto_eval_ae_ae.eventually hbdd] with z hz
  rintro ⟨t, ht⟩
  rw [add_assoc] at ht
  refine lt_of_le_of_lt ?_ (lt_iSup_integral_rampLoss_sub_empiricalMean P hf hρ ht)
  have hR := toReal_empiricalRademacherComplexity_rampLoss_le ρ hz
  rw [abs_of_nonneg hρ] at hR
  rw [sub_zero, mul_one, div_eq_mul_inv 2 ρ, mul_assoc]
  gcongr

/-- **The margin bound with the expected complexity.** Let `f` be a pointwise separable class of
measurable scores and `P` a probability measure on the labelled points, such that the class has a
`P`-integrable envelope `F`, and let `ρ ≥ 0` and `δ > 0`. For an i.i.d. sample `z` of size `n ≥ 1`
from `P`, with probability at least `1 - δ` every member has margin error at most
`empiricalMarginLoss ρ (f t) z + (2 / ρ) E R̂ + √(log (1 / δ) / (2 n))`, where `E R̂` is the
expected empirical Rademacher complexity of the class on the features of the sample. -/
theorem _root_.MeasureTheory.Measure.measureReal_exists_add_integral_lt_marginError_le
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) {F : X × Bool → ℝ} (hF : Integrable F P)
    (hfF : ∀ᵐ w ∂P, ∀ t, |f t w.1| ≤ F w) (hρ : 0 ≤ ρ) (hn : 0 < n) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ t,
      empiricalMarginLoss ρ (f t) z +
          2 / ρ * ∫ z', (empiricalRademacherComplexity f fun i ↦ (z' i).1).toReal
            ∂(Measure.pi fun _ : Fin n ↦ P) + √(Real.log (1 / δ) / (2 * n)) <
        marginError P (f t)} ≤ δ := by
  have hsep' := isPointwiseSeparable_rampLoss hsep ρ
  have hm (t : T) : Measurable fun w : X × Bool ↦ rampLoss ρ (labelSign w.2 * f t w.1) := by
    fun_prop
  -- the contraction bound, integrated over the sample
  have hR : ∫ z, (empiricalRademacherComplexity
        (fun t (w : X × Bool) ↦ rampLoss ρ (labelSign w.2 * f t w.1)) z).toReal
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      ρ⁻¹ * ∫ z, (empiricalRademacherComplexity f fun i ↦ (z i).1).toReal
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
    have hRf := (hsep.of_forall_tendsto (g := fun t (w : X × Bool) ↦ f t w.1)
      fun _ _ h w ↦ h w.1).integrable_toReal_empiricalRademacherComplexity (n := n)
        (fun t ↦ ((hf t).comp measurable_fst).aemeasurable) hF hfF
    simp only [empiricalRademacherComplexity_comp_right] at hRf
    rw [← integral_const_mul]
    refine integral_mono_ae (hsep'.integrable_toReal_empiricalRademacherComplexity
      (fun t ↦ (hm t).aemeasurable)
      (integrable_const 1) (ae_of_all _ fun w t ↦ abs_rampLoss_le_one _ _)) (hRf.const_mul _) ?_
    filter_upwards
      [ae_all_iff.2 fun _ : Fin n ↦ Measure.tendsto_eval_ae_ae.eventually hfF] with z hz
    simpa only [abs_of_nonneg hρ] using toReal_empiricalRademacherComplexity_rampLoss_le ρ
      fun i ↦ ⟨F (z i), forall_mem_range.2 (hz i)⟩
  have hE := P.integral_iSup_integral_sub_empiricalMean_le hsep' hm
    (fun t w ↦ rampLoss_mem_Icc ρ _) hn
  refine (measureReal_mono ?_).trans
    (P.measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le (n := n) hsep' hm
      (fun t w ↦ rampLoss_mem_Icc ρ _) zero_le_one hδ)
  rintro z ⟨t, ht⟩
  rw [add_assoc] at ht
  refine lt_of_le_of_lt ?_ (lt_iSup_integral_rampLoss_sub_empiricalMean P hf hρ ht)
  rw [sub_zero, one_mul, div_eq_mul_inv 2 ρ, mul_assoc]
  gcongr
  exact hE.trans (by gcongr)

/-- **The margin bound.** For a pointwise separable class of measurable scores bounded by `M`,
`ρ ≥ 0`, `δ > 0` and an i.i.d. sample `z` of size `n ≥ 1` from a probability measure `P`, each of
the following holds with probability at least `1 - δ` for all members at once: the margin error is
at most the empirical margin loss plus `(2 / ρ) E R̂ + √(log (1 / δ) / (2 n))`, with the expected
empirical Rademacher complexity on the features of the sample; and it is at most the empirical
margin loss plus `(2 / ρ) R̂(z) + 3 √(log (2 / δ) / (2 n))`, with the complexity on the sample
itself. -/
theorem _root_.MeasureTheory.Measure.marginError_le_empiricalMarginLoss
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) {M : ℝ} (hM : ∀ t x, |f t x| ≤ M) (hρ : 0 ≤ ρ) (hn : 0 < n)
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ t,
        empiricalMarginLoss ρ (f t) z +
            2 / ρ * ∫ z', (empiricalRademacherComplexity f fun i ↦ (z' i).1).toReal
              ∂(Measure.pi fun _ : Fin n ↦ P) + √(Real.log (1 / δ) / (2 * n)) <
          marginError P (f t)} ≤ δ ∧
      (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ t,
        empiricalMarginLoss ρ (f t) z +
            2 / ρ * (empiricalRademacherComplexity f fun i ↦ (z i).1).toReal +
              3 * √(Real.log (2 / δ) / (2 * n)) <
          marginError P (f t)} ≤ δ :=
  ⟨P.measureReal_exists_add_integral_lt_marginError_le hsep hf (integrable_const M)
    (ae_of_all _ fun w t ↦ hM t w.1) hρ hn hδ,
    P.measureReal_exists_add_lt_marginError_le hsep hf
      (ae_of_all _ fun w ↦ ⟨M, forall_mem_range.2 (hM · w.1)⟩) hρ hn hδ⟩

end TauCeti
