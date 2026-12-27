/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Hinge
public import TauCeti.Statistics.Learning.SupportVectorMachine.Continuity
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Statistics.Learning.Stability.Average
import TauCeti.Statistics.Learning.SupportVectorMachine.Stability

-- Proof-only: the bound `‖f x‖ ≤ ‖f‖ |r|`, the unbiasedness of sample means, the bound of the
-- expected risk by the expected empirical risk under uniform stability, and the uniform stability
-- of the machine.

/-!
# The oracle inequality in expectation for the kernel support vector machine

Let `H` be a real reproducing-kernel Hilbert space of functions on a second-countable space `X`,
with a continuous scalar kernel `K(x, y) = RKHS.kernel H x y 1` bounded on the diagonal,
`‖K(x, x)‖ ≤ r²`. Let `P` be a probability law on `X × Bool` and `svm H λ S` the support vector
machine without offset trained on an i.i.d. sample `S` of `P` of size `n ≥ 1`, with `λ > 0`.
This file proves that the expected hinge risk of the machine is at most
`R(h) + λ ‖h‖² + r² / (λ n)` for every comparison function `h : H`, where `R` is the hinge risk
`surrogateRisk P hingeLoss`; the same bound holds for the expected misclassification risk of the
sign classifier of the machine.

The inequality splits the excess of the expected risk of the machine over the risk of `h` into
an approximation part `R(h)`, a regularization part `λ ‖h‖²` and an estimation part
`r² / (λ n)`. The last two tend to `0` along regularization parameters with `λₙ → 0` and
`n λₙ → ∞`, the setting of `TauCeti.tendsto_of_le_add_ofReal_tsub_iInf`.

The estimation part is the stability constant of the machine
(`TauCeti.abs_max_zero_one_sub_labelSign_mul_svm_update_sub_le`), which bounds the expected
risk by the expected empirical risk plus `r² / (λ n)`
(`MeasureTheory.Measure.lintegral_lintegral_le_lintegral_add_of_update_le`). The machine
minimizes the regularized empirical risk, so its empirical risk is at most that of `h` plus
`λ ‖h‖²`, and the empirical risk of the fixed `h` has expectation `R(h)`
(`TauCeti.lintegral_sum_comp_eval_div_card`). The measurability needed to integrate over samples
is `TauCeti.measurable_max_zero_one_sub_labelSign_mul_svm`. The risks are lower Lebesgue
integrals valued in `ℝ≥0∞`, so no integrability needs to be checked.

## Main results

* `TauCeti.lintegral_surrogateRisk_svm_le`: the oracle inequality for the hinge risk,
  `E R(svm H λ S) ≤ R(h) + λ ‖h‖² + r² / (λ n)`.
* `TauCeti.lintegral_classificationError_svm_le`: the same bound for the expected
  misclassification risk of `signClassifier (svm H λ S)`.
* `TauCeti.lintegral_surrogateRisk_svm_le_of_norm_le`: with `λ = r / (B √n)`, the expected hinge
  risk is at most `R(h) + 2 r B / √n` for every `h` with `‖h‖ ≤ B`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, Cor. 13.8, p. 179, and Cor. 15.7, p. 208, which state the inequality with the
  constant `2 ρ² / (λ m)` for `‖x‖ ≤ ρ`, and the choice of `λ` for a comparison of norm at
  most `B`.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, Prop. 14.4, p. 338, for the stability constant `r² / (λ n)`, which uses the
  strong convexity of both objectives and gives half the constant above.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype ι] [Nonempty ι] {lam r : ℝ}

/-- On every sample, the empirical hinge risk of the machine is at most the empirical hinge risk
of any `h : H` plus `λ ‖h‖²`, since the machine minimizes the regularized empirical risk. -/
private theorem sum_ofReal_svm_div_card_le (hlam : 0 < lam) (S : ι → X × Bool) (h : H) :
    (∑ i, ENNReal.ofReal (max 0 (1 - labelSign (S i).2 * svm H lam S (S i).1))) /
        Fintype.card ι ≤
      (∑ i, ENNReal.ofReal (max 0 (1 - labelSign (S i).2 * h (S i).1))) / Fintype.card ι +
        ENNReal.ofReal (lam * ‖h‖ ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- An average of `ENNReal.ofReal` of nonnegative reals is `ENNReal.ofReal` of their average.
  have hav (g : H) : (∑ i, ENNReal.ofReal (max 0 (1 - labelSign (S i).2 * g (S i).1))) /
      Fintype.card ι =
        ENNReal.ofReal ((∑ i, max 0 (1 - labelSign (S i).2 * g (S i).1)) / Fintype.card ι) := by
    rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_left _ _]
  have hmin : svmObjective H lam S (svm H lam S) ≤ svmObjective H lam S h :=
    (isMinOn_svmObjective_iff hlam S).2 rfl (mem_univ h)
  rw [svmObjective_def, svmObjective_def] at hmin
  rw [hav, hav, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖svm H lam S‖])

variable [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- **The oracle inequality in expectation.** For a continuous kernel with `‖K(x, x)‖ ≤ r²` on a
second-countable space, a probability law `P` on `X × Bool`, `λ > 0` and samples of size
`n ≥ 1`, the expected hinge risk of the support vector machine is at most
`R(h) + λ ‖h‖² + r² / (λ n)` for every `h : H`. -/
theorem lintegral_surrogateRisk_svm_le (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2)
    (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hlam : 0 < lam) (h : H) :
    ∫⁻ S, surrogateRisk P hingeLoss (svm H lam S) ∂Measure.pi (fun _ : ι ↦ P) ≤
      surrogateRisk P hingeLoss h +
        ENNReal.ofReal (lam * ‖h‖ ^ 2 + r ^ 2 / (lam * Fintype.card ι)) := by
  classical
  set π := Measure.pi fun _ : ι ↦ P
  -- The hinge loss of the machine trained on `S` at the labelled point `z`.
  set L : (ι → X × Bool) → X × Bool → ℝ≥0∞ :=
    fun S z ↦ ENNReal.ofReal (max 0 (1 - labelSign z.2 * svm H lam S z.1)) with hL_def
  -- The hinge loss of the fixed comparison function `h`.
  set g : X × Bool → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max 0 (1 - labelSign z.2 * h z.1))
  have hL : Measurable (Function.uncurry L) :=
    (measurable_max_zero_one_sub_labelSign_mul_svm hK hlam).ennreal_ofReal
  have hg : Measurable g :=
    (measurable_const.max (measurable_const.sub ((measurable_labelSign.comp measurable_snd).mul
      ((RKHS.continuous_of_continuous_kernel hK h).measurable.comp
        measurable_fst)))).ennreal_ofReal
  -- Uniform stability: replacing one sample point raises the loss there by at most `r² / (λ n)`.
  have hβ (S : ι → X × Bool) (i : ι) (z : X × Bool) :
      L (Function.update S i z) (S i) ≤ L S (S i) +
        ENNReal.ofReal (r ^ 2 / (lam * Fintype.card ι)) := by
    have hs := (abs_le.1 (abs_max_zero_one_sub_labelSign_mul_svm_update_sub_le hlam hr S i z
      (S i))).2
    rw [mul_comm (Fintype.card ι : ℝ)] at hs
    rw [hL_def, ← ENNReal.ofReal_add (le_max_left _ _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ S, surrogateRisk P hingeLoss (svm H lam S) ∂π = ∫⁻ S, ∫⁻ z, L S z ∂P ∂π := by
        simp only [surrogateRisk_hingeLoss, hL_def]
    _ ≤ ∫⁻ S, (∑ i, L S (S i)) / Fintype.card ι ∂π +
          ENNReal.ofReal (r ^ 2 / (lam * Fintype.card ι)) :=
        Measure.lintegral_lintegral_le_lintegral_add_of_update_le P hL hβ
    _ ≤ ∫⁻ S, ((∑ i, g (S i)) / Fintype.card ι + ENNReal.ofReal (lam * ‖h‖ ^ 2)) ∂π +
          ENNReal.ofReal (r ^ 2 / (lam * Fintype.card ι)) := by
        gcongr with S
        exact sum_ofReal_svm_div_card_le hlam S h
    _ = surrogateRisk P hingeLoss h + ENNReal.ofReal (lam * ‖h‖ ^ 2) +
          ENNReal.ofReal (r ^ 2 / (lam * Fintype.card ι)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_sum_comp_eval_div_card hg.aemeasurable, surrogateRisk_hingeLoss]
    _ = surrogateRisk P hingeLoss h +
          ENNReal.ofReal (lam * ‖h‖ ^ 2 + r ^ 2 / (lam * Fintype.card ι)) := by
        rw [add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **The oracle inequality for the misclassification risk.** Under the hypotheses of
`TauCeti.lintegral_surrogateRisk_svm_le`, the expected misclassification risk of the sign
classifier of the support vector machine is at most `R(h) + λ ‖h‖² + r² / (λ n)` for every
`h : H`, where `R` is the hinge risk. -/
theorem lintegral_classificationError_svm_le
    (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2)
    (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hlam : 0 < lam) (h : H) :
    ∫⁻ S, ENNReal.ofReal (classificationError P (signClassifier (svm H lam S)))
        ∂Measure.pi (fun _ : ι ↦ P) ≤
      surrogateRisk P hingeLoss h +
        ENNReal.ofReal (lam * ‖h‖ ^ 2 + r ^ 2 / (lam * Fintype.card ι)) :=
  (lintegral_mono fun S ↦ ofReal_classificationError_signClassifier_le_surrogateRisk_hingeLoss P
    (RKHS.continuous_of_continuous_kernel hK (svm H lam S)).measurable).trans
      (lintegral_surrogateRisk_svm_le hK hr P hlam h)

/-- **The oracle inequality at the tuned regularization.** Under the hypotheses of
`TauCeti.lintegral_surrogateRisk_svm_le` with `r ≥ 0`, and for `B > 0`, the regularization
parameter `λ = r / (B √n)` makes the expected hinge risk of the support vector machine at most
`R(h) + 2 r B / √n` for every `h` with `‖h‖ ≤ B`. -/
theorem lintegral_surrogateRisk_svm_le_of_norm_le
    (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2) (hr0 : 0 ≤ r)
    (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    {B : ℝ} (hB : 0 < B) {h : H} (hh : ‖h‖ ≤ B) :
    ∫⁻ S, surrogateRisk P hingeLoss (svm H (r / (B * √(Fintype.card ι))) S)
        ∂Measure.pi (fun _ : ι ↦ P) ≤
      surrogateRisk P hingeLoss h + ENNReal.ofReal (2 * r * B / √(Fintype.card ι)) := by
  rcases hr0.eq_or_lt with rfl | hr0
  · -- For `r = 0` every element of `H` is the zero function, so both risks are that of `0`.
    have hz (g : H) : (g : X → ℝ) = 0 := funext fun x ↦ norm_le_zero_iff.1 (by
      simpa using RKHS.norm_apply_le_of_norm_kernel_le (hr x) g)
    simp only [hz, lintegral_const, measure_univ, mul_one]
    exact le_self_add
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine (lintegral_surrogateRisk_svm_le hK hr P (by positivity) h).trans ?_
  gcongr
  -- Write `n = s²` with `s = √n`; at `λ = r / (B s)` each error term is at most `r B / s`.
  set s := √(Fintype.card ι : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hn
  have hns : (Fintype.card ι : ℝ) = s * s := (Real.mul_self_sqrt hn.le).symm
  have hreg : r / (B * s) * ‖h‖ ^ 2 ≤ r * B / s := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hs]
    have : ‖h‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hh 2
    nlinarith [mul_pos hr0 hs]
  have hest : r ^ 2 / (r / (B * s) * Fintype.card ι) = r * B / s := by
    rw [hns]
    field_simp
  rw [hest, show 2 * r * B / s = r * B / s + r * B / s by ring]
  gcongr

end TauCeti
