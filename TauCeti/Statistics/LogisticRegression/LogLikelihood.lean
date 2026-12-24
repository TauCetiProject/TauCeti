/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.SpecialFunctions.Log.Softplus
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# The logistic log-likelihood: concavity and the score equations

A labelled sample is a finite family `z : κ → E × Bool` of points `xᵢ = (z i).1` of a real inner
product space `E` with Boolean labels `(z i).2`. The logistic model gives the label `true` at `x`
the probability `sigmoid ⟪w, x⟫`, so it gives the observed label of `xᵢ` the probability
`sigmoid (yᵢ ⟪w, xᵢ⟫)`, where `yᵢ = labelSign (z i).2` is `1` or `-1`. The logarithm of the
probability of the whole sample is the log-likelihood
`ℓ(w) = -∑ᵢ log (1 + exp (-yᵢ ⟪w, xᵢ⟫))`; its negative is the empirical logistic loss times the
sample size.

Each term is the softplus function `s ↦ log (1 + exp s)`, which is strictly convex, composed with
a linear functional of `w`. Hence `ℓ` is concave, and it is strictly concave exactly when the
points `xᵢ` span `E`: a nonzero direction orthogonal to all of them leaves `ℓ` constant, while if
they span, every segment moves some `⟪w, xᵢ⟫` and the corresponding term is strictly convex along
it.

Since the softplus function has derivative `sigmoid`, the gradient of `ℓ` at `w` is
`∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) • xᵢ`, where `tᵢ = cond (z i).2 1 0` reads the label as `1` or `0`; the
two readings of the label are linked by `yᵢ sigmoid (-yᵢ s) = tᵢ - sigmoid s`. By concavity, the
maximizers of `ℓ` are exactly the solutions of the score equations: the points where this gradient
vanishes.

## Main definitions

* `TauCeti.Statistics.LogisticRegression.logLikelihood`: the logistic log-likelihood of a weight
  vector on a labelled sample.

## Main results

* `TauCeti.labelSign_mul_sigmoid_neg_mul`: `labelSign b * sigmoid (-(labelSign b * s))` is
  `cond b 1 0 - sigmoid s`.
* `TauCeti.Statistics.LogisticRegression.concaveOn_logLikelihood`: the log-likelihood is concave.
* `TauCeti.Statistics.LogisticRegression.strictConcaveOn_logLikelihood_iff`: it is strictly concave
  exactly when the sample points span the space; along a direction orthogonal to every sample point
  it is constant (`TauCeti.Statistics.LogisticRegression.logLikelihood_add_of_inner_eq_zero`).
* `TauCeti.Statistics.LogisticRegression.hasGradientAt_logLikelihood` and
  `TauCeti.Statistics.LogisticRegression.gradient_logLikelihood`: its gradient is
  `∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) • xᵢ`.
* `TauCeti.Statistics.LogisticRegression.forall_logLikelihood_le_iff`: `w` maximizes the
  log-likelihood exactly when this gradient vanishes at `w`.

## Implementation notes

The model has no separate intercept: a model with intercept is the case where one coordinate of
every sample point is `1`, and the statements here hold for every sample. The sample is indexed by
any finite type `κ`, and the feature space is any real inner product space; the gradient needs it
to be complete.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.3.2, (4.89)–(4.91),
  p. 206 (the gradient), and §4.3.3, (4.96)–(4.98), pp. 207–208 (the Hessian).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press, 2014, §9.3, (9.10), p. 127 (the logistic loss and its
  convexity).
-/

public section

noncomputable section

open Real Set Submodule
open scoped RealInnerProductSpace Gradient

namespace TauCeti

/-- The two readings of a Boolean label, the sign `labelSign b = ±1` and the target
`cond b 1 0`, are linked through the sigmoid: `y sigmoid (-y s) = t - sigmoid s`. -/
theorem labelSign_mul_sigmoid_neg_mul (b : Bool) (s : ℝ) :
    labelSign b * sigmoid (-(labelSign b * s)) = cond b 1 0 - sigmoid s := by
  cases b <;> simp [sigmoid_neg]

namespace Statistics.LogisticRegression

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]

/-- The logistic log-likelihood `ℓ(w) = -∑ᵢ log (1 + exp (-yᵢ ⟪w, xᵢ⟫))` of a weight vector `w`
on a labelled sample `z`, with points `xᵢ = (z i).1` and label signs `yᵢ = labelSign (z i).2`. It
is the logarithm of `∏ᵢ sigmoid (yᵢ ⟪w, xᵢ⟫)`, the probability that the logistic model
`P(Y = true | x) = sigmoid ⟪w, x⟫` gives to the observed labels. -/
def logLikelihood (z : κ → E × Bool) (w : E) : ℝ :=
  -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫)))

/-- The log-likelihood as a sum of softplus terms of the linear functionals
`w ↦ ⟪-yᵢ • xᵢ, w⟫`. -/
private theorem logLikelihood_eq_inner (z : κ → E × Bool) (w : E) :
    logLikelihood z w = -∑ i, log (1 + exp ⟪(-labelSign (z i).2) • (z i).1, w⟫) := by
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [real_inner_smul_left, real_inner_comm, neg_mul]

/-- The log-likelihood does not change along a direction `v` orthogonal to every sample point. -/
theorem logLikelihood_add_of_inner_eq_zero (z : κ → E × Bool) {v : E}
    (hv : ∀ i, ⟪v, (z i).1⟫ = 0) (w : E) : logLikelihood z (w + v) = logLikelihood z w := by
  simp only [logLikelihood, inner_add_left, hv, add_zero]

/-- The logistic log-likelihood is concave. -/
theorem concaveOn_logLikelihood (z : κ → E × Bool) : ConcaveOn ℝ univ (logLikelihood z) := by
  have h : ConvexOn ℝ univ fun w : E ↦ ∑ i, log (1 + exp ⟪(-labelSign (z i).2) • (z i).1, w⟫) :=
    convexOn_sum convex_univ fun i _ ↦
      strictConvexOn_log_one_add_exp.convexOn.comp_linearMap
        (innerSL ℝ ((-labelSign (z i).2) • (z i).1)).toLinearMap
  rw [funext (logLikelihood_eq_inner z)]
  exact h.neg

/-- The logistic log-likelihood is strictly concave exactly when the sample points span the
space. If they do not, the log-likelihood is constant along a nonzero direction orthogonal to all
of them. -/
theorem strictConcaveOn_logLikelihood_iff (z : κ → E × Bool) :
    StrictConcaveOn ℝ univ (logLikelihood z) ↔ span ℝ (range fun i ↦ (z i).1) = ⊤ := by
  constructor
  · intro h
    by_contra hne
    have : FiniteDimensional ℝ (span ℝ (range fun i ↦ (z i).1)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range _)
    have : CompleteSpace (span ℝ (range fun i ↦ (z i).1)) := FiniteDimensional.completeSpace ℝ _
    rw [← orthogonal_eq_bot_iff] at hne
    obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hne
    have hvi : ∀ i, ⟪v, (z i).1⟫ = 0 := fun i ↦ by
      rw [real_inner_comm]; exact mem_orthogonal_span_range_iff.1 hv i
    have key := h.2 (mem_univ 0) (mem_univ v) (Ne.symm hv0) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h₁ := logLikelihood_add_of_inner_eq_zero z hvi 0
    have h₂ := logLikelihood_add_of_inner_eq_zero z (v := (1 / 2 : ℝ) • v)
      (fun i ↦ by rw [real_inner_smul_left, hvi, mul_zero]) 0
    simp only [zero_add, smul_zero, smul_eq_mul] at h₁ h₂ key
    rw [h₁, h₂] at key
    linarith
  · intro hspan
    refine ⟨convex_univ, fun w _ w' _ hww' a b ha hb hab ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, ⟪(z i).1, w - w'⟫ ≠ 0 := by
      by_contra! H
      have hmem := mem_orthogonal_span_range_iff.2 H
      rw [hspan, top_orthogonal_eq_bot, mem_bot, sub_eq_zero] at hmem
      exact hww' hmem
    set u : κ → E := fun j ↦ (-labelSign (z j).2) • (z j).1 with hu
    have hne : ⟪u i, w⟫ ≠ ⟪u i, w'⟫ := by
      rw [Ne, ← sub_eq_zero, ← inner_sub_right, hu, real_inner_smul_left]
      exact mul_ne_zero (neg_ne_zero.2 (labelSign_ne_zero _)) hi
    have hlt : ∑ j, log (1 + exp ⟪u j, a • w + b • w'⟫) <
        ∑ j, (a * log (1 + exp ⟪u j, w⟫) + b * log (1 + exp ⟪u j, w'⟫)) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact strictConvexOn_log_one_add_exp.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact strictConvexOn_log_one_add_exp.2 (mem_univ _) (mem_univ _) hne ha hb hab
    simp only [logLikelihood_eq_inner, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlt
    linarith

variable [CompleteSpace E]

/-- **The gradient of the logistic log-likelihood.** At `w` it is
`∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) • xᵢ`, where `tᵢ = cond (z i).2 1 0` reads the label as `1` or `0`. -/
theorem hasGradientAt_logLikelihood (z : κ → E × Bool) (w : E) :
    HasGradientAt (logLikelihood z)
      (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1) w := by
  set u : κ → E := fun j ↦ (-labelSign (z j).2) • (z j).1 with hu
  have h : HasFDerivAt (fun v ↦ -∑ i, log (1 + exp ⟪u i, v⟫))
      (-∑ i, sigmoid ⟪u i, w⟫ • innerSL ℝ (u i)) w :=
    (HasFDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_log_one_add_exp _).comp_hasFDerivAt w (innerSL ℝ (u i)).hasFDerivAt).neg
  rw [← funext (logLikelihood_eq_inner z)] at h
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [hu, neg_smul, inner_neg_left, real_inner_smul_left, map_neg, map_smul, smul_neg,
    Finset.sum_neg_distrib, neg_neg, sum_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, map_sum,
    InnerProductSpace.toDual_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm w, ← labelSign_mul_sigmoid_neg_mul]
  ring

/-- The gradient of the logistic log-likelihood at `w` is `∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) • xᵢ`. -/
theorem gradient_logLikelihood (z : κ → E × Bool) (w : E) :
    ∇ (logLikelihood z) w = ∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1 :=
  (hasGradientAt_logLikelihood z w).gradient

/-- **The score equations.** A weight vector `w` maximizes the logistic log-likelihood exactly
when the gradient `∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) • xᵢ` vanishes at `w`. -/
theorem forall_logLikelihood_le_iff (z : κ → E × Bool) (w : E) :
    (∀ v, logLikelihood z v ≤ logLikelihood z w) ↔
      ∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1 = 0 := by
  rw [← gradient_logLikelihood, (concaveOn_logLikelihood z).gradient_eq_zero_iff_isMaxOn
    Filter.univ_mem (hasGradientAt_logLikelihood z w).differentiableAt, isMaxOn_iff]
  simp

end Statistics.LogisticRegression

end TauCeti
