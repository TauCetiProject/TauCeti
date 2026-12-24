/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Variational.FirstVariation

/-!
# The logistic log-likelihood: concavity and the score equations

Logistic regression models the probability of the label `true` at a feature vector `x` as
`sigmoid ⟪w, x⟫` for a weight vector `w`. For a labelled sample `z : Fin n → E × Bool` with
points `xᵢ = (z i).1` and signs `yᵢ = labelSign (z i).2`, the probability that this model gives
to the observed labels is `∏ᵢ sigmoid (yᵢ ⟪w, xᵢ⟫)`, and its logarithm is the logistic
log-likelihood
`logLikelihood z w = -∑ᵢ log (1 + exp (-(yᵢ ⟪w, xᵢ⟫)))`.
Its negative is the empirical logistic loss of the sample, times `n`.

The feature space `E` is any real inner product space. A model with an intercept is the case
where one coordinate of every sample point is `1`, so no separate intercept is carried.

This file proves that the log-likelihood is concave, and that it is strictly concave exactly
when the sample points span `E`. Concavity comes from the strict convexity of
`s ↦ log (1 + exp s)` (`Real.strictConvexOn_log_one_add_exp`) composed with the linear forms
`w ↦ -(yᵢ ⟪w, xᵢ⟫)`. If the points span, two distinct weight vectors differ on some `xᵢ`, and that
term is strictly convex along the segment between them. If they do not span, a nonzero vector `v`
orthogonal to every point exists, and the log-likelihood is constant along the direction `v`
(`logLikelihood_add_of_forall_inner_eq_zero`). This invariance and the strict concavity are what
existence and uniqueness of the maximum-likelihood estimate rest on.

On a complete space the log-likelihood has the gradient `∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) xᵢ`, where
`tᵢ = cond (z i).2 1 0` reads the label as `1` or `0`; the two readings of a label are linked by
`yᵢ sigmoid (-(yᵢ s)) = tᵢ - sigmoid s`. Since the log-likelihood is concave, its maximizers are
exactly the solutions of the score equations, the zeros of this gradient.

## Main definitions

* `TauCeti.Statistics.DiscriminantAnalysis.logLikelihood z w`: the logistic log-likelihood of the
  weight vector `w` on the labelled sample `z`.

## Main results

* `logLikelihood_eq_sum_log_sigmoid`: the log-likelihood is `∑ᵢ log (sigmoid (yᵢ ⟪w, xᵢ⟫))`.
* `logLikelihood_zero`: its value `-(n log 2)` at `w = 0`.
* `logLikelihood_add_of_forall_inner_eq_zero`: it is invariant under adding a vector orthogonal
  to every sample point.
* `concaveOn_logLikelihood`: it is concave.
* `strictConcaveOn_logLikelihood_iff`: it is strictly concave exactly when the sample points span
  the feature space.
* `hasGradientAt_logLikelihood`: its gradient `∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) xᵢ`.
* `isMaxOn_logLikelihood_iff`: the score equations; `w` is a maximizer exactly when the gradient
  vanishes at `w`.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.3.2, (4.91), p. 206, for
  the gradient of the negative log-likelihood, and §4.3.3, (4.96)–(4.98), pp. 207–208, for its
  Hessian `∑ᵢ σᵢ (1 - σᵢ) xᵢ xᵢᵀ`. Bishop states that this Hessian is positive definite with no
  hypothesis on the data; it is so only when the points span, which is the hypothesis of the
  strict concavity criterion here.
* S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning* (2014), §9.3, (9.10), p. 127,
  for the logistic loss and its convexity.
-/

public section

noncomputable section

open Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The logistic log-likelihood `-∑ᵢ log (1 + exp (-(yᵢ ⟪w, xᵢ⟫)))` of a weight vector `w` on a
labelled sample `z`, with points `xᵢ = (z i).1` and signs `yᵢ = labelSign (z i).2`. It is the
logarithm of the probability `∏ᵢ sigmoid (yᵢ ⟪w, xᵢ⟫)` that the model
`P(label = true | x) = sigmoid ⟪w, x⟫` gives to the observed labels
(`logLikelihood_eq_sum_log_sigmoid`). -/
def logLikelihood (z : Fin n → E × Bool) (w : E) : ℝ :=
  -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫)))

/-- The defining formula of `logLikelihood`. -/
theorem logLikelihood_def (z : Fin n → E × Bool) (w : E) :
    logLikelihood z w = -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫))) :=
  (rfl)

/-- The logistic log-likelihood is the sum of the logarithms of the probabilities
`sigmoid (yᵢ ⟪w, xᵢ⟫)` that the logistic model gives to the observed labels. -/
theorem logLikelihood_eq_sum_log_sigmoid (z : Fin n → E × Bool) (w : E) :
    logLikelihood z w = ∑ i, log (sigmoid (labelSign (z i).2 * ⟪w, (z i).1⟫)) := by
  simp [logLikelihood_def, sigmoid_def, log_inv]

/-- At the zero weight vector every label has probability `1 / 2`, so the log-likelihood is
`-(n log 2)`. -/
@[simp]
theorem logLikelihood_zero (z : Fin n → E × Bool) : logLikelihood z 0 = -(n * log 2) := by
  simp [logLikelihood_def, one_add_one_eq_two]

/-- The log-likelihood does not change when a vector orthogonal to every sample point is added
to the weight vector. -/
theorem logLikelihood_add_of_forall_inner_eq_zero (z : Fin n → E × Bool) {v : E}
    (hv : ∀ i, ⟪v, (z i).1⟫ = 0) (w : E) : logLikelihood z (w + v) = logLikelihood z w := by
  simp [logLikelihood_def, inner_add_left, hv]

/-- The argument of a term of the log-likelihood is linear in the weight vector. -/
private theorem neg_mul_inner_add_smul (y : ℝ) (x w w' : E) (a b : ℝ) :
    -(y * ⟪a • w + b • w', x⟫) = a • -(y * ⟪w, x⟫) + b • -(y * ⟪w', x⟫) := by
  simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

/-- A term of the negative log-likelihood is convex in the weight vector. -/
private theorem log_one_add_exp_neg_mul_inner_le (y : ℝ) (x w w' : E) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    log (1 + exp (-(y * ⟪a • w + b • w', x⟫))) ≤
      a * log (1 + exp (-(y * ⟪w, x⟫))) + b * log (1 + exp (-(y * ⟪w', x⟫))) := by
  rw [neg_mul_inner_add_smul]
  exact strictConvexOn_log_one_add_exp.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab

/-- A term of the negative log-likelihood is strictly convex along a segment on whose end points
the inner products with the sample point differ. -/
private theorem log_one_add_exp_neg_mul_inner_lt {y : ℝ} (hy : y ≠ 0) (x : E) {w w' : E}
    (hww' : ⟪w, x⟫ ≠ ⟪w', x⟫) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    log (1 + exp (-(y * ⟪a • w + b • w', x⟫))) <
      a * log (1 + exp (-(y * ⟪w, x⟫))) + b * log (1 + exp (-(y * ⟪w', x⟫))) := by
  rw [neg_mul_inner_add_smul]
  refine strictConvexOn_log_one_add_exp.2 (mem_univ _) (mem_univ _) ?_ ha hb hab
  rwa [Ne, neg_inj, mul_right_inj' hy]

/-- The logistic log-likelihood is concave. -/
theorem concaveOn_logLikelihood (z : Fin n → E × Bool) :
    ConcaveOn ℝ univ (logLikelihood z) := by
  refine ⟨convex_univ, fun w _ w' _ a b ha hb hab => ?_⟩
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    log_one_add_exp_neg_mul_inner_le (labelSign (z i).2) (z i).1 w w' ha hb hab
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [logLikelihood_def, smul_eq_mul]
  linarith

/-- The logistic log-likelihood is strictly concave exactly when the sample points span the
feature space. Without spanning, it is constant along every direction orthogonal to the points
(`logLikelihood_add_of_forall_inner_eq_zero`). -/
theorem strictConcaveOn_logLikelihood_iff (z : Fin n → E × Bool) :
    StrictConcaveOn ℝ univ (logLikelihood z) ↔
      Submodule.span ℝ (range fun i ↦ (z i).1) = ⊤ := by
  set K := Submodule.span ℝ (range fun i ↦ (z i).1)
  constructor
  · intro h
    by_contra hK
    have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range _)
    obtain ⟨v, hvK, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.1 hK)
    have hv (c : ℝ) (i : Fin n) : ⟪c • v, (z i).1⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_comm,
        (Submodule.mem_orthogonal K v).1 hvK _ (Submodule.subset_span (mem_range_self i)),
        mul_zero]
    have hconst (c : ℝ) : logLikelihood z (c • v) = logLikelihood z 0 := by
      simpa using logLikelihood_add_of_forall_inner_eq_zero z (hv c) 0
    have hlt := h.2 (mem_univ 0) (mem_univ v) hv0.symm (one_half_pos (α := ℝ))
      (one_half_pos (α := ℝ)) (add_halves 1)
    rw [smul_zero, zero_add, hconst, smul_eq_mul, smul_eq_mul,
      show logLikelihood z v = logLikelihood z 0 by simpa using hconst 1] at hlt
    linarith
  · intro hK
    refine ⟨convex_univ, fun w _ w' _ hww' a b ha hb hab => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, ⟪w, (z j).1⟫ ≠ ⟪w', (z j).1⟫ := by
      by_contra! H
      have hker : K ≤ LinearMap.ker (innerₛₗ ℝ (w - w')) :=
        Submodule.span_le.2 <| range_subset_iff.2 fun i => by
          simp [H i]
      rw [hK] at hker
      have := hker (Submodule.mem_top (x := w - w'))
      simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero, sub_eq_zero] at this
      exact hww' this
    have h := Finset.sum_lt_sum
      (fun i (_ : i ∈ Finset.univ) =>
        log_one_add_exp_neg_mul_inner_le (labelSign (z i).2) (z i).1 w w' ha.le hb.le hab)
      ⟨j, Finset.mem_univ j,
        log_one_add_exp_neg_mul_inner_lt (labelSign_ne_zero _) (z j).1 hj ha hb hab⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    simp only [logLikelihood_def, smul_eq_mul]
    linarith

/-! ### The score equations -/

/-- The two readings of a label, as the sign `y = labelSign b` and as the target `t = cond b 1 0`,
are linked by `y sigmoid (-(y s)) = t - sigmoid s`. -/
private theorem labelSign_mul_sigmoid_neg_mul (b : Bool) (s : ℝ) :
    labelSign b * sigmoid (-(labelSign b * s)) = cond b 1 0 - sigmoid s := by
  cases b <;> simp [sigmoid_neg]

/-- The derivative of a term of the negative log-likelihood. -/
private theorem hasFDerivAt_log_one_add_exp_neg_mul_inner (y : ℝ) (x w : E) :
    HasFDerivAt (fun w => log (1 + exp (-(y * ⟪w, x⟫))))
      ((sigmoid (-(y * ⟪w, x⟫)) * -y) • innerSL ℝ x) w := by
  have hl : HasFDerivAt (fun w : E => -(y * ⟪w, x⟫)) (-y • innerSL ℝ x) w := by
    convert ((innerSL ℝ x).hasFDerivAt (x := w)).const_mul (-y) using 1
    ext v
    simp [real_inner_comm]
  have h := (hasDerivAt_log_one_add_exp _).comp_hasFDerivAt w hl
  rw [smul_smul, Function.comp_def] at h
  exact h

/-- The derivative of the logistic log-likelihood at `w` is `v ↦ ⟪g, v⟫` for the vector
`g = ∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) xᵢ`, where `tᵢ = cond (z i).2 1 0` is `1` for the label `true` and
`0` for `false`. On a complete space `g` is the gradient (`hasGradientAt_logLikelihood`). -/
theorem hasFDerivAt_logLikelihood (z : Fin n → E × Bool) (w : E) :
    HasFDerivAt (logLikelihood z)
      (innerSL ℝ (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1)) w := by
  rw [show logLikelihood z = fun w =>
    -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫))) from funext (logLikelihood_def z)]
  convert (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    hasFDerivAt_log_one_add_exp_neg_mul_inner (labelSign (z i).2) (z i).1 w).neg using 1
  ext v
  simp only [map_sum, map_smul, sum_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, mul_neg,
    neg_smul, Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← labelSign_mul_sigmoid_neg_mul]
  ring

/-- The gradient of the logistic log-likelihood at `w` is `∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) xᵢ`, where
`tᵢ = cond (z i).2 1 0` is `1` for the label `true` and `0` for `false`: the residuals of the
fitted probabilities, weighted by the sample points. -/
theorem hasGradientAt_logLikelihood [CompleteSpace E] (z : Fin n → E × Bool) (w : E) :
    HasGradientAt (logLikelihood z)
      (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_logLikelihood z w using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **The score equations.** A weight vector maximizes the logistic log-likelihood exactly when
`∑ᵢ (tᵢ - sigmoid ⟪w, xᵢ⟫) xᵢ = 0` with `tᵢ = cond (z i).2 1 0`, that is, when the derivative
of the log-likelihood vanishes at `w`: the log-likelihood is concave, so its stationary points
are its maximizers. -/
theorem isMaxOn_logLikelihood_iff (z : Fin n → E × Bool) (w : E) :
    IsMaxOn (logLikelihood z) univ w ↔
      ∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1 = 0 := by
  have hf := hasFDerivAt_logLikelihood z w
  generalize (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1) = g at hf ⊢
  refine ⟨fun h => ?_, fun hg => ?_⟩
  · simpa using DFunLike.congr_fun ((h.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero hf) g
  · rw [hg, map_zero] at hf
    have hmin := (concaveOn_logLikelihood z).neg
      |>.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg (mem_univ w)
        hf.neg.hasFDerivWithinAt fun v _ => by simp
    simpa using hmin.neg

end TauCeti.Statistics.DiscriminantAnalysis
