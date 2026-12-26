/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Variational.FirstVariation

/-!
# The logistic log-likelihood: concavity, score equations and complete separation

The logistic regression model for a feature vector `x` in a real inner product space `E` and a
Boolean label gives the label `true` the probability `σ(⟪w, x⟫)`, where `σ` is the logistic
sigmoid and `w ∈ E` is a weight vector. For a labelled sample `zᵢ = (xᵢ, bᵢ)`, `i ∈ κ`, with
signs `yᵢ = labelSign bᵢ`, the probability of the observed labels is `∏ᵢ σ(yᵢ ⟪w, xᵢ⟫)`, and its
logarithm is the logistic log-likelihood
`ℓ(w) = -∑ᵢ log (1 + exp (-yᵢ ⟪w, xᵢ⟫))`. Its negative is the empirical logistic loss times the
sample size.

This file proves the facts on which the theory of the maximum-likelihood estimate rests: `ℓ` is
concave, strictly concave exactly when the sample points span `E`, and its gradient is
`∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ` with `tᵢ = 1` for the label `true` and `0` for `false`, so that the
maximizers of `ℓ` are exactly the solutions of the score equations. It also describes the
supremum of `ℓ`: it is `0` exactly when some direction `b` separates the sample completely,
`0 < yᵢ ⟪b, xᵢ⟫` for every `i`, and otherwise `ℓ` never exceeds `-log 2`. A model with intercept
is the case where one coordinate of every sample point is `1`; nothing here assumes it.

The usual feature space is `EuclideanSpace ℝ ι`; the statements hold for any real inner product
space (complete, for the gradient), which also covers the span of the sample points.

## Main definitions

* `TauCeti.logisticLogLikelihood z w`: the logistic log-likelihood `ℓ(w)` of the sample `z`.

## Main results

* `TauCeti.logisticLogLikelihood_eq_sum_log_sigmoid`: `ℓ(w) = ∑ᵢ log σ(yᵢ ⟪w, xᵢ⟫)`.
* `TauCeti.logisticLogLikelihood_add_of_forall_inner_eq_zero`: `ℓ` is invariant under adding a
  vector orthogonal to every sample point.
* `TauCeti.concaveOn_logisticLogLikelihood`: `ℓ` is concave.
* `TauCeti.strictConcaveOn_logisticLogLikelihood_iff`: `ℓ` is strictly concave exactly when the
  sample points span the space.
* `TauCeti.tendsto_logisticLogLikelihood_smul_atTop`: along a completely separating direction,
  `ℓ` tends to `0`.
* `TauCeti.logisticLogLikelihood_le_neg_log_two`: if `w` misclassifies or is undecided on some
  sample point, `ℓ(w) ≤ -log 2`; so without complete separation, `ℓ ≤ -log 2`.
* `TauCeti.sSup_range_logisticLogLikelihood_eq_zero_iff`: the supremum of `ℓ` is `0` exactly
  under complete separation.
* `TauCeti.hasFDerivAt_logisticLogLikelihood`: the derivative of `ℓ` at `w` is the inner product
  with the score `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ`.
* `TauCeti.hasGradientAt_logisticLogLikelihood`: the gradient of `ℓ` at `w` is
  `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ`.
* `TauCeti.isMaxOn_logisticLogLikelihood_iff`: `w` maximizes `ℓ` exactly when the score
  `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ` vanishes.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.3.2, (4.89)–(4.91)
  (the likelihood and its gradient, and the behaviour of the fit on separable data), and §4.3.3,
  (4.96)–(4.98) (the Hessian, whose semidefiniteness is the concavity of the log-likelihood).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, §9.3, (9.10) (the logistic loss and its convexity).
* E. J. Candès and P. Sur, *The phase transition for the existence of the maximum likelihood
  estimate in high-dimensional logistic regression*, arXiv:1804.09753, §1.1 (complete separation).
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logistic log-likelihood `ℓ(w) = -∑ᵢ log (1 + exp (-yᵢ ⟪w, xᵢ⟫))` of a weight vector `w`
on a labelled sample `zᵢ = (xᵢ, bᵢ)`, with `yᵢ = labelSign bᵢ`. It is the logarithm of the
probability `∏ᵢ σ(yᵢ ⟪w, xᵢ⟫)` that the model `P(label = true | x) = σ(⟪w, x⟫)` gives to the
observed labels (`TauCeti.logisticLogLikelihood_eq_sum_log_sigmoid`). -/
noncomputable def logisticLogLikelihood (z : κ → E × Bool) (w : E) : ℝ :=
  -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫)))

/-- The defining formula of `TauCeti.logisticLogLikelihood`. -/
theorem logisticLogLikelihood_def (z : κ → E × Bool) (w : E) :
    logisticLogLikelihood z w = -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫))) :=
  (rfl)

/-- The logistic log-likelihood is the sum of the logarithms of the probabilities
`σ(yᵢ ⟪w, xᵢ⟫)` that the model gives to the observed labels. -/
theorem logisticLogLikelihood_eq_sum_log_sigmoid (z : κ → E × Bool) (w : E) :
    logisticLogLikelihood z w = ∑ i, log (sigmoid (labelSign (z i).2 * ⟪w, (z i).1⟫)) := by
  simp [logisticLogLikelihood_def, sigmoid_def, Real.log_inv]

/-- The logistic log-likelihood of the empty sample is `0`. -/
@[simp]
theorem logisticLogLikelihood_of_isEmpty [IsEmpty κ] (z : κ → E × Bool) (w : E) :
    logisticLogLikelihood z w = 0 := by
  simp [logisticLogLikelihood_def]

/-- The logistic log-likelihood is nonpositive: it is the logarithm of a probability. -/
theorem logisticLogLikelihood_nonpos (z : κ → E × Bool) (w : E) :
    logisticLogLikelihood z w ≤ 0 := by
  rw [logisticLogLikelihood_def, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => log_nonneg (by linarith [exp_pos (-(labelSign (z i).2 *
    ⟪w, (z i).1⟫))])

/-- The logistic log-likelihood only sees the inner products of the weight vector with the sample
points: adding a vector `v` orthogonal to every sample point does not change it. -/
theorem logisticLogLikelihood_add_of_forall_inner_eq_zero (z : κ → E × Bool) (w : E) {v : E}
    (hv : ∀ i, ⟪v, (z i).1⟫ = 0) :
    logisticLogLikelihood z (w + v) = logisticLogLikelihood z w := by
  simp [logisticLogLikelihood_def, inner_add_left, hv]

/-! ### Concavity -/

/-- The negative of the logistic log-likelihood, written as a sum of softplus terms
`log (1 + exp (Lᵢ w))` of the linear scores `Lᵢ w = -yᵢ ⟪w, xᵢ⟫`. -/
private theorem neg_logisticLogLikelihood_eq (z : κ → E × Bool) :
    -logisticLogLikelihood z = fun w =>
      ∑ i, log (1 + exp (((-labelSign (z i).2) • (innerₗ E).flip (z i).1) w)) := by
  ext w
  simp only [Pi.neg_apply, logisticLogLikelihood_def, neg_neg, LinearMap.smul_apply,
    LinearMap.flip_apply, innerₗ_apply_apply, smul_eq_mul, neg_mul]

/-- The logistic log-likelihood is concave. -/
theorem concaveOn_logisticLogLikelihood (z : κ → E × Bool) :
    ConcaveOn ℝ univ (logisticLogLikelihood z) := by
  rw [← neg_convexOn_iff, neg_logisticLogLikelihood_eq]
  exact convexOn_sum convex_univ fun i _ => strictConvexOn_log_one_add_exp.convexOn.comp_linearMap _

/-- The logistic log-likelihood is strictly concave exactly when the sample points span the
space. (If they do not, `ℓ` is constant along a nonzero vector orthogonal to all of them, by
`TauCeti.logisticLogLikelihood_add_of_forall_inner_eq_zero`.) -/
theorem strictConcaveOn_logisticLogLikelihood_iff (z : κ → E × Bool) :
    StrictConcaveOn ℝ univ (logisticLogLikelihood z) ↔
      Submodule.span ℝ (range fun i => (z i).1) = ⊤ := by
  set K := Submodule.span ℝ (range fun i => (z i).1)
  refine ⟨fun h => ?_, fun hspan => ?_⟩
  · -- A nonzero vector `v` orthogonal to every sample point gives `ℓ 0 = ℓ v = ℓ (v / 2)`.
    have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range _)
    rw [← Submodule.orthogonal_eq_bot_iff]
    by_contra hK
    obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hv : ∀ (c : ℝ) i, ⟪c • v, (z i).1⟫ = 0 := fun c i => by
      rw [real_inner_smul_left, (Submodule.mem_orthogonal' K v).1 hvK _
        (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
    have hconst (c : ℝ) : logisticLogLikelihood z (c • v) = logisticLogLikelihood z 0 := by
      simpa using logisticLogLikelihood_add_of_forall_inner_eq_zero z 0 (hv c)
    have := h.2 (mem_univ 0) (mem_univ v) hv0.symm (one_half_pos (α := ℝ))
      (one_half_pos (α := ℝ)) (add_halves 1)
    rw [smul_zero, zero_add, hconst, ← one_smul ℝ v, hconst] at this
    simp only [smul_eq_mul] at this
    linarith
  · -- Every term is convex along a segment, and some term is strictly convex there.
    rw [← neg_strictConvexOn_iff, neg_logisticLogLikelihood_eq]
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, ⟪x, (z j).1⟫ ≠ ⟪y, (z j).1⟫ := by
      by_contra! h
      have hd : Dense (K : Set E) := by simp [K, hspan]
      exact hxy (hd.eq_of_inner_left_of_span (forall_mem_range.2 h))
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · simpa only [smul_eq_mul, Function.comp_apply] using
        (strictConvexOn_log_one_add_exp.convexOn.comp_linearMap _).2 (mem_univ x) (mem_univ y)
          ha.le hb.le hab
    · simpa only [map_add, map_smul, smul_eq_mul, LinearMap.smul_apply, LinearMap.flip_apply,
        innerₗ_apply_apply] using
        strictConvexOn_log_one_add_exp.2 (mem_univ _) (mem_univ _)
          (fun h => hj (mul_left_cancel₀ (neg_ne_zero.2 (labelSign_ne_zero (z j).2)) h)) ha hb hab

/-! ### Complete separation -/

/-- If `b` separates the sample completely, `0 < yᵢ ⟪b, xᵢ⟫` for every `i`, the logistic
log-likelihood tends to `0` along the ray through `b`: the fitted probabilities of the observed
labels all tend to `1`. -/
theorem tendsto_logisticLogLikelihood_smul_atTop (z : κ → E × Bool) {b : E}
    (hb : ∀ i, 0 < labelSign (z i).2 * ⟪b, (z i).1⟫) :
    Filter.Tendsto (fun t : ℝ => logisticLogLikelihood z (t • b)) Filter.atTop (nhds 0) := by
  have hterm (i : κ) : Filter.Tendsto
      (fun t : ℝ => log (1 + exp (-(labelSign (z i).2 * ⟪t • b, (z i).1⟫)))) Filter.atTop
      (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ => -(labelSign (z i).2 * ⟪t • b, (z i).1⟫))
        Filter.atTop Filter.atBot := by
      refine Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.tendsto_id.atTop_mul_const (hb i)).congr fun t => ?_)
      simp only [id, real_inner_smul_left]
      ring
    simpa using ((tendsto_exp_atBot.comp hlin).const_add 1).log (by norm_num)
  simpa [logisticLogLikelihood_def] using (tendsto_finsetSum Finset.univ fun i _ => hterm i).neg

/-- If `w` misclassifies some sample point, or is undecided on it, `yᵢ ⟪w, xᵢ⟫ ≤ 0`, the logistic
log-likelihood at `w` is at most `-log 2`, the log-likelihood of a single point on which the
model is undecided. In particular `ℓ ≤ -log 2` everywhere when no direction separates the sample
completely. -/
theorem logisticLogLikelihood_le_neg_log_two (z : κ → E × Bool) {w : E} {i : κ}
    (h : labelSign (z i).2 * ⟪w, (z i).1⟫ ≤ 0) :
    logisticLogLikelihood z w ≤ -log 2 := by
  -- The `i`-th term is at least `log 2`, and the other terms are nonnegative.
  set f : κ → ℝ := fun j => log (1 + exp (-(labelSign (z j).2 * ⟪w, (z j).1⟫)))
  have hf : ∀ j, 0 ≤ f j := fun j => log_nonneg (by linarith [exp_pos (-(labelSign (z j).2 *
    ⟪w, (z j).1⟫))])
  have hi : log 2 ≤ f i := log_le_log two_pos (by linarith [one_le_exp (neg_nonneg.2 h)])
  have := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  rw [logisticLogLikelihood_def]
  linarith

/-- **Complete separation.** The supremum of the logistic log-likelihood is `0` exactly when some
direction `b` separates the sample completely, `0 < yᵢ ⟪b, xᵢ⟫` for every `i`. Otherwise every `w`
fails on some sample point, so the supremum is at most `-log 2`
(`TauCeti.logisticLogLikelihood_le_neg_log_two`). -/
theorem sSup_range_logisticLogLikelihood_eq_zero_iff (z : κ → E × Bool) :
    sSup (range (logisticLogLikelihood z)) = 0 ↔
      ∃ b : E, ∀ i, 0 < labelSign (z i).2 * ⟪b, (z i).1⟫ := by
  refine ⟨fun hsup => ?_, fun ⟨b, hb⟩ => ?_⟩
  · by_contra h
    have hle : sSup (range (logisticLogLikelihood z)) ≤ -log 2 :=
      csSup_le (range_nonempty _) <| by
        rintro _ ⟨w, rfl⟩
        obtain ⟨i, hi⟩ := not_forall.1 (not_exists.1 h w)
        exact logisticLogLikelihood_le_neg_log_two z (not_lt.1 hi)
    linarith [log_pos (one_lt_two (α := ℝ))]
  · rw [sSup_range]
    exact iSup_eq_of_forall_le_of_tendsto (F := Filter.map (fun t : ℝ => t • b) Filter.atTop)
      (logisticLogLikelihood_nonpos z)
      (Filter.tendsto_map'_iff.2 (tendsto_logisticLogLikelihood_smul_atTop z hb))

/-! ### The score equations -/

/-- The identity linking the two readings of a label: with `y = labelSign b` and `t = 1` for
`b = true`, `t = 0` for `b = false`, `y σ(-y s) = t - σ(s)`. -/
theorem _root_.Bool.labelSign_mul_sigmoid_neg_mul (b : Bool) (s : ℝ) :
    labelSign b * sigmoid (-(labelSign b * s)) = cond b 1 0 - sigmoid s := by
  cases b <;> simp [sigmoid_neg]

/-- The derivative of the logistic log-likelihood at `w` is the inner product with the score
`∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ`, where `tᵢ = 1` for the label `true` and `tᵢ = 0` for `false`. -/
theorem hasFDerivAt_logisticLogLikelihood (z : κ → E × Bool) (w : E) :
    HasFDerivAt (logisticLogLikelihood z)
      (innerSL ℝ (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1)) w := by
  have hterm (i : κ) : HasFDerivAt (fun v : E => log (1 + exp (-(labelSign (z i).2 *
      ⟪v, (z i).1⟫))))
      (sigmoid (-(labelSign (z i).2 * ⟪w, (z i).1⟫)) • (-labelSign (z i).2) •
        innerSL ℝ (z i).1) w := by
    have hlin : HasFDerivAt (fun v : E => -(labelSign (z i).2 * ⟪v, (z i).1⟫))
        ((-labelSign (z i).2) • innerSL ℝ (z i).1) w := by
      convert ((innerSL ℝ (z i).1).hasFDerivAt (x := w)).const_smul (-labelSign (z i).2)
        using 1
      ext v
      simp [real_inner_comm]
    exact (hasDerivAt_log_one_add_exp _).comp_hasFDerivAt w hlin
  convert (HasFDerivAt.sum (u := Finset.univ) fun i _ => hterm i).neg using 1
  · ext v
    simp [logisticLogLikelihood_def]
  · ext v
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, neg_smul, smul_neg,
      ← Finset.sum_neg_distrib, neg_neg, coe_innerSL_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-⟪(z i).1, v⟫) * (z i).2.labelSign_mul_sigmoid_neg_mul ⟪w, (z i).1⟫

/-- The gradient of the logistic log-likelihood at `w` is `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ`, where
`tᵢ = 1` for the label `true` and `tᵢ = 0` for `false`. -/
theorem hasGradientAt_logisticLogLikelihood [CompleteSpace E] (z : κ → E × Bool) (w : E) :
    HasGradientAt (logisticLogLikelihood z)
      (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_logisticLogLikelihood z w using 1
  ext v
  simp

/-- **The score equations.** A weight vector `w` maximizes the logistic log-likelihood exactly
when its gradient `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ` vanishes, where `tᵢ = 1` for the label `true` and
`tᵢ = 0` for `false`. -/
theorem isMaxOn_logisticLogLikelihood_iff (z : κ → E × Bool) (w : E) :
    IsMaxOn (logisticLogLikelihood z) univ w ↔
      ∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1 = 0 := by
  set g := ∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1
  have hf : HasFDerivAt (logisticLogLikelihood z) (innerSL ℝ g) w :=
    hasFDerivAt_logisticLogLikelihood z w
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := DFunLike.congr_fun ((h.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero hf) g
    rw [coe_innerSL_apply] at this
    exact inner_self_eq_zero.1 this
  · rw [h, map_zero] at hf
    simpa using ((concaveOn_logisticLogLikelihood z).neg
      |>.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg (mem_univ w)
        hf.neg.hasFDerivWithinAt fun v _ => by simp).neg

end TauCeti
