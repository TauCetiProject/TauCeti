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
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Function.Basic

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
* `TauCeti.logisticLogLikelihood_le_neg_log_two`: without complete separation, `ℓ ≤ -log 2`.
* `TauCeti.sSup_range_logisticLogLikelihood_eq_zero_iff`: the supremum of `ℓ` is `0` exactly
  under complete separation.
* `TauCeti.hasGradientAt_logisticLogLikelihood`: the gradient of `ℓ` at `w` is
  `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ`.
* `TauCeti.isMaxOn_logisticLogLikelihood_iff`: `w` maximizes `ℓ` exactly when the score
  `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ` vanishes.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.3.2, (4.89)–(4.91)
  (the likelihood and its gradient, and the behaviour of the fit on separable data), and §4.3.3,
  (4.96)–(4.98) (the Hessian, whose semidefiniteness is the concavity of the likelihood).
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

/-- A score `c * ⟪w, u⟫` is affine in `w`: at a combination of two weight vectors it is the same
combination of the two scores. -/
private theorem mul_inner_combo (c : ℝ) (u x y : E) (a b : ℝ) :
    c * ⟪a • x + b • y, u⟫ = a * (c * ⟪x, u⟫) + b * (c * ⟪y, u⟫) := by
  simp only [inner_add_left, real_inner_smul_left]
  ring

/-- Each term `w ↦ log (1 + exp (c * ⟪w, u⟫))` of the negative log-likelihood is convex. -/
private theorem convexOn_log_one_add_exp_mul_inner (c : ℝ) (u : E) :
    ConvexOn ℝ univ fun w : E => log (1 + exp (c * ⟪w, u⟫)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    simpa only [mul_inner_combo, smul_eq_mul] using
      strictConvexOn_log_one_add_exp.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab⟩

/-- The convexity inequality for a term `w ↦ log (1 + exp (c * ⟪w, u⟫))` of the negative
log-likelihood is strict when the two weight vectors have different scores. -/
private theorem log_one_add_exp_mul_inner_combo_lt (c : ℝ) (u : E) {x y : E}
    (hxy : c * ⟪x, u⟫ ≠ c * ⟪y, u⟫) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    log (1 + exp (c * ⟪a • x + b • y, u⟫)) <
      a * log (1 + exp (c * ⟪x, u⟫)) + b * log (1 + exp (c * ⟪y, u⟫)) := by
  simpa only [mul_inner_combo, smul_eq_mul] using
    strictConvexOn_log_one_add_exp.2 (mem_univ _) (mem_univ _) hxy ha hb hab

/-- The negative of the logistic log-likelihood, written as a sum of the convex terms. -/
private theorem neg_logisticLogLikelihood_eq (z : κ → E × Bool) :
    -logisticLogLikelihood z = fun w => ∑ i, log (1 + exp (-labelSign (z i).2 * ⟪w, (z i).1⟫)) := by
  ext w
  simp [logisticLogLikelihood_def]

/-- The logistic log-likelihood is concave. -/
theorem concaveOn_logisticLogLikelihood (z : κ → E × Bool) :
    ConcaveOn ℝ univ (logisticLogLikelihood z) := by
  rw [← neg_convexOn_iff, neg_logisticLogLikelihood_eq]
  exact convexOn_sum convex_univ fun i _ => convexOn_log_one_add_exp_mul_inner _ _

/-- If a family of vectors spans the space, two distinct vectors have different inner products
with some member of the family. -/
private theorem exists_inner_ne_of_span_eq_top {ι' : Type*} {u : ι' → E}
    (hspan : Submodule.span ℝ (range u) = ⊤) {x y : E} (hxy : x ≠ y) :
    ∃ i, ⟪x, u i⟫ ≠ ⟪y, u i⟫ := by
  by_contra! h
  have hle : Submodule.span ℝ (range u) ≤ (ℝ ∙ (x - y))ᗮ := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, h i]
  have hmem : x - y ∈ (ℝ ∙ (x - y))ᗮ := hle (hspan ▸ Submodule.mem_top)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero, sub_eq_zero] at hmem
  exact hxy hmem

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
    obtain ⟨j, hj⟩ := exists_inner_ne_of_span_eq_top hspan hxy
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · simpa only [smul_eq_mul] using
        (convexOn_log_one_add_exp_mul_inner _ _).2 (mem_univ x) (mem_univ y) ha.le hb.le hab
    · exact log_one_add_exp_mul_inner_combo_lt _ _
        (fun h => hj (mul_left_cancel₀ (neg_ne_zero.2 (labelSign_ne_zero _)) h)) ha hb hab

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

/-- If no direction separates the sample completely, the logistic log-likelihood never exceeds
`-log 2`, the log-likelihood of a single point on which the model is undecided. -/
theorem logisticLogLikelihood_le_neg_log_two (z : κ → E × Bool)
    (h : ¬∃ b : E, ∀ i, 0 < labelSign (z i).2 * ⟪b, (z i).1⟫) (w : E) :
    logisticLogLikelihood z w ≤ -log 2 := by
  -- If `ℓ(w) > -log 2`, each of the nonnegative terms is below `log 2`, so `w` separates.
  refine le_of_not_gt fun hw => h ⟨w, fun i => ?_⟩
  set f : κ → ℝ := fun i => log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫)))
  have hf : ∀ i, 0 ≤ f i := fun i => log_nonneg (by linarith [exp_pos (-(labelSign (z i).2 *
    ⟪w, (z i).1⟫))])
  have hlt : f i < log 2 := by
    have := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    rw [logisticLogLikelihood_def] at hw
    linarith
  rw [log_lt_log_iff (by positivity) two_pos] at hlt
  have hexp : exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫)) < 1 := by linarith
  rwa [exp_lt_one_iff, neg_lt_zero] at hexp

/-- **Complete separation.** The supremum of the logistic log-likelihood is `0` exactly when some
direction `b` separates the sample completely, `0 < yᵢ ⟪b, xᵢ⟫` for every `i`. Otherwise it is at
most `-log 2` (`TauCeti.logisticLogLikelihood_le_neg_log_two`). -/
theorem sSup_range_logisticLogLikelihood_eq_zero_iff (z : κ → E × Bool) :
    sSup (range (logisticLogLikelihood z)) = 0 ↔
      ∃ b : E, ∀ i, 0 < labelSign (z i).2 * ⟪b, (z i).1⟫ := by
  have hbdd : BddAbove (range (logisticLogLikelihood z)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact logisticLogLikelihood_nonpos z w⟩
  refine ⟨fun hsup => ?_, fun ⟨b, hb⟩ => ?_⟩
  · by_contra h
    have hle : sSup (range (logisticLogLikelihood z)) ≤ -log 2 :=
      csSup_le (range_nonempty _) <| by
        rintro _ ⟨w, rfl⟩
        exact logisticLogLikelihood_le_neg_log_two z h w
    linarith [log_pos (one_lt_two (α := ℝ))]
  · refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
    · rintro _ ⟨w, rfl⟩
      exact logisticLogLikelihood_nonpos z w
    · exact le_of_tendsto (tendsto_logisticLogLikelihood_smul_atTop z hb)
        (Filter.Eventually.of_forall fun t => le_csSup hbdd (mem_range_self _))

/-! ### The score equations -/

/-- The identity linking the two readings of a label: with `y = labelSign b` and `t = 1` for
`b = true`, `t = 0` for `b = false`, `y σ(-y s) = t - σ(s)`. -/
theorem labelSign_mul_sigmoid_neg_mul (b : Bool) (s : ℝ) :
    labelSign b * sigmoid (-(labelSign b * s)) = cond b 1 0 - sigmoid s := by
  cases b <;> simp [sigmoid_neg]

variable [CompleteSpace E]

/-- The gradient of the logistic log-likelihood at `w` is `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ`, where
`tᵢ = 1` for the label `true` and `tᵢ = 0` for `false`. -/
theorem hasGradientAt_logisticLogLikelihood (z : κ → E × Bool) (w : E) :
    HasGradientAt (logisticLogLikelihood z)
      (∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1) w := by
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
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (HasFDerivAt.sum (u := Finset.univ) fun i _ => hterm i).neg using 1
  · ext v
    simp [logisticLogLikelihood_def]
  · ext v
    simp only [map_sum, map_smul, sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, neg_smul, smul_neg, ← Finset.sum_neg_distrib, neg_neg, coe_innerSL_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-⟪(z i).1, v⟫) * labelSign_mul_sigmoid_neg_mul (z i).2 ⟪w, (z i).1⟫

/-- **The score equations.** A weight vector `w` maximizes the logistic log-likelihood exactly
when its gradient `∑ᵢ (tᵢ - σ(⟪w, xᵢ⟫)) xᵢ` vanishes, where `tᵢ = 1` for the label `true` and
`tᵢ = 0` for `false`. -/
theorem isMaxOn_logisticLogLikelihood_iff (z : κ → E × Bool) (w : E) :
    IsMaxOn (logisticLogLikelihood z) univ w ↔
      ∑ i, (cond (z i).2 1 0 - sigmoid ⟪w, (z i).1⟫) • (z i).1 = 0 := by
  have hg := hasGradientAt_logisticLogLikelihood z w
  rw [← hg.gradient, (concaveOn_logisticLogLikelihood z).gradient_eq_zero_iff_isMaxOn
    Filter.univ_mem hg.differentiableAt]

end TauCeti
