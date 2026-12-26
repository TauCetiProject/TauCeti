/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.Scatter

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Analysis.Matrix.LogDet.TraceInequality

/-!
# The Gaussian likelihood of a finite sample

For a finite sample `x : ι → EuclideanSpace ℝ d` this file studies the *Gaussian negative
log-likelihood*
`L(m, C) = (n / 2) log det C + (1 / 2) ∑ᵢ (xᵢ - m)ᵀ C⁻¹ (xᵢ - m)`
of a mean `m` and a covariance matrix `C`, where `n` is the sample size and the additive constant
`(n d / 2) log (2 π)` is dropped. With the sample mean `a` and the scatter matrix
`A = ∑ᵢ (xᵢ - a) (xᵢ - a)ᵀ`, centering gives
`L(m, C) = (n / 2) log det C + (1 / 2) tr (A * C⁻¹) + (n / 2) (a - m)ᵀ C⁻¹ (a - m)`,
and the inequality `log det S + d ≤ log det C + tr (S * C⁻¹)` then shows that, when the scatter
matrix is positive definite, `L` has the unique minimizer `(a, A / n)` over all means and all
positive definite covariance matrices: the maximum likelihood estimator of a Gaussian sample.

For a sample split into groups, the fibres of a map `g : ι → κ`, with a mean `m k` per group and
a common covariance `C` (the model of linear discriminant analysis), the negative log-likelihood is
the sum `∑ₖ L(x|ₖ, m k, C)` over the groups. At the group sample means it is the negative
log-likelihood, with mean `0`, of the sample centred at those means, whose scatter matrix is the
within-group scatter matrix `A = ∑ₖ A_k`. The single-sample result applied to this centred sample
shows that, when `A` is positive definite, the minimizer is formed by the group sample means and
the pooled covariance estimate `A / n`.

The quadratic form `Matrix.euclideanQuadForm` is in
`TauCeti/Analysis/Matrix/EuclideanLin/QuadraticForm.lean`, and the scatter matrix
`TauCeti.scatterMatrix` with the centering identity `TauCeti.sum_euclideanQuadForm_sub` is in
`TauCeti/Analysis/Matrix/Scatter.lean`.

## Main definitions

* `TauCeti.gaussianNegLogLikelihood x m C`: the Gaussian negative log-likelihood, without its
  constant term.

## Main results

* `TauCeti.gaussianNegLogLikelihood_eq`: the negative log-likelihood centered at the sample mean.
* `TauCeti.gaussianNegLogLikelihood_finiteMean_le`: the Gaussian negative log-likelihood is
  minimal at the sample mean and the scatter matrix divided by the sample size.
* `TauCeti.gaussianNegLogLikelihood_finiteMean_eq_iff`: the minimizer is unique.
* `TauCeti.sum_gaussianNegLogLikelihood_fiber`: the negative log-likelihood of grouped samples
  with a common covariance is that of the sample centred at the group means.
* `TauCeti.sum_gaussianNegLogLikelihood_fiber_finiteMean_le`,
  `TauCeti.sum_gaussianNegLogLikelihood_fiber_finiteMean_eq_iff`: with a common covariance, the
  maximum likelihood estimator is formed by the group sample means and the pooled covariance
  estimate, the within-group scatter matrix divided by the sample size, and it is unique up to the
  means of empty groups.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.1, Lemma 3.2.2 and Theorem 3.2.1, pp. 68-70.
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.2.2,
  (4.78)-(4.80), p. 202 (the common covariance of two Gaussian classes).

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-! ### The Gaussian negative log-likelihood -/

/-- The negative log-likelihood `(n / 2) log det C + (1 / 2) ∑ᵢ (xᵢ - m)ᵀ C⁻¹ (xᵢ - m)` of a
finite sample `x` of size `n` under the Gaussian law with mean `m` and covariance matrix `C`,
without the additive constant `(n d / 2) log (2 π)`. -/
noncomputable def gaussianNegLogLikelihood (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (C : Matrix d d ℝ) : ℝ :=
  Fintype.card ι / 2 * Real.log C.det + (∑ i, euclideanQuadForm C⁻¹ (x i - m)) / 2

/-- The defining formula of the Gaussian negative log-likelihood. -/
theorem gaussianNegLogLikelihood_def (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (C : Matrix d d ℝ) :
    gaussianNegLogLikelihood x m C =
      Fintype.card ι / 2 * Real.log C.det + (∑ i, euclideanQuadForm C⁻¹ (x i - m)) / 2 :=
  (rfl)

/-- The Gaussian negative log-likelihood, centered at the sample mean. -/
theorem gaussianNegLogLikelihood_eq (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (C : Matrix d d ℝ) :
    gaussianNegLogLikelihood x m C =
      Fintype.card ι / 2 * Real.log C.det + (scatterMatrix x * C⁻¹).trace / 2 +
        Fintype.card ι / 2 * euclideanQuadForm C⁻¹ (finiteMean ℝ x - m) := by
  rw [gaussianNegLogLikelihood_def, sum_euclideanQuadForm_sub]
  ring

/-- The comparison behind the Gaussian maximum likelihood estimator: for a sample with
positive definite scatter matrix `A`, sample mean `a`, maximum likelihood covariance estimate
`S = A / n` and a positive definite `C`, the centered form of the negative log-likelihood at
`(m, C)` dominates the one at `(a, S)`, with equality only there. -/
private theorem gaussianNegLogLikelihood_aux (x : ι → EuclideanSpace ℝ d)
    (hS : (scatterMatrix x).PosDef) (m : EuclideanSpace ℝ d) {C : Matrix d d ℝ}
    (hC : C.PosDef) :
    gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) ≤
        gaussianNegLogLikelihood x m C ∧
      (gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) =
          gaussianNegLogLikelihood x m C ↔
        m = finiteMean ℝ x ∧ C = (Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- an empty sample: the scatter matrix `0` is positive definite only in dimension zero
    have hd : IsEmpty d := by
      by_contra hd
      rw [not_isEmpty_iff] at hd
      exact lt_irrefl (0 : ℝ) (by simpa using hS.det_pos)
    exact ⟨by simp [gaussianNegLogLikelihood_def],
      iff_of_true (by simp [gaussianNegLogLikelihood_def])
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set S := (Fintype.card ι : ℝ)⁻¹ • scatterMatrix x with hSdef
  have hSpos : S.PosDef := hS.smul (inv_pos.2 hn)
  have hs : scatterMatrix x = (Fintype.card ι : ℝ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hNLL (m : EuclideanSpace ℝ d) (C : Matrix d d ℝ) : gaussianNegLogLikelihood x m C =
      Fintype.card ι / 2 * (Real.log C.det + (S * C⁻¹).trace +
        euclideanQuadForm C⁻¹ (finiteMean ℝ x - m)) := by
    rw [gaussianNegLogLikelihood_eq, hs, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S ((isUnit_iff_isUnit_det S).1 hSpos.isUnit)
  have hcrit := hSpos.log_re_det_add_card_le_log_re_det_add_re_trace_mul_inv hC
  have hcrit_eq := hSpos.log_re_det_add_card_eq_log_re_det_add_re_trace_mul_inv_iff hC
  simp only [RCLike.re_to_real] at hcrit hcrit_eq
  have hq := hC.inv.posSemidef.euclideanQuadForm_nonneg (finiteMean ℝ x - m)
  have hq0 : euclideanQuadForm C⁻¹ (finiteMean ℝ x - m) = 0 ↔ m = finiteMean ℝ x := by
    rw [hC.inv.euclideanQuadForm_eq_zero_iff, sub_eq_zero, eq_comm]
  rw [hNLL, hNLL, sub_self, euclideanQuadForm_zero_right, hSS, trace_one, add_zero]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity), ?_⟩
  rw [mul_right_inj' (by positivity), ← hq0, ← hcrit_eq]
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-- **The Gaussian maximum likelihood estimator.** For a finite sample whose scatter matrix `A`
is positive definite, the Gaussian negative log-likelihood is minimized, over all means `m` and
all positive definite covariance matrices `C`, at the sample mean and the maximum likelihood
covariance estimate `A / n`. -/
theorem gaussianNegLogLikelihood_finiteMean_le (x : ι → EuclideanSpace ℝ d)
    (hS : (scatterMatrix x).PosDef) (m : EuclideanSpace ℝ d) {C : Matrix d d ℝ}
    (hC : C.PosDef) :
    gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) ≤
      gaussianNegLogLikelihood x m C :=
  (gaussianNegLogLikelihood_aux x hS m hC).1

/-- **Uniqueness of the Gaussian maximum likelihood estimator.** For a finite sample
whose scatter matrix `A` is positive definite, the Gaussian negative log-likelihood at a mean `m`
and a positive definite covariance matrix `C` equals its minimum only if `m` is the sample mean
and `C` is the maximum likelihood covariance estimate `A / n`. -/
theorem gaussianNegLogLikelihood_finiteMean_eq_iff (x : ι → EuclideanSpace ℝ d)
    (hS : (scatterMatrix x).PosDef) (m : EuclideanSpace ℝ d) {C : Matrix d d ℝ}
    (hC : C.PosDef) :
    gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) =
        gaussianNegLogLikelihood x m C ↔
      m = finiteMean ℝ x ∧ C = (Fintype.card ι : ℝ)⁻¹ • scatterMatrix x :=
  (gaussianNegLogLikelihood_aux x hS m hC).2

/-! ### Grouped samples with a common covariance -/

section Grouped

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The likelihood of grouped samples.** For a sample split into groups, the fibres of a map
`g`, the Gaussian negative log-likelihoods of the groups with means `m k` and a common covariance
matrix `C` add up to the negative log-likelihood, with mean `0`, of the sample `xᵢ - m_{g i}`
centred at those means. -/
theorem sum_gaussianNegLogLikelihood_fiber (g : ι → κ) (x : ι → EuclideanSpace ℝ d)
    (m : κ → EuclideanSpace ℝ d) (C : Matrix d d ℝ) :
    ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (m k) C =
      gaussianNegLogLikelihood (fun i ↦ x i - m (g i)) 0 C := by
  have hcard : ∑ k, (Fintype.card {i // g i = k} : ℝ) = Fintype.card ι := by
    simpa using Fintype.sum_fiberwise g fun _ ↦ (1 : ℝ)
  have hq : ∑ k, ∑ i : {i // g i = k}, euclideanQuadForm C⁻¹ (x i - m k) =
      ∑ i, euclideanQuadForm C⁻¹ (x i - m (g i)) :=
    sum_fiberwise_apply g fun i k ↦ euclideanQuadForm C⁻¹ (x i - m k)
  simp only [gaussianNegLogLikelihood_def, sub_zero]
  rw [← hcard, ← hq]
  simp only [sum_add_distrib, sum_div, sum_mul]

/-- The comparison behind the Gaussian maximum likelihood estimator with a common covariance:
the sample centred at its group means has mean `0` and the within-group scatter matrix as its
scatter matrix, so the estimator of a single Gaussian sample applies to it, and moving the group
means away from the group sample means only adds nonnegative terms. -/
private theorem sum_gaussianNegLogLikelihood_fiber_aux (g : ι → κ) (x : ι → EuclideanSpace ℝ d)
    (hS : (∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i).PosDef)
    (m : κ → EuclideanSpace ℝ d) {C : Matrix d d ℝ} (hC : C.PosDef) :
    ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i)
        (finiteMean ℝ fun i : {i // g i = k} ↦ x i)
        ((Fintype.card ι : ℝ)⁻¹ • ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i) ≤
      ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (m k) C ∧
    (∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i)
        (finiteMean ℝ fun i : {i // g i = k} ↦ x i)
        ((Fintype.card ι : ℝ)⁻¹ • ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i) =
      ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (m k) C ↔
    (∀ i, m (g i) = finiteMean ℝ fun j : {j // g j = g i} ↦ x j) ∧
      C = (Fintype.card ι : ℝ)⁻¹ • ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i) := by
  -- `a k` is the sample mean of group `k`, `y` the sample centred at its group means
  let a : κ → EuclideanSpace ℝ d := fun k ↦ finiteMean ℝ fun i : {i // g i = k} ↦ x i
  have hyS : (scatterMatrix fun i ↦ x i - a (g i)).PosDef := by
    rwa [scatterMatrix_sub_finiteMean_fiber]
  have hle := gaussianNegLogLikelihood_finiteMean_le _ hyS 0 hC
  have heq := gaussianNegLogLikelihood_finiteMean_eq_iff _ hyS 0 hC
  rw [finiteMean_sub_finiteMean_fiber, scatterMatrix_sub_finiteMean_fiber,
    ← sum_gaussianNegLogLikelihood_fiber g x a C,
    ← sum_gaussianNegLogLikelihood_fiber g x a] at hle heq
  -- moving the group means `m k` away from `a k` adds the nonnegative terms `r k`
  let r : κ → ℝ := fun k ↦
    Fintype.card {i // g i = k} / 2 * euclideanQuadForm C⁻¹ (a k - m k)
  have hr0 (k : κ) : 0 ≤ r k :=
    mul_nonneg (by positivity) (hC.inv.posSemidef.euclideanQuadForm_nonneg _)
  have hsplit : ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (m k) C =
      ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (a k) C + ∑ k, r k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [gaussianNegLogLikelihood_eq, gaussianNegLogLikelihood_eq, sub_self,
      euclideanQuadForm_zero_right]
    ring
  -- the terms `r k` vanish exactly when every nonempty group has `m k = a k`
  have hr (k : κ) : r k = 0 ↔ (Nonempty {i // g i = k} → m k = a k) := by
    simp only [r, mul_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero, Fintype.card_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false, hC.inv.euclideanQuadForm_eq_zero_iff, sub_eq_zero]
    rw [← not_nonempty_iff, or_iff_not_imp_left, not_not]
    exact ⟨fun h hne ↦ (h hne).symm, fun h hne ↦ (h hne).symm⟩
  have hR : ∑ k, r k = 0 ↔ ∀ i, m (g i) = a (g i) := by
    simp only [sum_eq_zero_iff_of_nonneg fun k _ ↦ hr0 k, mem_univ, true_implies, hr]
    exact ⟨fun h i ↦ h (g i) ⟨⟨i, rfl⟩⟩, fun h k ⟨i⟩ ↦ i.property ▸ h i⟩
  have hR0 : 0 ≤ ∑ k, r k := sum_nonneg fun k _ ↦ hr0 k
  rw [hsplit, ← hR]
  refine ⟨le_add_of_le_of_nonneg hle hR0, ⟨fun h ↦ ?_, fun ⟨h0, hC'⟩ ↦ ?_⟩⟩
  · have h0 : ∑ k, r k = 0 := le_antisymm (by linarith) hR0
    exact ⟨h0, (heq.1 (by linarith)).2⟩
  · rw [h0, add_zero]
    exact heq.2 ⟨rfl, hC'⟩

/-- **The Gaussian maximum likelihood estimator with a common covariance.** For a sample split
into groups, the fibres of a map `g`, whose within-group scatter matrix `A`, the sum of the
scatter matrices of the groups, is positive definite, the sum of the Gaussian negative
log-likelihoods of the groups is minimized, over all group means `m k` and all positive definite
common covariance matrices `C`, at the group sample means and the pooled covariance estimate
`A / n`, where `n` is the sample size. -/
theorem sum_gaussianNegLogLikelihood_fiber_finiteMean_le (g : ι → κ)
    (x : ι → EuclideanSpace ℝ d) (hS : (∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i).PosDef)
    (m : κ → EuclideanSpace ℝ d) {C : Matrix d d ℝ} (hC : C.PosDef) :
    ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i)
        (finiteMean ℝ fun i : {i // g i = k} ↦ x i)
        ((Fintype.card ι : ℝ)⁻¹ • ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i) ≤
      ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (m k) C :=
  (sum_gaussianNegLogLikelihood_fiber_aux g x hS m hC).1

/-- **Uniqueness of the Gaussian maximum likelihood estimator with a common covariance.** For a
sample split into groups, the fibres of a map `g`, whose within-group scatter matrix `A` is
positive definite, the sum of the Gaussian negative log-likelihoods of the groups at group means
`m k` and a positive definite common covariance matrix `C` equals its minimum exactly when `C` is
the pooled covariance estimate `A / n` and the mean of every nonempty group is its sample mean;
the mean of an empty group is arbitrary, since it does not enter the likelihood. -/
theorem sum_gaussianNegLogLikelihood_fiber_finiteMean_eq_iff (g : ι → κ)
    (x : ι → EuclideanSpace ℝ d) (hS : (∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i).PosDef)
    (m : κ → EuclideanSpace ℝ d) {C : Matrix d d ℝ} (hC : C.PosDef) :
    ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i)
        (finiteMean ℝ fun i : {i // g i = k} ↦ x i)
        ((Fintype.card ι : ℝ)⁻¹ • ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i) =
      ∑ k, gaussianNegLogLikelihood (fun i : {i // g i = k} ↦ x i) (m k) C ↔
    (∀ i, m (g i) = finiteMean ℝ fun j : {j // g j = g i} ↦ x j) ∧
      C = (Fintype.card ι : ℝ)⁻¹ • ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i :=
  (sum_gaussianNegLogLikelihood_fiber_aux g x hS m hC).2

end Grouped

end TauCeti
