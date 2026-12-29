/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Statistics.Learning.Risk.Hinge
import TauCeti.Statistics.Learning.Stability.Regularized.Kernel

-- Proof-only: the bound `‖f x‖ ≤ ‖f‖ |r|`, convexity and Lipschitz continuity of the hinge loss,
-- and uniform stability of regularized kernel methods.

/-!
# Boundedness and uniform stability of the kernel support vector machine

Let `H` be a real reproducing-kernel Hilbert space of functions on `X` whose scalar kernel
`K(x, y) = RKHS.kernel H x y 1` is bounded on the diagonal, `‖K(x, x)‖ ≤ r²`, and let
`svm H λ S` be the support vector machine without offset trained on a labelled sample
`S : ι → X × Bool` of size `n`, with `λ > 0`. This file collects the facts about the machine on
which its risk bounds over random samples rest:

* the machine is bounded, `|svm H λ S x| ≤ |r| / √λ`, since `λ ‖svm H λ S‖² ≤ 1`;
* the machine is uniformly stable: replacing one sample point changes its hinge loss
  `max(0, 1 - y h(x))` at every labelled point `(x, y)` by at most `r² / (n λ)`.

Stability is the case of `TauCeti.uniformStability_rkhs_regularized` for the hinge loss of the
margin, which is convex and `1`-Lipschitz in the prediction. Averaging the stability bound over
the replaced point compares the expected hinge risk of the machine with its expected empirical
hinge risk, up to `r² / (n λ)`; this is the route to the oracle inequality in expectation, in
which the measurability of the risks in the sample
(`TauCeti.measurable_classificationError_signClassifier_svm`) is needed to integrate over samples.

## Main results

* `TauCeti.abs_svm_apply_le`: `|svm H λ S x| ≤ |r| / √λ` where `‖K(x, x)‖ ≤ r²`.
* `TauCeti.abs_max_zero_one_sub_labelSign_mul_svm_update_sub_le`: uniform stability of the
  machine with constant `r² / (n λ)` for the hinge loss.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, Lemma 14.7 and Corollary 14.8, pp. 341–342, for the bound on the machine and
  its stability constant.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, Corollary 15.7, p. 208, for the use of stability in the oracle inequality.
-/

public section

open Set

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype ι] {lam r : ℝ}

/-- **The machine is bounded.** If the kernel is bounded by `r²` on the diagonal at `x` and
`λ > 0`, then `|svm H λ S x| ≤ |r| / √λ`. -/
theorem abs_svm_apply_le (hlam : 0 < lam) {x : X} (hr : ‖RKHS.kernel H x x‖ ≤ r ^ 2)
    (S : ι → X × Bool) : |svm H lam S x| ≤ |r| / √lam := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hlam)]
  calc |svm H lam S x| * √lam ≤ ‖svm H lam S‖ * |r| * √lam := by
        gcongr
        exact RKHS.norm_apply_le_of_norm_kernel_le hr _
    _ = ‖svm H lam S‖ * √lam * |r| := by ring
    _ ≤ 1 * |r| := by gcongr; exact norm_svm_mul_sqrt_le_one S
    _ = |r| := one_mul _

/-- **Uniform stability of the support vector machine.** If the kernel is bounded by `r²` on the
diagonal and `λ > 0`, replacing the `i`-th point of a sample of size `n` by `w` changes the hinge
loss `max(0, 1 - y h(x))` of the machine at every labelled point `z = (x, y)` by at most
`r² / (n λ)`. -/
theorem abs_max_zero_one_sub_labelSign_mul_svm_update_sub_le [DecidableEq ι] (hlam : 0 < lam)
    (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) (S : ι → X × Bool) (i : ι) (w z : X × Bool) :
    |max 0 (1 - labelSign z.2 * svm H lam (Function.update S i w) z.1) -
        max 0 (1 - labelSign z.2 * svm H lam S z.1)| ≤ r ^ 2 / (Fintype.card ι * lam) := by
  -- The hinge loss of the margin is convex and `1`-Lipschitz in the prediction.
  have hc (y : Bool) : (fun u : ℝ ↦ max 0 (1 - labelSign y * u)) =
      hingeLoss ∘ fun u ↦ -(labelSign y * u) := by
    ext u
    rw [Function.comp_apply, hingeLoss_def, ← sub_eq_add_neg]
  have hconv (y : Bool) : ConvexOn ℝ univ fun u : ℝ ↦ max 0 (1 - labelSign y * u) := by
    rw [hc]
    exact convexOn_hingeLoss.comp_linearMap (-(labelSign y • LinearMap.id))
  have hlip (y : Bool) : LipschitzWith 1 fun u : ℝ ↦ max 0 (1 - labelSign y * u) := by
    have hneg : LipschitzWith 1 fun u : ℝ ↦ -(labelSign y * u) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, ← mul_sub, abs_mul, abs_labelSign,
          NNReal.coe_one, abs_sub_comm]
    simpa only [hc, mul_one] using lipschitzWith_one_hingeLoss.comp hneg
  -- The machine minimizes the regularized empirical hinge risk.
  have hA (T : ι → X × Bool) : IsMinOn (fun h : H ↦ (∑ j, max 0 (1 - labelSign (T j).2 *
      h (T j).1)) / Fintype.card ι + lam * ‖h‖ ^ 2) univ (svm H lam T) := by
    rw [← funext (svmObjective_def lam T)]
    exact (isMinOn_svmObjective_iff hlam T).2 rfl
  simpa using uniformStability_rkhs_regularized (fun y u ↦ max 0 (1 - labelSign y * u)) 1 hconv
    hlip r lam hlam hr (svm H lam) hA S i w z

end TauCeti
