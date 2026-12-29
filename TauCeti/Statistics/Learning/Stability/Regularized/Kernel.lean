/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Statistics.Learning.Stability.Regularized.ERM

/-!
# Uniform stability of regularized kernel methods

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with values in a real
Hilbert space `V`, whose kernel is bounded on the diagonal, `‖K(x, x)‖ ≤ r²`, and let
`c : Y → V → ℝ` be a loss that is convex and `G`-Lipschitz in the prediction. On a sample
`S : ι → X × Y` of size `n`, regularized empirical risk minimization returns a minimizer of the
objective
`h ↦ n⁻¹ ∑ᵢ c(yᵢ, h(xᵢ)) + λ ‖h‖²`.
For `λ > 0`, replacing one sample point moves the minimizer by at most `G |r| / (n λ)` in `H`,
and hence moves every loss value `c(y, h(x))` by at most `G² r² / (n λ)`: regularized kernel
methods are uniformly stable.

The displacement and stability bounds specialize `TauCeti.norm_sub_le_of_isMinOn_regularizedERM`
and `TauCeti.uniformStability_regularized`. Evaluation gives a loss with Lipschitz constant
`G |r|` on `H`, and the squared norm penalty makes the objective `2λ`-strongly convex.

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_regularized`: two minimizers, for samples that differ in one
  point, are at distance at most `G |r| / (n λ)`.
* `TauCeti.uniformStability_rkhs_regularized`: uniform stability with constant
  `G² r² / (n λ)`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Definition 14.3, p. 337, and Proposition 14.4, p. 338.
-/

public section

open Finset Set
open scoped BigOperators NNReal

namespace TauCeti

variable {X Y V H ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V] [Fintype ι]

private theorem lipschitzOnWith_kernelLoss {c : Y → V → ℝ} {G : ℝ≥0} {r : ℝ}
    (hlip : ∀ y, LipschitzWith G (c y)) (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2)
    (z : X × Y) : LipschitzOnWith (G * ‖r‖₊) (fun g : H ↦ c z.2 (g z.1)) univ := by
  refine LipschitzOnWith.of_dist_le_mul fun g _ h _ ↦ ?_
  refine (RKHS.dist_comp_apply_le_of_norm_kernel_le (hlip z.2) (hr z.1) g h).trans_eq ?_
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, dist_eq_norm, mul_assoc, mul_comm |r|]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem strongConvexOn_kernelObjective [Nonempty ι] {c : Y → V → ℝ}
    (hconv : ∀ y, ConvexOn ℝ univ (c y)) (lam : ℝ) (S : ι → X × Y) :
    StrongConvexOn univ (2 * lam) fun g : H ↦ (𝔼 j, c (S j).2 (g (S j).1)) + lam * ‖g‖ ^ 2 := by
  have hf (j : ι) : StrongConvexOn univ (2 * lam) fun g : H ↦
      c (S j).2 (g (S j).1) + lam * ‖g‖ ^ 2 := by
    refine strongConvexOn_iff_convex.2 ((RKHS.convexOn_comp_apply (hconv (S j).2) (S j).1).congr ?_)
    intro g _
    ring
  simpa only [StrongConvexOn, Finset.expect_add_distrib, Fintype.expect_const] using
    uniformConvexOn_expect Finset.univ_nonempty fun j _ ↦ hf j

/-- Two minimizers of the regularized objective `h ↦ n⁻¹ ∑ⱼ c(yⱼ, h(xⱼ)) + λ ‖h‖²`, for a
sample `S` and for the sample with its `i`-th point replaced by `w`, are at distance at most
`G |r| / (n λ)`, when `c` is convex and `G`-Lipschitz in the prediction, an element of a real
Hilbert space, `λ > 0` and the norm of the kernel is bounded by `r²` on the diagonal. -/
theorem norm_sub_le_of_isMinOn_regularized [DecidableEq ι] {c : Y → V → ℝ} {G : ℝ≥0}
    (hconv : ∀ y, ConvexOn ℝ univ (c y)) (hlip : ∀ y, LipschitzWith G (c y)) {r lam : ℝ}
    (hlam : 0 < lam) (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) {S : ι → X × Y} {i : ι}
    {w : X × Y} {h h' : H}
    (hh : IsMinOn (fun g : H ↦ (∑ j, c (S j).2 (g (S j).1)) / Fintype.card ι + lam * ‖g‖ ^ 2)
      univ h)
    (hh' : IsMinOn (fun g : H ↦ (∑ j, c (Function.update S i w j).2
      (g (Function.update S i w j).1)) / Fintype.card ι + lam * ‖g‖ ^ 2) univ h') :
    ‖h' - h‖ ≤ G * |r| / (Fintype.card ι * lam) := by
  have hne : Nonempty ι := ⟨i⟩
  refine (norm_sub_le_of_isMinOn_regularizedERM (S := S) (i := i) (w := w)
    (by positivity) (lipschitzOnWith_kernelLoss hlip hr)
    (strongConvexOn_kernelObjective hconv lam S) (strongConvexOn_kernelObjective hconv lam _)
    (mem_univ h) (mem_univ h') (by simpa only [Fintype.expect_eq_sum_div_card] using hh)
    (by simpa only [Fintype.expect_eq_sum_div_card] using hh')).trans_eq ?_
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
  ring

/-- **Uniform stability of regularized kernel methods.** Let `H` be a
reproducing-kernel space of functions with values in a real Hilbert space, let the kernel be bounded
in norm by `r²` on the diagonal and the loss `c y` be convex and `G`-Lipschitz in the prediction,
and let `A S` minimize `h ↦ n⁻¹ ∑ⱼ c(yⱼ, h(xⱼ)) + λ ‖h‖²` on every sample `S`, with `λ > 0`.
Replacing one point of a sample changes every loss value `c(y, (A S)(x))` by at most
`G² r² / (n λ)`. -/
theorem uniformStability_rkhs_regularized [DecidableEq ι] (c : Y → V → ℝ) (G : ℝ≥0)
    (hconv : ∀ y, ConvexOn ℝ univ (c y)) (hlip : ∀ y, LipschitzWith G (c y)) (r lam : ℝ)
    (hlam : 0 < lam) (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) (A : (ι → X × Y) → H)
    (hA : ∀ S, IsMinOn (fun h : H ↦ (∑ i, c (S i).2 (h (S i).1)) / Fintype.card ι +
      lam * ‖h‖ ^ 2) univ (A S))
    (S : ι → X × Y) (i : ι) (w z : X × Y) :
    |c z.2 (A (Function.update S i w) z.1) - c z.2 (A S z.1)| ≤
      (G : ℝ) ^ 2 * r ^ 2 / (Fintype.card ι * lam) := by
  have hne : Nonempty ι := ⟨i⟩
  refine (uniformStability_regularized (A := A) (by positivity) (lipschitzOnWith_kernelLoss hlip hr)
    (fun _ ↦ mem_univ _) (by simpa only [Fintype.expect_eq_sum_div_card] using hA) S i w z
    (strongConvexOn_kernelObjective hconv lam S)
    (strongConvexOn_kernelObjective hconv lam _)).trans_eq ?_
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end TauCeti
