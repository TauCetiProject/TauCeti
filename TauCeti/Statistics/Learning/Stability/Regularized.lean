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
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Statistics.Learning.Stability.RegularizedERM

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

The kernel case follows from `TauCeti.norm_sub_le_of_isMinOn_sum_update` in
`TauCeti.Statistics.Learning.Stability.RegularizedERM`. Adding the penalty to each loss makes it
`2λ`-strongly convex, and the penalty cancels in the difference of the exchanged losses.

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_regularized`: two minimizers, for samples that differ in one
  point, are at distance at most `G |r| / (n λ)`.
* `TauCeti.uniformStability_rkhs_regularized`: uniform stability with constant
  `G² r² / (n λ)`.

The proofs follow Mohri–Rostamizadeh–Talwalkar: the sum of the losses is `n μ`-strongly convex, so
each minimizer `h` satisfies the quadratic growth `F(h) + (n μ / 2) ‖g - h‖² ≤ F(g)`. Adding the two
growth inequalities cancels all common sample terms and leaves `n μ ‖h' - h‖²` at most the change of
the difference of the two exchanged losses between `h` and `h'`.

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
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  -- Absorb the regularizer into the loss, which becomes `2 λ`-strongly convex.
  let f (z : X × Y) (g : H) : ℝ := c z.2 (g z.1) + lam * ‖g‖ ^ 2
  have hf (z : X × Y) : StrongConvexOn univ (2 * lam) (f z) := by
    refine strongConvexOn_iff_convex.2 ((RKHS.convexOn_comp_apply (hconv z.2) z.1).congr ?_)
    intro g _
    simp only [f]
    ring
  have hobj (T : ι → X × Y) (g : H) : (∑ j, f (T j) g) / Fintype.card ι =
      (∑ j, c (T j).2 (g (T j).1)) / Fintype.card ι + lam * ‖g‖ ^ 2 := by
    simp only [f, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hn]
  -- The Lipschitz bound on the replaced terms.
  have hpt (z : X × Y) : |c z.2 (h' z.1) - c z.2 (h z.1)| ≤ G * (‖h' - h‖ * |r|) := by
    simpa only [Real.dist_eq] using
      RKHS.dist_comp_apply_le_of_norm_kernel_le (hlip z.2) (hr z.1) h' h
  have hK : (f (S i) h' - f w h') - (f (S i) h - f w h) ≤ (2 * G * ‖r‖₊ : ℝ≥0) * ‖h' - h‖ := by
    simp only [f]
    push_cast
    rw [Real.norm_eq_abs]
    linarith [(abs_le.1 (hpt (S i))).2, (abs_le.1 (hpt w)).1]
  have key := norm_sub_le_of_isMinOn_sum_update (by positivity) hf (mem_univ h) (mem_univ h')
    (by simpa only [hobj] using hh) (by simpa only [hobj] using hh') hK
  refine key.trans_eq ?_
  push_cast
  rw [Real.norm_eq_abs]
  field_simp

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
  have hA' :=
    norm_sub_le_of_isMinOn_regularized hconv hlip hlam hr (hA S) (hA (Function.update S i w))
  calc |c z.2 (A (Function.update S i w) z.1) - c z.2 (A S z.1)|
      ≤ G * (‖A (Function.update S i w) - A S‖ * |r|) := by
        simpa only [Real.dist_eq] using
          RKHS.dist_comp_apply_le_of_norm_kernel_le (hlip z.2) (hr z.1) _ _
    _ ≤ G * (G * |r| / (Fintype.card ι * lam) * |r|) := by gcongr
    _ = (G : ℝ) ^ 2 * r ^ 2 / (Fintype.card ι * lam) := by
        rw [← sq_abs r]
        ring

end TauCeti
