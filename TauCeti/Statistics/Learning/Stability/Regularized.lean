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
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.Convex.Strong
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

The kernel case follows from `TauCeti.norm_sub_le_of_isMinOn_regularizedERM`: the penalty makes the
objective `2λ`-strongly convex, and each loss `g ↦ c(y, g(x))` is `G |r|`-Lipschitz, since
`‖g(x)‖ ≤ ‖g‖ |r|`.

A displacement bound with other hypotheses holds for any losses `f z` that are `μ`-strongly convex
in a parameter from a normed space: replacing one sample point moves a minimizer of
`g ↦ n⁻¹ ∑ᵢ f(zᵢ, g)` by at most `K / (n μ)`, if the difference of the two exchanged losses
increases from the old minimizer to the new one by at most `K` times their distance.

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_sum_update`: the displacement bound `K / (n μ)` for empirical
  risk minimizers of `μ`-strongly convex losses.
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

/-- **Displacement of an empirical risk minimizer.** Let every loss `f z` be `μ`-strongly convex on
`s`, with `μ > 0`, and let `h` and `h'` minimize over `s` the empirical risks
`g ↦ n⁻¹ ∑ⱼ f(zⱼ, g)` of a sample `S` and of the sample with its `i`-th point replaced by `w`. If
the difference `f (S i) - f w` of the two exchanged losses grows from `h` to `h'` by at most
`K ‖h' - h‖`, then `‖h' - h‖ ≤ K / (n μ)`. -/
theorem norm_sub_le_of_isMinOn_sum_update {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {s : Set E} {f : Z → E → ℝ} {μ : ℝ} {K : ℝ≥0} (hμ : 0 < μ)
    (hf : ∀ z, StrongConvexOn s μ (f z)) {S : ι → Z} {i : ι} {w : Z} {h h' : E} (hs : h ∈ s)
    (hs' : h' ∈ s) (hh : IsMinOn (fun g ↦ (∑ j, f (S j) g) / Fintype.card ι) s h)
    (hh' : IsMinOn (fun g ↦ (∑ j, f (Function.update S i w j) g) / Fintype.card ι) s h')
    (hK : (f (S i) h' - f w h') - (f (S i) h - f w h) ≤ K * ‖h' - h‖) :
    ‖h' - h‖ ≤ K / (Fintype.card ι * μ) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  -- Minimizers of the average minimize the sum, which is `n μ`-strongly convex.
  have hgrow {T : ι → Z} {x y : E} (hx : x ∈ s) (hy : y ∈ s)
      (hmin : IsMinOn (fun g ↦ (∑ j, f (T j) g) / Fintype.card ι) s x) :
      Fintype.card ι * μ / 2 * ‖x - y‖ ^ 2 ≤ ∑ j, f (T j) y - ∑ j, f (T j) x := by
    have hsum : StrongConvexOn s (Fintype.card ι * μ) fun g ↦ ∑ j, f (T j) g := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        strongConvexOn_sum (t := univ) (hf w).1 fun j _ ↦ hf (T j)
    exact hsum.mul_norm_sub_sq_le_sub_of_isMinOn hx
      (isMinOn_iff.2 fun g hg ↦ (div_le_div_iff_of_pos_right hn).1 (isMinOn_iff.1 hmin g hg)) hy
  have g1 := hgrow hs hs' hh
  have g2 := hgrow hs' hs hh'
  rw [norm_sub_rev h h'] at g1
  -- Only the replaced terms survive in the difference of the two sums.
  have e (g : E) : ∑ j, f (S j) g - ∑ j, f (Function.update S i w j) g = f (S i) g - f w g := by
    have hu := sum_update_add_apply_of_mem (mem_univ i) (fun j ↦ f (S j) g) (f w g)
    simp only [← Function.apply_update (fun _ z ↦ f z g) S i w] at hu
    linarith
  refine le_div_of_mul_sq_le_mul (mul_pos hn hμ) K.coe_nonneg (norm_nonneg _) ?_
  linarith [e h, e h']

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
  -- The losses are `G |r|`-Lipschitz on `H`.
  have hℓ (z : X × Y) : LipschitzOnWith (G * ‖r‖₊) (fun g : H ↦ c z.2 (g z.1)) univ :=
    (LipschitzWith.of_dist_le_mul fun f g ↦
      (RKHS.dist_comp_apply_le_of_norm_kernel_le (hlip z.2) (hr z.1) f g).trans_eq <| by
        rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, dist_eq_norm]
        ring).lipschitzOnWith
  -- The objective is `2 λ`-strongly convex.
  have hobj : StrongConvexOn univ (2 * lam) fun g : H ↦
      (𝔼 j, c (S j).2 (g (S j).1)) + lam * ‖g‖ ^ 2 := by
    rw [strongConvexOn_iff_convex, ← strongConvexOn_zero]
    simp only [mul_div_cancel_left₀ lam two_ne_zero, add_sub_cancel_right]
    exact uniformConvexOn_expect univ_nonempty fun j _ ↦
      strongConvexOn_zero.2 (RKHS.convexOn_comp_apply (hconv (S j).2) (S j).1)
  rw [norm_sub_rev]
  refine (norm_sub_le_of_isMinOn_regularizedERM (R := fun g ↦ lam * ‖g‖ ^ 2)
    (ℓ := fun (z : X × Y) (g : H) ↦ c z.2 (g z.1)) (by positivity) (hℓ _) (hℓ w) hobj
    (mem_univ h) (mem_univ h')
    (by simpa only [Fintype.expect_eq_sum_div_card] using hh)
    (by simpa only [Fintype.expect_eq_sum_div_card] using hh')).trans_eq ?_
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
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
