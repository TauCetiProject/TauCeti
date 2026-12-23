/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Function.Uniform

/-!
# Uniform stability of regularized kernel methods

Let `H` be a real reproducing-kernel Hilbert space of functions on `X` whose kernel is bounded on
the diagonal, `K(x, x) ≤ r²`, and let `c : Y → ℝ → ℝ` be a loss that is convex and `G`-Lipschitz
in the prediction. On a sample `S : ι → X × Y` of size `n`, regularized empirical risk
minimization returns a minimizer of the objective
`h ↦ n⁻¹ ∑ᵢ c(yᵢ, h(xᵢ)) + λ ‖h‖²`.
For `λ > 0`, replacing one sample point moves the minimizer by at most `G |r| / (n λ)` in `H`,
and hence moves every loss value `c(y, h(x))` by at most `G² r² / (n λ)`: regularized kernel
methods are uniformly stable.

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_regularized`: two minimizers, for samples that differ in one
  point, are at distance at most `G |r| / (n λ)`.
* `TauCeti.uniformStability_rkhs_regularized`: uniform stability with constant
  `G² r² / (n λ)`.

The proof follows Mohri–Rostamizadeh–Talwalkar: the objective is `2λ`-strongly convex, so each
minimizer satisfies the quadratic growth `F(h) + λ ‖g - h‖² ≤ F(g)`. Adding the two growth
inequalities cancels the regularizers and all common sample terms, leaving
`2λ ‖h' - h‖² ≤ n⁻¹` times the change of the two replaced terms between `h` and `h'`, which is
at most `(2 G |r| / n) ‖h' - h‖` by the Lipschitz bound and `|f(x)| ≤ ‖f‖ |r|`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Definition 14.3, p. 337, and Proposition 14.4, p. 338.
-/

public section

open Finset Set
open scoped NNReal

namespace TauCeti

variable {X Y H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype ι]

omit [Fintype ι] in
/-- A function in the space is bounded by `|r|` times its norm where the kernel is bounded by
`r²` on the diagonal. -/
private theorem abs_apply_le_norm_mul_abs {r : ℝ} (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2)
    (f : H) (x : X) : |f x| ≤ ‖f‖ * |r| := by
  rw [← Real.norm_eq_abs (f x), ← Real.sqrt_sq_eq_abs r]
  exact (RKHS.norm_apply_le f x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hr x)) (norm_nonneg f))

omit [Fintype ι] in
/-- For a `G`-Lipschitz loss, the losses of two functions at a point differ by at most `G |r|`
times their distance, where the kernel is bounded by `r²` on the diagonal. -/
private theorem abs_sub_le_mul_norm_sub {c : ℝ → ℝ} {G : ℝ≥0} (hc : LipschitzWith G c) {r : ℝ}
    (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) (f f' : H) (x : X) :
    |c (f' x) - c (f x)| ≤ G * (‖f' - f‖ * |r|) := by
  have hl := hc.dist_le_mul (f' x) (f x)
  rw [Real.dist_eq, Real.dist_eq] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ G.coe_nonneg)
  simpa only [RKHS.coe_sub, Pi.sub_apply] using abs_apply_le_norm_mul_abs hr (f' - f) x

omit [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype ι] in
/-- **Quadratic growth.** If `φ` is convex, a minimizer `h` of `φ + λ ‖·‖²` satisfies
`λ ‖h - g‖² ≤ (φ g + λ ‖g‖²) - (φ h + λ ‖h‖²)` for every `g`. -/
private theorem mul_norm_sub_sq_le_of_isMinOn {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ) {lam : ℝ}
    {h : H} (hh : IsMinOn (fun g ↦ φ g + lam * ‖g‖ ^ 2) univ h) (g : H) :
    lam * ‖h - g‖ ^ 2 ≤ (φ g + lam * ‖g‖ ^ 2) - (φ h + lam * ‖h‖ ^ 2) := by
  have hs : StrongConvexOn univ (2 * lam) fun g ↦ φ g + lam * ‖g‖ ^ 2 :=
    strongConvexOn_iff_convex.2 (hφ.congr fun x _ ↦ by ring)
  have := hs.mul_norm_sub_sq_le_sub_of_isMinOn (mem_univ h) hh (mem_univ g)
  linarith

omit [CompleteSpace H] in
/-- The empirical part of the objective of a loss convex in the prediction is convex. -/
private theorem convexOn_sum_div_card {c : Y → ℝ → ℝ} (hconv : ∀ y, ConvexOn ℝ univ (c y))
    (S : ι → X × Y) :
    ConvexOn ℝ univ fun h : H ↦ (∑ j, c (S j).2 (h (S j).1)) / Fintype.card ι := by
  have hsum : ConvexOn ℝ univ fun h : H ↦ ∑ j, c (S j).2 (h (S j).1) :=
    convexOn_sum convex_univ fun j _ ↦ by
      have := (hconv (S j).2).comp_linearMap (RKHS.eval H (S j).1).toLinearMap
      rw [preimage_univ] at this
      exact this.congr fun g _ ↦ by simp [RKHS.eval_apply]
  exact (hsum.smul (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card ι)))).congr fun h _ ↦ by
    simp only [smul_eq_mul, div_eq_inv_mul]

omit [Fintype ι] in
/-- Replacing one point of a sample changes a sum over the sample by the change of that term. -/
private theorem sum_update_sub_sum [Fintype ι] [DecidableEq ι] (φ : X × Y → ℝ) (S : ι → X × Y)
    (i : ι) (w : X × Y) :
    ∑ j, φ (Function.update S i w j) - ∑ j, φ (S j) = φ w - φ (S i) := by
  rw [Fintype.sum_eq_add_sum_compl i, Fintype.sum_eq_add_sum_compl i fun j ↦ φ (S j),
    Function.update_self, Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (by simpa using hj)]]
  ring

/-- Two minimizers of the regularized objective `h ↦ n⁻¹ ∑ⱼ c(yⱼ, h(xⱼ)) + λ ‖h‖²`, for a
sample `S` and for the sample with its `i`-th point replaced by `w`, are at distance at most
`G |r| / (n λ)`, when `c` is convex and `G`-Lipschitz in the prediction, `λ > 0` and the kernel
is bounded by `r²` on the diagonal. -/
theorem norm_sub_le_of_isMinOn_regularized [DecidableEq ι] {c : Y → ℝ → ℝ} {G : ℝ≥0}
    (hconv : ∀ y, ConvexOn ℝ univ (c y)) (hlip : ∀ y, LipschitzWith G (c y)) {r lam : ℝ}
    (hlam : 0 < lam) (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) {S : ι → X × Y} {i : ι}
    {w : X × Y} {h h' : H}
    (hh : IsMinOn (fun g : H ↦ (∑ j, c (S j).2 (g (S j).1)) / Fintype.card ι + lam * ‖g‖ ^ 2)
      univ h)
    (hh' : IsMinOn (fun g : H ↦ (∑ j, c (Function.update S i w j).2
      (g (Function.update S i w j).1)) / Fintype.card ι + lam * ‖g‖ ^ 2) univ h') :
    ‖h' - h‖ ≤ G * |r| / (Fintype.card ι * lam) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  -- The quadratic growth inequalities at the two minimizers.
  have g1 := mul_norm_sub_sq_le_of_isMinOn (convexOn_sum_div_card hconv S) hh h'
  have g2 :=
    mul_norm_sub_sq_le_of_isMinOn (convexOn_sum_div_card hconv (Function.update S i w)) hh' h
  -- Only the replaced terms survive in the difference of the two empirical parts.
  have e : ∀ g : H, (∑ j, c (S j).2 (g (S j).1)) / Fintype.card ι -
      (∑ j, c (Function.update S i w j).2 (g (Function.update S i w j).1)) / Fintype.card ι =
      (c (S i).2 (g (S i).1) - c w.2 (g w.1)) / Fintype.card ι := fun g ↦ by
    rw [← sub_div]
    congr 1
    linarith [sum_update_sub_sum (fun z ↦ c z.2 (g z.1)) S i w]
  have e1 := e h
  have e2 := e h'
  -- The Lipschitz bound on the replaced terms.
  have hpt (z : X × Y) := abs_sub_le_mul_norm_sub (hlip z.2) hr h h' z.1
  have hd : 2 * lam * ‖h' - h‖ ^ 2 ≤ 2 * (G * (‖h' - h‖ * |r|)) / Fintype.card ι := by
    have hsum : 2 * lam * ‖h' - h‖ ^ 2 ≤
        ((c (S i).2 (h' (S i).1) - c (S i).2 (h (S i).1)) -
          (c w.2 (h' w.1) - c w.2 (h w.1))) / Fintype.card ι := by
      rw [norm_sub_rev h h'] at g1
      rw [sub_sub_sub_comm, sub_div]
      linarith
    refine hsum.trans (div_le_div_of_nonneg_right ?_ hn.le)
    linarith [(abs_le.1 (hpt (S i))).2, (abs_le.1 (hpt w)).1]
  rcases (norm_nonneg (h' - h)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ (mul_pos hn hlam)]
    rw [le_div_iff₀ hn] at hd
    nlinarith

/-- **Uniform stability of regularized kernel methods.** Let the kernel be bounded by `r²` on
the diagonal and the loss `c y` be convex and `G`-Lipschitz in the prediction, and let `A S`
minimize `h ↦ n⁻¹ ∑ⱼ c(yⱼ, h(xⱼ)) + λ ‖h‖²` on every sample `S`, with `λ > 0`. Replacing one
point of a sample changes every loss value `c(y, (A S)(x))` by at most `G² r² / (n λ)`. -/
theorem uniformStability_rkhs_regularized [DecidableEq ι] (c : Y → ℝ → ℝ) (G : ℝ≥0)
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
      ≤ G * (‖A (Function.update S i w) - A S‖ * |r|) :=
        abs_sub_le_mul_norm_sub (hlip z.2) hr _ _ z.1
    _ ≤ G * (G * |r| / (Fintype.card ι * lam) * |r|) := by gcongr
    _ = (G : ℝ) ^ 2 * r ^ 2 / (Fintype.card ι * lam) := by
        rw [← sq_abs r]
        ring

end TauCeti
