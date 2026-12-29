/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.Convex.Strong

/-!
# Stability of strongly convex empirical risk minimization

Let `ℓ z h` be the loss of a parameter `h` in a real normed space at the data point `z`, Lipschitz
in `h` with constant `K` on a set `s`. For a sample `S` indexed by a finite type with `n` elements,
let `A S` minimize over `s` an objective `(𝔼 j, ℓ (S j) h) + R h` that is `m`-strongly convex on
`s`, with `m > 0`. Replacing one of the `n` training points moves the minimizer by at most
`2 K / (n m)` and therefore changes every loss by at most `2 K ^ 2 / (n m)`: regularized empirical
risk minimization is uniformly stable. The regularizer `R` need not be Lipschitz.

Without a regularizer it suffices that each loss is `m`-strongly convex. Hardt–Recht, Theorem 4,
give `4 K ^ 2 / (n m)`. Here the bound is `2 K ^ 2 / (n m)`. The case of regularized kernel methods
is `TauCeti.uniformStability_rkhs_regularized` in
`TauCeti.Statistics.Learning.Stability.Regularized.Kernel`.

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_sum_update`: the displacement of the minimizer.
* `TauCeti.norm_sub_le_of_isMinOn_regularizedERM`: displacement for Lipschitz losses with a penalty.
* `TauCeti.uniformStability_regularized`: uniform stability for a strongly convex objective.
* `TauCeti.uniformStability_strongConvexOn`: empirical risk minimization for strongly convex losses.

The displacement proof follows Mohri–Rostamizadeh–Talwalkar. If each loss is `μ`-strongly convex,
the sum `F` of the `n` losses is `n μ`-strongly convex. At a minimizer `h`, quadratic growth gives
`F(h) + (n μ / 2) ‖g - h‖² ≤ F(g)`. Adding the growth inequalities for the two samples cancels
all common terms and bounds `n μ ‖h' - h‖²` by the change in the difference of the exchanged
losses between `h` and `h'`.

## References

* M. Hardt, B. Recht, *Patterns, Predictions, and Actions*, Princeton University Press, 2022.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Proposition 14.4, p. 338.
-/

public section

open Finset Set Function
open scoped NNReal BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι]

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

section NormedSpace

variable {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
  {s : Set E} {ℓ : Z → E → ℝ} {R : E → ℝ} {K : ℝ≥0} {m : ℝ} {A : (ι → Z) → E}

/-- Replacing one sample point moves a minimizer of the regularized empirical risk by at most
`2 K / (n m)` when the losses are `K`-Lipschitz and the objective is `m`-strongly convex. -/
theorem norm_sub_le_of_isMinOn_regularizedERM (hm : 0 < m)
    (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    (hconv : ∀ S : ι → Z, StrongConvexOn s m fun g ↦ (𝔼 j, ℓ (S j) g) + R g)
    {S : ι → Z} {i : ι} {w : Z} {h h' : E} (hs : h ∈ s) (hs' : h' ∈ s)
    (hh : IsMinOn (fun g ↦ (𝔼 j, ℓ (S j) g) + R g) s h)
    (hh' : IsMinOn (fun g ↦ (𝔼 j, ℓ (update S i w j) g) + R g) s h') :
    ‖h' - h‖ ≤ 2 * K / (Fintype.card ι * m) := by
  have hne : Nonempty ι := ⟨i⟩
  let f (z : Z) (h : E) := ℓ z h + R h
  have hf (z : Z) : StrongConvexOn s m (f z) := by
    simpa only [Fintype.expect_const, f] using hconv (fun _ ↦ z)
  have hobj (T : ι → Z) (h : E) :
      (∑ j, f (T j) h) / Fintype.card ι = (𝔼 j, ℓ (T j) h) + R h := by
    rw [← Fintype.expect_eq_sum_div_card]
    simp only [f, Finset.expect_add_distrib, Fintype.expect_const]
  refine (norm_sub_le_of_isMinOn_sum_update (S := S) (i := i) (w := w) (K := 2 * K) hm hf hs hs'
    (by simpa only [hobj] using hh) (by simpa only [hobj] using hh') ?_).trans_eq
      (by push_cast; rfl)
  simp only [f, add_sub_add_right_eq_sub]
  exact (le_abs_self _).trans (by
    simpa [two_mul] using ((hℓ (S i)).sub (hℓ w)).norm_sub_le hs' hs)

/-- **Uniform stability of regularized empirical risk minimization.** Let the loss
`ℓ z` be `K`-Lipschitz on `s` for every `z`, and let the objective
`h ↦ (𝔼 j, ℓ (S j) h) + R h` be `m`-strongly convex on `s`, with `m > 0`, and minimized over `s` by
`A S`, for every sample `S` of `n` points. Then replacing one training point
changes the loss of the minimizer at every point by at most `2 K ^ 2 / (n m)`. -/
theorem uniformStability_regularized (hm : 0 < m) (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    (hconv : ∀ S : ι → Z, StrongConvexOn s m fun h ↦ (𝔼 j, ℓ (S j) h) + R h)
    (hA : ∀ S, A S ∈ s)
    (hmin : ∀ S, IsMinOn (fun h ↦ (𝔼 j, ℓ (S j) h) + R h) s (A S))
    (S : ι → Z) (i : ι) (w z : Z) :
    |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ 2 * K ^ 2 / (Fintype.card ι * m) := by
  calc |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ K * ‖A (update S i w) - A S‖ :=
        (hℓ z).norm_sub_le (hA _) (hA _)
    _ ≤ K * (2 * K / (Fintype.card ι * m)) := by
        gcongr
        exact norm_sub_le_of_isMinOn_regularizedERM hm hℓ hconv (hA S) (hA _)
          (hmin S) (hmin (update S i w))
    _ = 2 * K ^ 2 / (Fintype.card ι * m) := by ring

/-- **Stability of empirical risk minimization for strongly convex losses.** If every loss `ℓ z`
is `m`-strongly convex on `s`, with `m > 0`, and `K`-Lipschitz there, and `A S` minimizes the
empirical mean of the loss over `s` for every sample `S` of `n` points, then replacing one training
point changes the loss of the minimizer at every point by at most `2 K ^ 2 / (n m)`. -/
theorem uniformStability_strongConvexOn (hm : 0 < m) (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    (hconv : ∀ z, StrongConvexOn s m (ℓ z)) (hA : ∀ S, A S ∈ s)
    (hmin : ∀ S : ι → Z, IsMinOn (fun h ↦ 𝔼 j, ℓ (S j) h) s (A S))
    (S : ι → Z) (i : ι) (w z : Z) :
    |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ 2 * K ^ 2 / (Fintype.card ι * m) := by
  have hne : Nonempty ι := ⟨i⟩
  refine uniformStability_regularized (R := 0) hm hℓ (fun S ↦ ?_) hA (by simpa using hmin) S i w z
  simp only [Pi.zero_apply, add_zero]
  exact uniformConvexOn_expect Finset.univ_nonempty fun j _ ↦ hconv (S j)

end NormedSpace

end TauCeti
