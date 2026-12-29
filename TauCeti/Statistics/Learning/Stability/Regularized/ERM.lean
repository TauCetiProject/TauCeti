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

The displacement proof follows Mohri–Rostamizadeh–Talwalkar. For each of the two
`μ`-strongly convex empirical risks `F`, quadratic growth at its minimizer `h` gives
`F(h) + (μ / 2) ‖g - h‖² ≤ F(g)`. Adding the inequalities and multiplying by `n` cancels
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

/-- **Displacement of an empirical risk minimizer.** Let `h` and `h'` minimize over `s` the
empirical risks `g ↦ n⁻¹ ∑ⱼ f(zⱼ, g)` of a sample `S` and of the sample with its `i`-th point
replaced by `w`. Suppose both risks are `μ`-strongly convex on `s`, with `μ > 0`. If
the difference `f (S i) - f w` of the two exchanged losses grows from `h` to `h'` by at most
`K ‖h' - h‖`, then `‖h' - h‖ ≤ K / (n μ)`. -/
theorem norm_sub_le_of_isMinOn_sum_update {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {s : Set E} {f : Z → E → ℝ} {μ : ℝ} {K : ℝ≥0} (hμ : 0 < μ)
    {S : ι → Z} {i : ι} {w : Z} {h h' : E}
    (hS : StrongConvexOn s μ fun g ↦ (∑ j, f (S j) g) / Fintype.card ι)
    (hS' : StrongConvexOn s μ fun g ↦ (∑ j, f (update S i w j) g) / Fintype.card ι)
    (hs : h ∈ s)
    (hs' : h' ∈ s) (hh : IsMinOn (fun g ↦ (∑ j, f (S j) g) / Fintype.card ι) s h)
    (hh' : IsMinOn (fun g ↦ (∑ j, f (Function.update S i w j) g) / Fintype.card ι) s h')
    (hK : (f (S i) h' - f w h') - (f (S i) h - f w h) ≤ K * ‖h' - h‖) :
    ‖h' - h‖ ≤ K / (Fintype.card ι * μ) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  -- Clear the common denominator in the two quadratic growth inequalities.
  have g1 := hS.mul_norm_sub_sq_le_sub_of_isMinOn hs hh hs'
  have g2 := hS'.mul_norm_sub_sq_le_sub_of_isMinOn hs' hh' hs
  rw [norm_sub_rev h h'] at g1
  rw [← sub_div, le_div_iff₀ hn] at g1 g2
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
`2 K / (n m)` when the losses are `K`-Lipschitz and both objectives are `m`-strongly convex. -/
theorem norm_sub_le_of_isMinOn_regularizedERM (hm : 0 < m)
    (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    {S : ι → Z} {i : ι} {w : Z} {h h' : E}
    (hS : StrongConvexOn s m fun g ↦ (𝔼 j, ℓ (S j) g) + R g)
    (hS' : StrongConvexOn s m fun g ↦ (𝔼 j, ℓ (update S i w j) g) + R g)
    (hs : h ∈ s) (hs' : h' ∈ s)
    (hh : IsMinOn (fun g ↦ (𝔼 j, ℓ (S j) g) + R g) s h)
    (hh' : IsMinOn (fun g ↦ (𝔼 j, ℓ (update S i w j) g) + R g) s h') :
    ‖h' - h‖ ≤ 2 * K / (Fintype.card ι * m) := by
  have hne : Nonempty ι := ⟨i⟩
  let f (z : Z) (h : E) := ℓ z h + R h
  have hobj (T : ι → Z) (h : E) :
      (∑ j, f (T j) h) / Fintype.card ι = (𝔼 j, ℓ (T j) h) + R h := by
    rw [← Fintype.expect_eq_sum_div_card]
    simp only [f, Finset.expect_add_distrib, Fintype.expect_const]
  refine (norm_sub_le_of_isMinOn_sum_update (f := f) (S := S) (i := i) (w := w) (K := 2 * K) hm
    (by simpa only [hobj] using hS) (by simpa only [hobj] using hS') hs hs'
    (by simpa only [hobj] using hh) (by simpa only [hobj] using hh') ?_).trans_eq
      (by push_cast; rfl)
  simp only [f, add_sub_add_right_eq_sub]
  exact (le_abs_self _).trans (by
    simpa [two_mul] using ((hℓ (S i)).sub (hℓ w)).norm_sub_le hs' hs)

/-- **Uniform stability of regularized empirical risk minimization.** Let the loss
`ℓ z` be `K`-Lipschitz on `s` for every `z`, and let `A S` minimize
`h ↦ (𝔼 j, ℓ (S j) h) + R h` over `s` for every sample `S` of `n` points. If the objectives before
and after replacing one training point are `m`-strongly convex on `s`, with `m > 0`, the replacement
changes the loss of the minimizer at every point by at most `2 K ^ 2 / (n m)`. -/
theorem uniformStability_regularized (hm : 0 < m) (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    (hA : ∀ S, A S ∈ s)
    (hmin : ∀ S, IsMinOn (fun h ↦ (𝔼 j, ℓ (S j) h) + R h) s (A S))
    (S : ι → Z) (i : ι) (w z : Z)
    (hS : StrongConvexOn s m fun g ↦ (𝔼 j, ℓ (S j) g) + R g)
    (hS' : StrongConvexOn s m fun g ↦ (𝔼 j, ℓ (update S i w j) g) + R g) :
    |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ 2 * K ^ 2 / (Fintype.card ι * m) := by
  calc |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ K * ‖A (update S i w) - A S‖ :=
        (hℓ z).norm_sub_le (hA _) (hA _)
    _ ≤ K * (2 * K / (Fintype.card ι * m)) := by
        gcongr
        exact norm_sub_le_of_isMinOn_regularizedERM hm hℓ hS hS' (hA S) (hA _)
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
  have hc (T : ι → Z) : StrongConvexOn s m fun h ↦ 𝔼 j, ℓ (T j) h :=
    uniformConvexOn_expect Finset.univ_nonempty fun j _ ↦ hconv (T j)
  exact uniformStability_regularized (R := 0) hm hℓ hA (by simpa using hmin) S i w z
    (by simpa using hc S) (by simpa using hc (update S i w))

end NormedSpace

end TauCeti
