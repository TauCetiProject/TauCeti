/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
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
`TauCeti.Statistics.Learning.Stability.Regularized`.

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_regularizedERM`: the displacement of the minimizer.
* `TauCeti.uniformStability_regularized`: uniform stability for a strongly convex objective.
* `TauCeti.uniformStability_strongConvexOn`: empirical risk minimization for strongly convex losses.

## References

* M. Hardt, B. Recht, *Patterns, Predictions, and Actions*, Princeton University Press, 2022.
-/

public section

open Set Function
open scoped NNReal BigOperators

namespace TauCeti

section NormedSpace

variable {Z E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
  {s : Set E} {ℓ : Z → E → ℝ} {R : E → ℝ} {K : ℝ≥0} {m : ℝ} {A : (ι → Z) → E}

/-- **Displacement of a regularized empirical risk minimizer.** Let `a` and `b` minimize over `s`
the objectives `h ↦ (𝔼 j, ℓ (S j) h) + R h` of a sample `S` of `n` points, indexed by a finite type,
and of the sample in which the `i`-th point of `S` is replaced by `w`. If the objective of `S` is
`m`-strongly convex on `s`, with `m > 0`, and the losses `ℓ (S i)` and `ℓ w` of the two points are
`K`-Lipschitz on `s`, then `‖a - b‖ ≤ 2 K / (n m)`. -/
theorem norm_sub_le_of_isMinOn_regularizedERM {S : ι → Z} {i : ι} {w : Z} {a b : E}
    (hm : 0 < m) (hi : LipschitzOnWith K (ℓ (S i)) s) (hw : LipschitzOnWith K (ℓ w) s)
    (hconv : StrongConvexOn s m fun h ↦ (𝔼 j, ℓ (S j) h) + R h)
    (ha : a ∈ s) (hb : b ∈ s)
    (hmin : IsMinOn (fun h ↦ (𝔼 j, ℓ (S j) h) + R h) s a)
    (hmin' : IsMinOn (fun h ↦ (𝔼 j, ℓ (update S i w j) h) + R h) s b) :
    ‖a - b‖ ≤ 2 * K / (Fintype.card ι * m) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  -- the two objectives differ by the loss at the replaced point
  have hobj (h : E) : (𝔼 j, ℓ (S j) h) + R h -
      ((𝔼 j, ℓ (update S i w j) h) + R h) = (ℓ (S i) h - ℓ w h) / Fintype.card ι := by
    have hu := Finset.sum_update_add_apply_of_mem (Finset.mem_univ i) (fun j ↦ ℓ (S j) h) (ℓ w h)
    simp only [← apply_update (fun _ z ↦ ℓ z h) S i w] at hu
    rw [add_sub_add_right_eq_sub, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      ← sub_div]
    congr 1
    linarith
  have hd := hconv.mul_norm_sub_sq_le_of_isMinOn_of_isMinOn (C := 2 * K / Fintype.card ι)
    ha hb hmin hmin' fun h hh ↦ by
      rw [hobj, hobj, ← sub_div, div_mul_eq_mul_div, two_mul]
      apply div_le_div_of_nonneg_right _ hn.le
      exact (le_abs_self _).trans (by simpa using (hi.sub hw).norm_sub_le hb hh)
  rw [← div_div]
  exact le_div_of_mul_sq_le_mul hm (by positivity) (norm_nonneg _) hd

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
    |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ 2 * K ^ 2 / (Fintype.card ι * m) :=
  calc |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ K * ‖A (update S i w) - A S‖ :=
        (hℓ z).norm_sub_le (hA _) (hA _)
    _ ≤ K * (2 * K / (Fintype.card ι * m)) := by
        gcongr
        rw [norm_sub_rev]
        exact norm_sub_le_of_isMinOn_regularizedERM hm (hℓ _) (hℓ _) (hconv _) (hA _) (hA _)
          (hmin _) (hmin _)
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
