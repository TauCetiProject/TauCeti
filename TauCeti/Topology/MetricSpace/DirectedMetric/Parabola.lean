/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Algebra.BigOperators.Fin

/-!
# Dirichlet length of the parabola

On the path sending time t to t², each partition cell contributes one third of the
cube of its width in excess of the negative Dirichlet energy. Uniform partitions
therefore approach the infimum with quadratic error in the mesh size.
-/

public section

open Filter Topology

namespace TauCeti

/-- The exact error of a Dirichlet partition sum on the parabola. -/
theorem sum_dirichletMetric_sq {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Monotone τ) :
    (∑ i : Fin n, dirichletMetric (τ i.castSucc ^ 2, τ i.castSucc) (τ i.succ ^ 2, τ i.succ)) =
      ((4 / 3 * (τ 0 ^ 3 - τ (Fin.last n) ^ 3) +
        (∑ i : Fin n, (τ i.succ - τ i.castSucc) ^ 3) / 3 : ℝ) : EReal) := by
  have step (i : Fin n) :
      dirichletMetric (τ i.castSucc ^ 2, τ i.castSucc) (τ i.succ ^ 2, τ i.succ) =
        ((4 / 3 * (τ i.castSucc ^ 3 - τ i.succ ^ 3) +
          (τ i.succ - τ i.castSucc) ^ 3 / 3 : ℝ) : EReal) := by
    rcases (hτ (Fin.castSucc_le_succ i)).eq_or_lt with h | h
    · simp [h, dirichletMetric_self]
    rw [dirichletMetric_of_lt h, EReal.coe_eq_coe_iff]
    dsimp
    have := sub_pos.mpr h
    field_simp
    ring
  simp only [step, ← EReal.coe_finsetSum, Finset.sum_add_distrib, ← Finset.mul_sum,
    div_eq_mul_inv, ← Finset.sum_mul, Fin.sum_univ_castSucc_sub_succ (fun i => τ i ^ 3)]

/-- On a uniform partition with nonnegative step, the error depends only on the step
and the number of cells. -/
theorem sum_dirichletMetric_sq_uniform (n : ℕ) (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    let τ : Fin (n + 1) → ℝ := fun i => s + i.val * d
    (∑ i : Fin n, dirichletMetric (τ i.castSucc ^ 2, τ i.castSucc) (τ i.succ ^ 2, τ i.succ)) =
      ((4 / 3 * (s ^ 3 - (s + n * d) ^ 3) + n * d ^ 3 / 3 : ℝ) : EReal) := by
  intro τ
  have hm : Monotone τ := fun _ _ h =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd) _
  rw [sum_dirichletMetric_sq hm]
  have step (i : Fin n) : τ i.succ - τ i.castSucc = d := by
    simp [τ, add_mul]
  simp [step, show τ 0 = s by simp [τ], show τ (Fin.last n) = s + n * d by simp [τ]]

/-- The Dirichlet length of the parabola on any nondegenerate interval.
In particular its length from time zero to time one is −4/3. -/
theorem directedPathLength_dirichletMetric_sq {s t : ℝ} (hst : s < t) :
    directedPathLength dirichletMetric (fun r => r ^ 2) s t =
      ((4 / 3 * (s ^ 3 - t ^ 3) : ℝ) : EReal) := by
  apply le_antisymm
  · have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    have htend := tendsto_const_nhds (x := 4 / 3 * (s ^ 3 - t ^ 3)) |>.add
      (lim.const_mul ((t - s) ^ 3 / 3))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at htend
    apply ge_of_tendsto (EReal.tendsto_coe.mpr htend)
    filter_upwards with n
    let d := (t - s) / (n + 1 : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr hst) (by positivity)
    let τ : Fin (n + 2) → ℝ := fun i => s + i.val * d
    have hm : StrictMono τ := fun _ _ h =>
      add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) _
    have hend : s + ↑(n + 1) * d = t := by
      dsimp [d]
      push_cast
      field_simp
      ring
    refine (directedPathLength_le_sum (τ := τ) hm (by simp [τ]) hend).trans ?_
    rw [sum_dirichletMetric_sq_uniform (n + 1) s hd.le, hend, EReal.coe_le_coe_iff]
    apply le_of_eq
    dsimp [d]
    push_cast
    field_simp
  · rw [le_directedPathLength_iff]
    intro n τ hτ hs ht
    rw [sum_dirichletMetric_sq hτ.monotone, hs, ht, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ =>
      pow_nonneg (sub_nonneg.mpr (hτ Fin.castSucc_lt_succ).le) _) (by norm_num))

end TauCeti
