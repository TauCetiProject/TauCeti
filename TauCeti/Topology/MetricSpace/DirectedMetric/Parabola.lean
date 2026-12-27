/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Algebra.BigOperators.Fin

/-!
# Dirichlet length of the parabola

Each chord contributes the increment of the primitive of the negative squared velocity,
plus one third of the cube of the time step. On a uniform partition the total error
decays as the inverse square of the number of steps.
-/

public section

open Filter Topology

namespace TauCeti

/-- The Dirichlet sum along the parabola exceeds the negative energy by a cubic mesh term. -/
theorem sum_dirichletMetric_sq {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : Monotone τ) :
    (∑ i : Fin n, dirichletMetric (τ i.castSucc ^ 2, τ i.castSucc)
      (τ i.succ ^ 2, τ i.succ)) =
      ((-4 / 3 * (τ (Fin.last n) ^ 3 - τ 0 ^ 3) +
        (∑ i : Fin n, (τ i.succ - τ i.castSucc) ^ 3) / 3 : ℝ) : EReal) := by
  have step (a b : ℝ) (h : a ≤ b) :
      dirichletMetric (a ^ 2, a) (b ^ 2, b) =
        ((-4 / 3 * (b ^ 3 - a ^ 3) + (b - a) ^ 3 / 3 : ℝ) : EReal) := by
    obtain h | rfl := h.lt_or_eq
    · rw [dirichletMetric_of_lt h, EReal.coe_eq_coe_iff]
      have : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
      field_simp
      ring
    simp [dirichletMetric_self]
  simp only [fun i : Fin n ↦ step (τ i.castSucc) (τ i.succ) (hτ Fin.castSucc_lt_succ.le)]
  rw [← EReal.coe_finsetSum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have tel := Fin.sum_univ_succ_sub_castSucc (fun i ↦ τ i ^ 3)
  rw [tel]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- On any nondegenerate interval the Dirichlet length of the parabola is minus the
integral of its squared velocity. In particular its length on the unit interval is `-4/3`. -/
theorem directedPathLength_dirichletMetric_sq {s t : ℝ} (hst : s < t) :
    directedPathLength dirichletMetric (fun r ↦ r ^ 2) s t =
      ((-4 / 3 * (t ^ 3 - s ^ 3) : ℝ) : EReal) := by
  apply le_antisymm
  · have lim : Tendsto (fun n : ℕ ↦ ((-4 / 3 * (t ^ 3 - s ^ 3) +
        (t - s) ^ 3 * (1 / ((n : ℝ) + 1)) ^ 2 / 3 : ℝ) : EReal)) atTop
        (𝓝 ((-4 / 3 * (t ^ 3 - s ^ 3) : ℝ) : EReal)) := by
      rw [EReal.tendsto_coe]
      simpa using (tendsto_const_nhds (x := -4 / 3 * (t ^ 3 - s ^ 3))).add
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul
          ((t - s) ^ 3) |>.div_const 3)
    apply ge_of_tendsto lim
    filter_upwards with n
    let τ (i : Fin (n + 2)) := s + i.val * ((t - s) / (n + 1 : ℝ))
    have hτ : StrictMono τ := by
      intro i j hij
      have h : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
      exact add_lt_add_right (mul_lt_mul_of_pos_right h
        (div_pos (sub_pos.mpr hst) (by positivity))) _
    have hs : τ 0 = s := by simp [τ]
    have ht : τ (Fin.last (n + 1)) = t := by
      simp only [τ, Fin.val_last, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    refine (directedPathLength_le_sum hτ hs ht).trans_eq ?_
    rw [sum_dirichletMetric_sq hτ.monotone, hs, ht, EReal.coe_eq_coe_iff]
    have step (i : Fin (n + 1)) : τ i.succ - τ i.castSucc = (t - s) / (n + 1 : ℝ) := by
      simp [τ]
      ring
    simp only [step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  · refine le_directedPathLength_iff.mpr fun n τ hτ hs ht ↦ ?_
    rw [sum_dirichletMetric_sq hτ.monotone, hs, ht, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ ↦
      pow_nonneg (sub_nonneg.mpr (hτ Fin.castSucc_lt_succ).le) _) (by norm_num))

end TauCeti
