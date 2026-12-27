/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Enclosure.ProjectionConstants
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

/-- The Dirichlet sum along the parabola equals the negative energy plus one third
of the sum of cubed time steps. -/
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

/-- For a uniform partition into `n + 1` steps, the correction to the negative energy
of the parabola is the cube of the interval length divided by `3 (n + 1)²`. -/
theorem sum_dirichletMetric_sq_uniformNode {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    let τ := uniformNode s t (n + 1)
    (∑ i : Fin (n + 1), dirichletMetric (τ i.val ^ 2, τ i.val)
      (τ (i.val + 1) ^ 2, τ (i.val + 1))) =
      ((-4 / 3 * (t ^ 3 - s ^ 3) +
        (t - s) ^ 3 / (3 * ((n : ℝ) + 1) ^ 2) : ℝ) : EReal) := by
  let σ (i : Fin (n + 2)) := uniformNode s t (n + 1) i.val
  have hm : Monotone σ := fun _ _ hij ↦ uniformNode_monotone hst _ hij
  refine (sum_dirichletMetric_sq hm).trans ?_
  simp only [σ, Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
    uniformNode_zero, uniformNode_self _ _ (Nat.succ_ne_zero n), uniformNode_succ_sub,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, EReal.coe_eq_coe_iff]
  field_simp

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
    let τ (i : Fin (n + 2)) := uniformNode s t (n + 1) i.val
    have hτ : StrictMono τ := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ sub_pos.mp ?_
      rw [show τ i.succ - τ i.castSucc = (t - s) / ↑(n + 1) from
        uniformNode_succ_sub s t (n + 1) i.val]
      exact div_pos (sub_pos.mpr hst) (by positivity)
    refine (directedPathLength_le_sum hτ (uniformNode_zero _ _ _)
      (uniformNode_self s t (Nat.succ_ne_zero n))).trans_eq ?_
    refine (sum_dirichletMetric_sq_uniformNode hst.le n).trans ?_
    rw [EReal.coe_eq_coe_iff]
    field_simp
  · refine le_directedPathLength_iff.mpr fun n τ hτ hs ht ↦ ?_
    rw [sum_dirichletMetric_sq hτ.monotone, hs, ht, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ ↦
      pow_nonneg (sub_nonneg.mpr (hτ Fin.castSucc_lt_succ).le) _) (by norm_num))

end TauCeti
