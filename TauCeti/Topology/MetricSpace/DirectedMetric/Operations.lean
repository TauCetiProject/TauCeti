/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Inv

/-!
# Operations on directed metrics

Negation exchanges the two signs of directed metric in Das, Dauvergne and Virág,
*Upper tail large deviations of the directed landscape*, Definition 3.1.
The positive sign refers to the direction of the triangle inequality. For instance,
a difference of potentials can take negative values.

Both signs admit addition and nonnegative scaling. Taking a pointwise infimum preserves
the negative sign and taking a pointwise supremum preserves the positive sign.
-/

public section

namespace TauCeti

variable {X : Type*} {e f : X → X → EReal} {ι : Sort*}

/-- Negative directed metrics are closed under pointwise addition. -/
theorem IsNegativeDirectedMetric.add (he : IsNegativeDirectedMetric e)
    (hf : IsNegativeDirectedMetric f) : IsNegativeDirectedMetric (e + f) where
  self x := by simp [he.self, hf.self]
  ne_top x y := EReal.add_ne_top (he.ne_top x y) (hf.ne_top x y)
  triangle x y z := by
    simp only [Pi.add_apply, add_add_add_comm (e x y) (f x y)]
    exact add_le_add (he.triangle x y z) (hf.triangle x y z)

/-- Multiplication by a nonnegative real preserves negative directed metrics. -/
theorem IsNegativeDirectedMetric.const_mul (he : IsNegativeDirectedMetric e) {c : ℝ} (hc : 0 ≤ c) :
    IsNegativeDirectedMetric (fun x y ↦ (c : EReal) * e x y) where
  self x := by simp [he.self]
  ne_top x y := (EReal.mul_ne_top _ _).mpr
    ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.mpr hc),
      .inl (EReal.coe_ne_top _), .inr (he.ne_top x y)⟩
  triangle x y z := by
    rw [← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)]
    exact mul_le_mul_of_nonneg_left (he.triangle x y z) (EReal.coe_nonneg.mpr hc)

/-- A nonempty pointwise infimum of negative directed metrics is a negative directed metric. -/
theorem IsNegativeDirectedMetric.iInf [Nonempty ι] {d : ι → X → X → EReal}
    (h : ∀ i, IsNegativeDirectedMetric (d i)) :
    IsNegativeDirectedMetric (fun x y ↦ ⨅ i, d i x y) where
  self x := by simp [fun i ↦ (h i).self x]
  ne_top x y := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((iInf_le _ i).trans_lt (lt_top_iff_ne_top.mpr ((h i).ne_top x y))).ne
  triangle x y z := le_iInf fun i ↦
    (add_le_add (iInf_le _ i) (iInf_le _ i)).trans ((h i).triangle x y z)

/-- Positive directed metrics are closed under pointwise addition. -/
theorem IsPositiveDirectedMetric.add (he : IsPositiveDirectedMetric e)
    (hf : IsPositiveDirectedMetric f) : IsPositiveDirectedMetric (e + f) := by
  have h : (fun x y ↦ -(e + f) x y) = (fun x y ↦ -e x y) + (fun x y ↦ -f x y) := by
    funext x y
    simp only [Pi.add_apply, EReal.neg_add (.inl (he.ne_bot x y)) (.inr (hf.ne_bot x y)),
      sub_eq_add_neg]
  rw [← isNegativeDirectedMetric_neg_iff, h]
  exact (isNegativeDirectedMetric_neg_iff.mpr he).add (isNegativeDirectedMetric_neg_iff.mpr hf)

/-- Multiplication by a nonnegative real preserves positive directed metrics. -/
theorem IsPositiveDirectedMetric.const_mul (he : IsPositiveDirectedMetric e) {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveDirectedMetric (fun x y ↦ (c : EReal) * e x y) := by
  rw [← isNegativeDirectedMetric_neg_iff]
  simpa only [mul_neg] using (isNegativeDirectedMetric_neg_iff.mpr he).const_mul hc

/-- A nonempty pointwise supremum of positive directed metrics is a positive directed metric. -/
theorem IsPositiveDirectedMetric.iSup [Nonempty ι] {d : ι → X → X → EReal}
    (h : ∀ i, IsPositiveDirectedMetric (d i)) :
    IsPositiveDirectedMetric (fun x y ↦ ⨆ i, d i x y) where
  self x := by simp [fun i ↦ (h i).self x]
  ne_bot x y := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((bot_lt_iff_ne_bot.mpr ((h i).ne_bot x y)).trans_le (le_iSup (fun j ↦ d j x y) i)).ne'
  triangle x y z := iSup_le fun i ↦
    ((h i).triangle x y z).trans (add_le_add (le_iSup (fun j ↦ d j x y) i)
      (le_iSup (fun j ↦ d j y z) i))

/-- Every pseudometric gives a positive directed metric. -/
theorem isPositiveDirectedMetric_dist [PseudoMetricSpace X] :
    IsPositiveDirectedMetric (fun x y : X ↦ ↑(dist x y)) where
  self x := by simp
  ne_bot _ _ := EReal.coe_ne_bot _
  triangle x y z := by exact_mod_cast dist_triangle x y z

/-- Potential differences telescope along any two-step path, even when costs are negative. -/
theorem directedMetric_sub_triangle_eq (u : X → ℝ) (x y z : X) :
    ((u z - u x : ℝ) : EReal) = ↑(u y - u x) + ↑(u z - u y) := by
  rw [← EReal.coe_add, add_comm, sub_add_sub_cancel]

/-- Potential differences give a positive directed metric with equality in every triangle. -/
theorem isPositiveDirectedMetric_sub (u : X → ℝ) :
    IsPositiveDirectedMetric (fun x y ↦ ↑(u y - u x)) where
  self x := by simp
  ne_bot _ _ := EReal.coe_ne_bot _
  triangle x y z := (directedMetric_sub_triangle_eq u x y z).le

end TauCeti
