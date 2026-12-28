/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Maps that multiply all distances by a real factor

Let `f : X → Y` be a map between pseudometric spaces with
`dist (f x) (f x') = a * dist x x'` for a real number `a`. Mathlib's `Dilation` bundles such maps
when `a` is positive. Here `a = 0` is allowed, so `f` may collapse `X` to points at distance `0`,
and the statements apply to the family of all rescalings of one space. The factor `a` can be
negative only if all distances of `X` are `0`.

* `Bornology.IsBounded.boundedSpace_of_dist_eq_mul`: if `a ≠ 0` and the range of `f` is bounded,
  then `X` is bounded.
* `DenseRange.diam_univ_eq_mul_of_dist_eq_mul`: if `f` has dense range, the diameter of `Y` is `a`
  times that of `X`.
-/

public section

open Metric Set

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {a : ℝ}

/-- If a map with bounded range multiplies all distances by `a ≠ 0`, its source is bounded. -/
theorem Bornology.IsBounded.boundedSpace_of_dist_eq_mul (hb : Bornology.IsBounded (range f))
    (h : ∀ x x', dist (f x) (f x') = a * dist x x') (ha : a ≠ 0) : BoundedSpace X := by
  have hf : AntilipschitzWith (Real.nnabs a⁻¹) f := .of_le_mul_dist fun x x' ↦ calc
    dist x x' = a⁻¹ * dist (f x) (f x') := by rw [h, inv_mul_cancel_left₀ ha]
    _ ≤ Real.nnabs a⁻¹ * dist (f x) (f x') := by
      gcongr
      exact le_abs_self _
  exact ⟨by simpa using hf.isBounded_preimage hb⟩

/-- If a map with dense range multiplies all distances by `a`, it multiplies the diameter by `a`.
Unbounded spaces have diameter `0` in Lean, and the formula holds for them too. -/
theorem DenseRange.diam_univ_eq_mul_of_dist_eq_mul (hf : DenseRange f)
    (h : ∀ x x', dist (f x) (f x') = a * dist x x') :
    diam (univ : Set Y) = a * diam (univ : Set X) := by
  have he : ediam (univ : Set Y) = a.toNNReal * ediam (univ : Set X) := by
    rw [← hf.closure_eq, ediam_closure, ← image_univ]
    simp only [ediam, iSup_image, ENNReal.mul_iSup,
      TauCeti.edist_eq_toNNReal_mul_of_dist_eq_mul (h _ _)]
  have hmax : diam (univ : Set Y) = max a 0 * diam (univ : Set X) := by
    simp [diam, he]
  obtain ha | ha := le_or_gt 0 a
  · rwa [max_eq_left ha] at hmax
  · -- a negative factor forces all distances of `X` to be `0`
    have hX : diam (univ : Set X) = 0 := le_antisymm
      (diam_le_of_forall_dist_le le_rfl fun x _ x' _ ↦
        nonpos_of_mul_nonneg_right (h x x' ▸ dist_nonneg) ha) diam_nonneg
    rw [hmax, hX, mul_zero, mul_zero]
