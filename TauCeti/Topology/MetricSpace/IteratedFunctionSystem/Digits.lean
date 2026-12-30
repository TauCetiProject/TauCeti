/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Analysis.Real.OfDigits

/-!
# The iterated function system of base `b` expansions

For `b > 1` the maps `x ↦ (x + d) / b` of `ℝ`, for the digits `d < b`, put the digit `d` in front of
a base `b` expansion `0.d₀d₁d₂…`. So the value of an expansion as a function of its digits,
Mathlib's `Real.ofDigits`, is the coding map of this iterated function system.

## Main definitions and results

* `TauCeti.digitIFS`: the system of the maps `x ↦ (x + d) / b`.
* `TauCeti.isCodingMap_ofDigits`: `Real.ofDigits` is a coding map for it.
* `TauCeti.isAttractor_digitIFS`: its attractor is `[0, 1]`.
* `TauCeti.isSimilarity_digitIFS`: every map scales distances by exactly `b⁻¹`.
* `TauCeti.mapsTo_digitIFS_Ioo`, `TauCeti.disjoint_digitIFS_image_Ioo`: the maps send `(0, 1)` into
  itself, with disjoint images for different digits.
* `TauCeti.aedisjoint_digitIFS_image`: the images of subsets of `[0, 1]` under the maps of different
  digits overlap in a null set, for every measure that vanishes on points.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

variable {b : ℕ}

/-- The maps `x ↦ (x + d) / b` which put the digit `d` in front of a base `b` expansion. -/
noncomputable def digitIFS (hb : 1 < b) : IFS (Fin b) ℝ where
  toFun d x := (x + (d : ℕ)) / b
  ratio _ := (b : ℝ≥0)⁻¹
  ratio_pos _ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  lipschitz _ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, add_sub_add_right_eq_sub, abs_div, Nat.abs_cast,
      NNReal.coe_inv, NNReal.coe_natCast, div_eq_inv_mul]

/-- The map of the digit `d` is `x ↦ (x + d) / b`. -/
@[simp]
theorem digitIFS_apply (hb : 1 < b) (d : Fin b) (x : ℝ) : digitIFS hb d x = (x + (d : ℕ)) / b :=
  (rfl)

/-- Every map of the system has the ratio `b⁻¹`. -/
@[simp]
theorem digitIFS_ratio (hb : 1 < b) (d : Fin b) : (digitIFS hb).ratio d = (b : ℝ≥0)⁻¹ :=
  (rfl)

/-- The value of a base `b` expansion is a coding map for `TauCeti.digitIFS`. -/
theorem isCodingMap_ofDigits (hb : 1 < b) : (digitIFS hb).IsCodingMap Real.ofDigits where
  continuous := Real.continuous_ofDigits
  apply_eq d := by
    rw [Real.ofDigits_eq_add_tail d]
    simp [digitIFS]
    ring

/-- The attractor of the maps `x ↦ (x + d) / b`, for the digits `d < b`, is `[0, 1]`: every point of
`[0, 1]` has a base `b` expansion. -/
theorem isAttractor_digitIFS (hb : 1 < b) : (digitIFS hb).IsAttractor (Icc 0 1) where
  isCompact := isCompact_Icc
  nonempty := by simp
  iUnion_image_eq := by
    have h : range (Real.ofDigits (b := b)) = Icc 0 1 :=
      Subset.antisymm
        (range_subset_iff.2 fun d ↦ ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩)
        (Real.ofDigits_SurjOn hb).subset_range
    rw [← h, (isCodingMap_ofDigits hb).iUnion_image_range]

/-- The maps `x ↦ (x + d) / b` are similarities of ratio `b⁻¹`. -/
theorem isSimilarity_digitIFS (hb : 1 < b) : (digitIFS hb).IsSimilarity where
  dist_image d x y := by simp [Real.dist_eq, div_eq_inv_mul]

/-- The map of every digit sends `(0, 1)` into itself. -/
theorem mapsTo_digitIFS_Ioo (hb : 1 < b) (d : Fin b) :
    MapsTo (digitIFS hb d) (Ioo 0 1) (Ioo 0 1) := by
  intro x hx
  have hb₀ : (0 : ℝ) < b := by positivity
  have hd : ((d : ℕ) : ℝ) + 1 ≤ b := mod_cast d.isLt
  rw [digitIFS_apply]
  exact ⟨div_pos (add_pos_of_pos_of_nonneg hx.1 (Nat.cast_nonneg _)) hb₀,
    (div_lt_one hb₀).2 (by linarith [hx.2])⟩

/-- The map of every digit sends `[0, 1]` into itself. -/
theorem mapsTo_digitIFS_Icc (hb : 1 < b) (d : Fin b) :
    MapsTo (digitIFS hb d) (Icc 0 1) (Icc 0 1) := by
  simpa [closure_Ioo zero_ne_one] using
    (mapsTo_digitIFS_Ioo hb d).closure ((digitIFS hb).continuous d)

/-- The images of `(0, 1)` under the maps of two different digits are disjoint. -/
theorem disjoint_digitIFS_image_Ioo (hb : 1 < b) {d d' : Fin b} (h : d ≠ d') :
    Disjoint (digitIFS hb d '' Ioo 0 1) (digitIFS hb d' '' Ioo 0 1) := by
  wlog hlt : d < d' generalizing d d'
  · exact (this h.symm (h.lt_or_gt.resolve_left hlt)).symm
  have hd : ((d : ℕ) : ℝ) + 1 ≤ (d' : ℕ) := mod_cast hlt
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rw [digitIFS_apply, digitIFS_apply, div_left_inj₀ (by positivity)] at hxy
  linarith [hx.2, hy.1]

/-- The images of two subsets of `[0, 1]` under the maps of two different digits overlap in a set of
measure zero, for every measure on `ℝ` that vanishes on points. -/
theorem aedisjoint_digitIFS_image (hb : 1 < b) {μ : Measure ℝ} [NullSingletonClass μ] {d d' : Fin b}
    (h : d ≠ d') {A A' : Set ℝ} (hA : A ⊆ Icc 0 1) (hA' : A' ⊆ Icc 0 1) :
    AEDisjoint μ (digitIFS hb d '' A) (digitIFS hb d' '' A') := by
  have key (d : Fin b) : digitIFS hb d '' Icc 0 1 =ᵐ[μ] digitIFS hb d '' Ioo 0 1 := by
    rw [← insert_right_Ico zero_le_one, ← insert_left_Ioo one_pos, image_insert_eq, image_insert_eq]
    exact (insert_ae_eq_self _ _).trans (insert_ae_eq_self _ _)
  exact ((disjoint_digitIFS_image_Ioo hb h).aedisjoint.congr (key d) (key d')).mono
    (image_mono hA) (image_mono hA')

end TauCeti
