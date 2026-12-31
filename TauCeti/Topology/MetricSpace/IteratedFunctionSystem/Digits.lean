/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap
import TauCeti.Analysis.Real.OfDigits
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.SMulAdd

/-!
# The iterated function system of base `b` expansions

For `b > 1` the maps `x ↦ (x + d) / b` of `ℝ`, for the digits `d < b`, put the digit `d` in front of
a base `b` expansion `0.d₀d₁d₂…`. So the value of an expansion as a function of its digits,
Mathlib's `Real.ofDigits`, is the coding map of this iterated function system.

## Main definitions and results

* `TauCeti.digitIFS`: the system of the maps `x ↦ (x + d) / b`.
* `TauCeti.isSimilarity_digitIFS`: it is a similarity system.
* `TauCeti.isCodingMap_ofDigits`: `Real.ofDigits` is a coding map for it.
* `TauCeti.isAttractor_digitIFS`: its attractor is `[0, 1]`.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

variable {b : ℕ}

/-- The maps `x ↦ (x + d) / b` which put the digit `d` in front of a base `b` expansion. -/
noncomputable def digitIFS (hb : 1 < b) : IFS (Fin b) ℝ :=
  smulAddIFS (fun _ ↦ (b : ℝ)⁻¹) (fun d ↦ (d : ℕ) / b)
    (fun _ ↦ inv_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hb)))
    (fun _ ↦ by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb))

/-- The map of the digit `d` is `x ↦ (x + d) / b`. -/
@[simp]
theorem digitIFS_apply (hb : 1 < b) (d : Fin b) (x : ℝ) : digitIFS hb d x = (x + (d : ℕ)) / b := by
  rw [digitIFS, smulAddIFS_apply, smul_eq_mul, inv_mul_eq_div, ← add_div]

/-- Every map of the system has the ratio `b⁻¹`. -/
@[simp]
theorem digitIFS_ratio (hb : 1 < b) (d : Fin b) : (digitIFS hb).ratio d = (b : ℝ≥0)⁻¹ := by
  simp [digitIFS]

/-- The maps `x ↦ (x + d) / b` form a similarity system. -/
theorem isSimilarity_digitIFS (hb : 1 < b) : (digitIFS hb).IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The value of a base `b` expansion is a coding map for `TauCeti.digitIFS`. -/
theorem isCodingMap_ofDigits (hb : 1 < b) : (digitIFS hb).IsCodingMap Real.ofDigits where
  continuous := Real.continuous_ofDigits
  apply_eq d := by
    rw [Real.ofDigits_eq_add_tail d]
    simp [digitIFS]
    ring

/-- The attractor of the maps `x ↦ (x + d) / b`, `d < b`, is `[0, 1]`: every point of `[0, 1]` has a
base `b` expansion. -/
theorem isAttractor_digitIFS (hb : 1 < b) : (digitIFS hb).IsAttractor (Icc 0 1) where
  isCompact := isCompact_Icc
  nonempty := by simp
  iUnion_image_eq := by
    have h : range (Real.ofDigits (b := b)) = Icc 0 1 :=
      Subset.antisymm
        (range_subset_iff.2 fun d ↦ ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩)
        (Real.ofDigits_SurjOn hb).subset_range
    rw [← h, (isCodingMap_ofDigits hb).iUnion_image_range]

end TauCeti
