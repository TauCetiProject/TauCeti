/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Shift

/-!
# Matrices of the unilateral shifts

Over a normed field `𝕜`, the output-first matrices (`ContinuousLinearMap.matrixCoeff`) of the two
unilateral shifts on `C₀(ℕ, 𝕜)` have the entry `1` on one line parallel to the diagonal, and `0`
elsewhere.

* The backward shift `(cₙ) ↦ (cₙ₊₁)` has its entries `1` at `(i, i + 1)`
  (`ZeroAtInftyContinuousMap.matrixCoeff_leftShift_apply`).
* The forward shift, which inserts a zero at the head, has its entries `1` at `(j + 1, j)`
  (`ZeroAtInftyContinuousMap.matrixCoeff_rightShift_apply`).
-/

public section

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable (𝕜 : Type*) [NormedField 𝕜]

/-- The matrix of the backward shift has the entries `1` at `(i, i + 1)` and `0` elsewhere. -/
@[simp]
theorem matrixCoeff_leftShift_apply (i j : ℕ) :
    (leftShift 𝕜 𝕜).matrixCoeff i j = if j = i + 1 then 1 else 0 := by
  simp [ContinuousLinearMap.matrixCoeff_apply, single_apply, eq_comm]

/-- The matrix of the forward shift has the entries `1` at `(j + 1, j)` and `0` elsewhere. -/
@[simp]
theorem matrixCoeff_rightShift_apply (i j : ℕ) :
    (rightShift 𝕜 𝕜).matrixCoeff i j = if i = j + 1 then 1 else 0 := by
  simp [ContinuousLinearMap.matrixCoeff_apply, single_apply]

end ZeroAtInftyContinuousMap
