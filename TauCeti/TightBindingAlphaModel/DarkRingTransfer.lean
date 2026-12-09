/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Soft-coupling attenuation and the dark-ring transfer matrix

For a dimensionless coupling `κ ≥ 0` the soft-coupling attenuation factor is
`softCoupling κ = 1 / (1 + κ) ∈ (0, 1]`, and the dark-ring transfer matrix on an index type `ι`
is the matrix `softCoupling κ • vecMulVec v v`, of rank at most one (exactly one when `v ≠ 0`).
It is positive semidefinite.

## Main results

* `TauCeti.softCoupling_bounds`: `0 < softCoupling κ ≤ 1` for `0 ≤ κ`.
* `TauCeti.darkRingTransfer_apply`: the entries `softCoupling κ * (v i * v j)`.
* `TauCeti.posSemidef_darkRingTransfer`: `darkRingTransfer κ v` is positive semidefinite
  for `0 ≤ κ`.
-/

public section

namespace TauCeti

/-- Soft-coupling attenuation factor `1 / (1 + κ)` for a dimensionless coupling `κ`. -/
noncomputable def softCoupling (κ : ℝ) : ℝ := 1 / (1 + κ)

theorem softCoupling_def (κ : ℝ) : softCoupling κ = 1 / (1 + κ) := by
  rw [softCoupling]

/-- For `0 ≤ κ`, the soft-coupling factor lies in `(0, 1]`. -/
theorem softCoupling_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < softCoupling κ ∧ softCoupling κ ≤ 1 := by
  rw [softCoupling_def]
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The dark-ring transfer matrix `softCoupling κ • vecMulVec v v` on an index type `ι`. -/
noncomputable def darkRingTransfer {ι : Type*} (κ : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  softCoupling κ • Matrix.vecMulVec v v

theorem darkRingTransfer_def {ι : Type*} (κ : ℝ) (v : ι → ℝ) :
    darkRingTransfer κ v = softCoupling κ • Matrix.vecMulVec v v := by
  rw [darkRingTransfer]

@[simp]
theorem darkRingTransfer_apply {ι : Type*} (κ : ℝ) (v : ι → ℝ) (i j : ι) :
    darkRingTransfer κ v i j = softCoupling κ * (v i * v j) := by
  simp [darkRingTransfer_def, Matrix.vecMulVec_apply]

/-- For `0 ≤ κ`, the dark-ring transfer matrix is positive semidefinite: it is a nonnegative
multiple of the Gram matrix `vecMulVec v v` (`Matrix.posSemidef_vecMulVec_self_star`). -/
theorem posSemidef_darkRingTransfer {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ)
    (v : ι → ℝ) : (darkRingTransfer κ v).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star v
  simp only [star_trivial] at h
  exact h.smul (softCoupling_bounds hκ).1.le

end TauCeti
