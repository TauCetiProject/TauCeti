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
`softCoupling κ = 1 / (1 + κ) ∈ (0, 1]`. The dark-ring transfer matrix on an index type `ι` is
the attenuated rank-one coupling `softCoupling κ • vecMulVec v v` through a single mode
`v : ι → ℝ`: it transfers the component of a state along `v` back onto `v`, scaled by
`softCoupling κ * (v ⬝ᵥ v)`, and annihilates everything orthogonal to `v`. It has rank at most one;
for `κ ≥ 0` it is positive semidefinite, of rank exactly one when `v ≠ 0`, while at `κ = -1` the
junk value `softCoupling (-1) = 0` makes it the zero matrix. It is not a transfer matrix in the
sense of the map `(ψ (n + 1), ψ n) ↦ (ψ (n + 2), ψ (n + 1))` of a one-dimensional recursion,
which is invertible; for `v ≠ 0` and at least two indices this matrix is singular.

Both definitions are fixed by the roadmap `TightBindingAlphaModel` (TauCetiRoadmap#4632, Conventions
"Soft-coupling and dark-ring transfer"; Layer 3.1 and 3.2), which owns them as new framework
definitions. Positive semidefiniteness is the statement that a rank-one summand `c • vecMulVec v v`
with `c ≥ 0` is a nonnegative quadratic form.

## Main results

* `TauCeti.goldenRatio.softCoupling_bounds`: `0 < softCoupling κ ≤ 1` for `0 ≤ κ`.
* `TauCeti.goldenRatio.darkRingTransfer_apply`: the entries `softCoupling κ * (v i * v j)`.
* `TauCeti.goldenRatio.posSemidef_darkRingTransfer`: `darkRingTransfer κ v` is positive semidefinite
  for `0 ≤ κ`.

The namespace `goldenRatio` follows the roadmap's naming. Nothing here depends on the golden ratio;
the only related fact on main is `SimpleGraph.largestEigenvalue_pathGraph_four`:
`(pathGraph 4).largestEigenvalue = Real.goldenRatio` (Bors #54850, GraphSpectra §3.4).
-/

public section

namespace TauCeti

namespace goldenRatio

/-- Soft-coupling attenuation factor `1 / (1 + κ)` for a dimensionless coupling `κ`. -/
noncomputable def softCoupling (κ : ℝ) : ℝ := 1 / (1 + κ)

theorem softCoupling_def (κ : ℝ) : softCoupling κ = 1 / (1 + κ) := by
  rw [softCoupling]

/-- For `0 ≤ κ`, the soft-coupling factor lies in `(0, 1]`. -/
theorem softCoupling_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < softCoupling κ ∧ softCoupling κ ≤ 1 := by
  rw [softCoupling_def]
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The dark-ring transfer matrix `softCoupling κ • vecMulVec v v` on an index type `ι`: the
attenuated rank-one coupling through the mode `v`, not the transfer matrix of a recursion. -/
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

end goldenRatio

end TauCeti
