/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Attenuation factor and the scaled rank-one Gram matrix

For a dimensionless coupling `κ ≥ 0` the attenuation factor is
`softCoupling κ = 1 / (1 + κ) ∈ (0, 1]`. The scaled rank-one Gram matrix of a vector `v : ι → ℝ` is
`scaledRankOneGram κ v = softCoupling κ • vecMulVec v v`, with entries
`softCoupling κ * (v i * v j)`. It has rank at most one, and for `κ ≥ 0` it is positive
semidefinite.

## Where the shape comes from

The Gram origin is QuantumFoundations §4.2 (variance and uncertainty relations): the Gram
determinant and the Cauchy–Schwarz saturation of `main` (#54096), with the commutator form of
uncertainty (#54659). GraphSpectra §1.5 (the variational formula for algebraic connectivity)
is the spectral side: the Laplacian of the graph is a sum of edge terms, and by Fiedler's
variational formula its quadratic form is controlled by these rank-one terms. On `main`,
`SimpleGraph.lapMatrix_eq_sum_edgeLapMatrix` writes the Laplacian as a sum of edge
terms. On `main`, `SimpleGraph.lapMatrix_eq_sum_edgeLapMatrix` writes `L = ∑_e L_e`, where
each edge term `L_e` is the rank-one Gram matrix `(e_i - e_j)(e_i - e_j)ᵀ` of an edge `e = {i, j}`.
A scaled rank-one Gram matrix with a nonnegative scalar has this same shape with a general vector
`v` in place of `e_i - e_j`. This file proves the scalar bounds and positive semidefiniteness for
such a term. It does not state the edge decomposition itself.

## Main results

* `TauCeti.goldenRatio.softCoupling_bounds`: `0 < softCoupling κ ≤ 1` for `0 ≤ κ`.
* `TauCeti.goldenRatio.scaledRankOneGram_apply`: the entries `softCoupling κ * (v i * v j)`.
* `TauCeti.goldenRatio.posSemidef_scaledRankOneGram`: `scaledRankOneGram κ v` is positive
  semidefinite for `0 ≤ κ`.

The namespace `goldenRatio` is historical; nothing here depends on the golden ratio.
-/

public section

namespace TauCeti

namespace goldenRatio

/-- Attenuation factor `1 / (1 + κ)` for a dimensionless coupling `κ`. -/
noncomputable def softCoupling (κ : ℝ) : ℝ := 1 / (1 + κ)

theorem softCoupling_def (κ : ℝ) : softCoupling κ = 1 / (1 + κ) := by
  rw [softCoupling]

/-- For `0 ≤ κ`, the attenuation factor lies in `(0, 1]`. -/
theorem softCoupling_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < softCoupling κ ∧ softCoupling κ ≤ 1 := by
  rw [softCoupling_def]
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The scaled rank-one Gram matrix `softCoupling κ • vecMulVec v v` on an index type `ι`. -/
noncomputable def scaledRankOneGram {ι : Type*} (κ : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  softCoupling κ • Matrix.vecMulVec v v

theorem scaledRankOneGram_def {ι : Type*} (κ : ℝ) (v : ι → ℝ) :
    scaledRankOneGram κ v = softCoupling κ • Matrix.vecMulVec v v := by
  rw [scaledRankOneGram]

@[simp]
theorem scaledRankOneGram_apply {ι : Type*} (κ : ℝ) (v : ι → ℝ) (i j : ι) :
    scaledRankOneGram κ v i j = softCoupling κ * (v i * v j) := by
  simp [scaledRankOneGram_def, Matrix.vecMulVec_apply]

/-- For `0 ≤ κ`, the scaled rank-one Gram matrix is positive semidefinite: it is a nonnegative
multiple of the Gram matrix `vecMulVec v v` (`Matrix.posSemidef_vecMulVec_self_star`). -/
theorem posSemidef_scaledRankOneGram {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ)
    (v : ι → ℝ) : (scaledRankOneGram κ v).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star v
  simp only [star_trivial] at h
  exact h.smul (softCoupling_bounds hκ).1.le

end goldenRatio

end TauCeti
