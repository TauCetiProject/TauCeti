/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse

/-!
# Corner factorization near the identity

Let `ε : n → ℤˣ` be a sign vector. Every matrix near `1` factors as `x' * a * x` with `a` block
diagonal for `ε` and `x' - 1`, `x - 1` in the two off-diagonal corner blocks. With the identity
theorem `TauCeti.DiscreteSeries.eq_of_analyticAt_of_eventually_eq` on `U(ε)`, this reduces an
identity between analytic functions on `U(ε)` that are invariant under the corner factors to block
diagonal matrices near `1`.

## Main results

* `TauCeti.DiscreteSeries.eventually_exists_eq_corner_mul_mul_corner`: every matrix `g` near `1`
  is `x' * a * x` with `a` block diagonal for `ε` and in a prescribed neighbourhood of `1`, `x' - 1`
  in the lower left corner block (rows of sign `-1`, columns of sign `1`) and `x - 1` in the upper
  right one.

## Implementation notes

The corner factorization is the local block triangular factorization
`TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup` for the constant signs `1`
and the two-level order `i ↦ -ε i`, followed by splitting off the block diagonal part
`Matrix.compactPart ε` of the upper triangular factor.

## Provenance

Adapted from `New.eventually_exists_eq_corner_mul_mul_corner` in
`src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix Filter Topology

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-! ### Factorisation near the identity -/

omit [Fintype n] [DecidableEq n] in
/-- If `b` is upper triangular for the two-level order `i ↦ -ε i`, then `b` minus its block
diagonal part lies in the upper right corner block. -/
private theorem isInCornerBlock_sub_compactPart {b : Matrix n n ℂ}
    (hb : b.BlockTriangular fun i ↦ -(ε i : ℤ)) :
    Matrix.IsInCornerBlock (b - Matrix.compactPart ε b) ε 1 (-1) := by
  refine Matrix.isInCornerBlock_iff.2 fun i j hij ↦ ?_
  by_cases h_sign : ε i = ε j
  · simp [h_sign]
  · have h_signs : ε i = -1 ∧ ε j = 1 := by
      rcases Int.units_eq_one_neg_or_neg_one h_sign with h | h
      · exact absurd h hij
      · exact h
    simp [h_sign, hb (neg_lt_neg_iff.2 (Int.units_coe_lt_coe_iff.2 h_signs))]

open scoped Matrix.Norms.L2Operator in
/-- Each matrix `g` near `1` is `x' * a * x` with `a` block diagonal and in a given neighbourhood
`P` of `1`, with `x - 1` in the upper right block (rows of sign `1`, columns of sign `-1`) and
`x' - 1` in the lower left block. -/
theorem eventually_exists_eq_corner_mul_mul_corner (ε : n → ℤˣ) {P : Set (Matrix n n ℂ)}
    (hP : P ∈ 𝓝 1) :
    ∀ᶠ g : Matrix n n ℂ in 𝓝 1, ∃ x' a x : Matrix n n ℂ,
      Matrix.IsInCornerBlock (x' - 1) ε (-1) 1 ∧ a ∈ Fock.blockDiagonalSubalgebra ε ∧ a ∈ P ∧
        Matrix.IsInCornerBlock (x - 1) ε 1 (-1) ∧ g = x' * a * x := by
  -- Factor `g = (1 + L Z) * b` with `L Z` strictly lower and `b` upper triangular for the
  -- two-level order `-ε`; then `a` is the block diagonal part of `b` and `x = a⁻¹ * b`.
  let o : n → ℤ := fun i ↦ -(ε i : ℤ)
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask 1 o).restrictScalars ℝ
  let D : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := entryMask fun i j ↦ ε i = ε j
  obtain ⟨ψ, ⟨hψ, hψ_one⟩, h_fac⟩ :=
    exists_eventually_eq_mul_blockTriangularGroup 1 o L (E := fun Z ↦ 1 + Z)
      (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1)
      (fun _ ↦ by simp) fun Z ↦ by
        ext i j
        by_cases h : o j < o i <;> simp [L, h]
  have h_cont : ContinuousAt (fun y ↦ D (1 + (1 - L) (ψ y))) 1 :=
    D.continuous.continuousAt.comp (continuousAt_const.add
      ((1 - L).continuous.continuousAt.comp hψ.continuousAt))
  have hD (m : Matrix n n ℂ) : D m = Matrix.compactPart ε m := by
    ext
    simp [D]
  have h_one : D (1 + (1 - L) (ψ 1)) = 1 := by
    rw [hψ_one, map_zero, add_zero, hD, Matrix.compactPart_one]
  have h_near : ∀ᶠ y : Matrix n n ℂ in 𝓝 1,
      D (1 + (1 - L) (ψ y)) ∈ P ∧ (D (1 + (1 - L) (ψ y))).det ≠ 0 := by
    rw [ContinuousAt, h_one] at h_cont
    exact h_cont.eventually (p := fun m ↦ m ∈ P ∧ m.det ≠ 0) (Filter.Eventually.and hP
      ((continuous_id.matrix_det).continuousAt.eventually_ne (by simp)))
  filter_upwards [h_fac, h_near] with y hy ⟨ha_near, ha_det⟩
  obtain ⟨b, hb, hb_tri, -, -, hy_eq⟩ := hy (by simp)
  rw [← hb] at ha_near ha_det
  have ha_mem : D b ∈ Fock.blockDiagonalSubalgebra ε :=
    hD b ▸ Matrix.compactPart_mem_blockDiagonalSubalgebra ε _
  have h_upper : Matrix.IsInCornerBlock ((b : Matrix n n ℂ) - D b) ε 1 (-1) :=
    hD b ▸ isInCornerBlock_sub_compactPart (TauCeti.mem_blockTriangularGroup_iff.1 hb_tri)
  refine ⟨1 + L (ψ y), D b, (D b)⁻¹ * b,
    Matrix.isInCornerBlock_iff.2 fun i j hij ↦ ?_, ha_mem, ha_near, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    have h_not : ¬(o j < o i) := fun h ↦
      hij (by simpa using Int.units_coe_lt_coe_iff.1 (neg_lt_neg_iff.1 h))
    simp [L, h_not]
  · have h_sub :
        (D b)⁻¹ * (b : Matrix n n ℂ) - 1 = (D b)⁻¹ * ((b : Matrix n n ℂ) - D b) * 1 := by
      rw [mul_one, mul_sub, nonsing_inv_mul _ ha_det.isUnit]
    rw [h_sub]
    exact h_upper.mul_mul (Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
      (Matrix.nonsing_inv_mem ha_mem)) (Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
      (one_mem _))
  · exact hy_eq.trans (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ ha_det.isUnit])

end TauCeti.DiscreteSeries
