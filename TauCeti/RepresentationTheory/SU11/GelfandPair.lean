/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.RepresentationTheory.SU11.Borel
public import TauCeti.RepresentationTheory.SU11.Euler

/-!
# `(SU(1,1), K)` is a Gel'fand pair

Let `K = {k_α}` be the diagonal subgroup of `SU(1,1)` (`TauCeti.SU11.diagonalSubgroup`). The
transpose is a continuous involutive anti-automorphism of `SU(1,1)`, and in Euler angles it
exchanges the outer angles, `g(α, t, γ)ᵀ = g(γ, t, α) = k_{γ-α} g(α, t, γ) k_{α-γ}`, so it maps
every element into its double coset `K g K` (`TauCeti.SU11.exists_transpose_eq_mul_mul`).
By Gel'fand's criterion (`MeasureTheory.Measure.isGelfandPair_of_antiAut`), `(SU(1,1), K)` is a
Gel'fand pair for every Haar measure of `SU(1,1)`, for instance for the Haar measure
`TauCeti.SU11.eulerHaar` in Euler angles: the convolution of continuous compactly supported
functions on `SU(1,1)` that are invariant under left and right multiplication by the rotations
is commutative (`TauCeti.SU11.isGelfandPair_diagonalSubgroup`).

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.1, Example 3,
  pp. 215–216, and Problem 8(b), p. 231.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §8, (II), pp. 26–27.
-/

public section

open MeasureTheory

namespace TauCeti.SU11

/-- The transpose of `g` lies in the double coset `K g K` of the diagonal subgroup `K`: in Euler
angles, `g(α, t, γ)ᵀ = g(γ, t, α) = k_{γ-α} g(α, t, γ) k_{α-γ}`. -/
theorem exists_transpose_eq_mul_mul (g : SU11) :
    ∃ k₁ ∈ diagonalSubgroup, ∃ k₂ ∈ diagonalSubgroup, g.transpose = k₁ * g * k₂ := by
  obtain ⟨α, t, γ, -, -, -, rfl⟩ := exists_euler_eq g
  refine ⟨rotation (γ - α), rotation_mem_diagonalSubgroup _, rotation (α - γ),
    rotation_mem_diagonalSubgroup _, ?_⟩
  calc
    _ = rotation γ * boost t * rotation α := by rw [transpose_euler, euler_def]
    _ = (rotation (γ - α) * rotation α) * boost t * (rotation γ * rotation (α - γ)) := by
      rw [← rotation_add, ← rotation_add, sub_add_cancel, add_sub_cancel]
    _ = rotation (γ - α) * euler α t γ * rotation (α - γ) := by simp only [euler_def, mul_assoc]

/-- **`(SU(1,1), K)` is a Gel'fand pair** for the diagonal subgroup `K = {k_α}` and every Haar
measure of `SU(1,1)`: the convolution of continuous compactly supported functions that are
invariant under left and right multiplication by the rotations is commutative. -/
theorem isGelfandPair_diagonalSubgroup (μ : Measure SU11) [μ.IsHaarMeasure] :
    μ.IsGelfandPair diagonalSubgroup :=
  Measure.isGelfandPair_of_antiAut μ diagonalSubgroup continuous_transpose transpose_mul
    transpose_transpose exists_transpose_eq_mul_mul

end TauCeti.SU11
