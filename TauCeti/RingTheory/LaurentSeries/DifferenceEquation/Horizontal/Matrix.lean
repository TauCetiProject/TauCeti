/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Horizontal
public import TauCeti.RingTheory.LaurentSeries.Matrix

/-!
# Horizontal matrices for Laurent difference systems

A horizontal map from a system with matrix `B` to a system with matrix `A` satisfies
`G(qX) B = A G(X)`. The source and target can have different ranks.

* For invertible systems the general criterion `isHorizontal_iff_mem_horizontalIsos`
  identifies invertible solutions with horizontal isomorphisms.
* For perturbations `1 + A` and `1 + B` in an ideal, nonresonance modulo the ideal
  forces horizontal maps to be constant modulo it. If the ideal is nilpotent,
  invertibility is equivalent to invertibility of the constant coefficient.
-/

public section

open scoped LaurentSeries
open Matrix HahnSeries TauCeti.MatrixDifferenceSystem

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {q : Rˣ} {m n : Type*}
  [Fintype n] [DecidableEq n] {A B G : Matrix n n R⸨X⸩}

section
variable [Fintype m] [DecidableEq m] {I : Ideal R}
  {A : Matrix m m R⸨X⸩}
  (hq : ∀ k : ℤ, k ≠ 0 → ∀ x : R, ((↑(q ^ k) : R) - 1) * x ∈ I → x ∈ I)
  (ha : CoeffsIn I A) (hb : CoeffsIn I B)

include ha hb hq in
/-- A horizontal matrix agrees with its constant coefficient modulo the ideal. -/
theorem coeffsIn_sub_map_C_matrixConstantCoeff_of_isHorizontal (G : Matrix m n R⸨X⸩)
    (hg : IsHorizontal (rescale q) (1 + B) (1 + A) G) :
    CoeffsIn I (G - (matrixConstantCoeff G).map C) := by
  apply CoeffsIn.sub_map_C_matrixConstantCoeff_of_map_rescale_sub hq
  rw [(isHorizontal_one_add_iff G).mp hg]
  exact (ha.mul_right _).sub (hb.mul_left _)

end

/-- A horizontal map between square systems is invertible exactly when its
constant coefficient is invertible, for a nilpotent ideal of perturbations and
assuming `q ^ k - 1` is cancellable modulo that ideal for every nonzero `k`. -/
theorem _root_.TauCeti.MatrixDifferenceSystem.IsHorizontal.isUnit_iff_isUnit_matrixConstantCoeff
    {I : Ideal R} (hI : IsNilpotent I)
    (hq : ∀ k : ℤ, k ≠ 0 → ∀ x : R, ((↑(q ^ k) : R) - 1) * x ∈ I → x ∈ I)
    (ha : CoeffsIn I A) (hb : CoeffsIn I B)
    (hg : IsHorizontal (rescale q) (1 + B) (1 + A) G) :
    IsUnit G ↔ IsUnit (matrixConstantCoeff G) := by
  have he := coeffsIn_sub_map_C_matrixConstantCoeff_of_isHorizontal hq ha hb G hg
  have hu := he.isUnit_add_iff (G := (matrixConstantCoeff G).map C) hI
  rw [add_sub_cancel] at hu
  rw [hu]
  constructor
  · intro hc
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hc
    refine isUnit_iff_exists_inv.mpr ⟨matrixConstantCoeff y, ?_⟩
    rw [← matrixConstantCoeff_map_C_mul, hy, matrixConstantCoeff_one]
  · intro hu
    exact hu.map (C (Γ := ℤ)).mapMatrix

end TauCeti.LaurentSeries
