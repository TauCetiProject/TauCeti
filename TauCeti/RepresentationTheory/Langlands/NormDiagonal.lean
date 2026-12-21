/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# The norm diagonal in the Langlands group

A positive norm value acts via the determinant-one diagonal matrix with entries its positive
square root and the reciprocal square root. Conjugation scales the upper matrix unit by the
norm value. For any continuous positive norm on a group, its graph with this diagonal gives
the norm-dependent embedding into the product with the complex special linear group.

## References

* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*,
  §5.1.
-/

public section

noncomputable section

namespace TauCeti.Langlands

open scoped MatrixGroups

open Matrix Matrix.SpecialLinearGroup

/-- The determinant-one diagonal of the positive square root of a norm value. -/
def normDiagonal : Units.posSubgroup ℝ →ₜ* SL(2, ℂ) where
  toFun r := diag2nUnit zero_ne_one
    (Units.mk0 (Real.sqrt (r.val : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        ((Units.mem_posSubgroup _).mp r.property))))
  map_one' := by
    simp
  map_mul' r s := by
    rw [← diag2nUnit_mul]
    congr 1
    apply Units.ext
    simp [Real.sqrt_mul ((Units.mem_posSubgroup _).mp r.property).le]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h : Continuous (fun r : Units.posSubgroup ℝ ↦ (Real.sqrt (r.val : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (Units.continuous_val.comp continuous_subtypeVal))
    have hi : Continuous (fun r : Units.posSubgroup ℝ ↦ (Real.sqrt (r.val : ℝ) : ℂ)⁻¹) :=
      h.inv₀ fun r ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        ((Units.mem_posSubgroup _).mp r.property))
    -- Unfold the induced topology’s projection and the proposed bundle’s underlying function
    -- to apply the coordinate formula for `diag2nUnit`.
    change Continuous fun r : Units.posSubgroup ℝ ↦
      (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
        (Units.mk0 (Real.sqrt (r.val : ℝ) : ℂ)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
            ((Units.mem_posSubgroup _).mp r.property))))).val
    simp only [diag2nUnit_coe, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact (continuous_pi fun i ↦ (h.if_const _ (hi.if_const _ continuous_const))).matrix_diagonal

/-- The matrix coordinates of the norm diagonal. -/
@[simp]
theorem normDiagonal_val (r : Units.posSubgroup ℝ) :
    (normDiagonal r).val =
      !![(Real.sqrt (r.val : ℝ) : ℂ), 0; 0, (Real.sqrt (r.val : ℝ) : ℂ)⁻¹] := by
  -- Unfold the bundled continuous homomorphism to use the matrix formula for `diag2nUnit`.
  change (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
    (Units.mk0 (Real.sqrt (r.val : ℝ) : ℂ) _)).val = _
  rw [diag2nUnit_mk0, diag2_coe']

/-- The norm diagonal is injective on positive real units. -/
theorem normDiagonal_injective : Function.Injective normDiagonal := by
  intro r s hrs
  have h := congrArg (fun A : SL(2, ℂ) ↦ A.val 0 0) hrs
  simp only [normDiagonal_val, Matrix.of_apply, Matrix.cons_val_zero,
    Complex.ofReal_inj] at h
  exact Subtype.ext (Units.ext
    ((Real.sqrt_inj ((Units.mem_posSubgroup _).mp r.property).le
      ((Units.mem_posSubgroup _).mp s.property).le).mp h))

/-- The norm diagonal is the identity precisely at the positive unit one. -/
@[simp]
theorem normDiagonal_eq_one_iff (r : Units.posSubgroup ℝ) : normDiagonal r = 1 ↔ r = 1 :=
  map_eq_one_iff normDiagonal normDiagonal_injective

/-- Conjugation by the norm diagonal scales the upper matrix unit by the norm. -/
theorem normDiagonal_conj_upper (r : Units.posSubgroup ℝ) :
    (normDiagonal r).val * !![0, 1; 0, 0] * ((normDiagonal r)⁻¹).val =
      ((r.val : ℝ) : ℂ) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← map_inv, normDiagonal_val, normDiagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Real.sqrt_inv, Complex.ofReal_inv, ← pow_two,
      Real.sq_sqrt ((Units.mem_posSubgroup _).mp r.property).le, ← Complex.ofReal_pow]

end TauCeti.Langlands

namespace ContinuousMonoidHom

open scoped MatrixGroups

open TauCeti.Langlands

variable {W : Type*} [Monoid W] [TopologicalSpace W]

/-- The graph of the norm diagonal, giving the embedding used for the nonarchimedean
Langlands group when the supplied norm is the positive Weil norm. -/
def normEmbedding (norm : W →ₜ* Units.posSubgroup ℝ) : W →ₜ* (W × SL(2, ℂ)) :=
  (ContinuousMonoidHom.id W).prod (normDiagonal.comp norm)

/-- The first coordinate of the embedding recovers the original element. -/
@[simp]
theorem normEmbedding_fst (norm : W →ₜ* Units.posSubgroup ℝ) (w : W) :
    (norm.normEmbedding w).1 = w := by
  rfl

/-- The second coordinate of the embedding is the diagonal of the norm. -/
@[simp]
theorem normEmbedding_snd (norm : W →ₜ* Units.posSubgroup ℝ) (w : W) :
    (norm.normEmbedding w).2 = normDiagonal (norm w) := by
  rfl

/-- The graph of the norm diagonal is a topological embedding. -/
theorem normEmbedding_isEmbedding (norm : W →ₜ* Units.posSubgroup ℝ) :
    Topology.IsEmbedding norm.normEmbedding := by
  rw [normEmbedding]
  exact isEmbedding_graph (normDiagonal.comp norm).continuous

end ContinuousMonoidHom
