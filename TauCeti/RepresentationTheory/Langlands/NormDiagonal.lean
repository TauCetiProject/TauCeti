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
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# The norm diagonal in the Langlands group

A positive norm value acts via the determinant-one diagonal matrix with entries its positive
square root and the reciprocal square root. Conjugation scales the upper matrix unit, and the
parameter of an upper transvection, by the norm value. For any continuous positive norm on a
group, its graph with this diagonal gives the norm-dependent embedding into the product with the
complex special linear group.

## References

* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*,
  §5.1.
-/

public section

noncomputable section

namespace TauCeti.Langlands

open scoped MatrixGroups

open Matrix Matrix.SpecialLinearGroup

/-- The positive square-root unit, mapped into the complex numbers. -/
private def sqrtUnit (r : Units.posSubgroup ℝ) : ℂˣ :=
  Units.map Complex.ofRealHom.toMonoidHom
    (Real.sqrtUnit ((Units.mem_posSubgroup _).mp r.property))

/-- The determinant-one diagonal of the positive square root of a norm value. -/
def normDiagonal : Units.posSubgroup ℝ →ₜ* SL(2, ℂ) where
  toFun r := diag2nUnit zero_ne_one (sqrtUnit r)
  map_one' := by
    have h : sqrtUnit 1 = 1 := by
      apply Units.ext
      simp [sqrtUnit]
    rw [h, diag2nUnit_one]
  map_mul' r s := by
    rw [← diag2nUnit_mul]
    congr 1
    apply Units.ext
    simp [sqrtUnit, Real.sqrt_mul ((Units.mem_posSubgroup _).mp r.property).le]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h : Continuous (fun r : Units.posSubgroup ℝ ↦ (sqrtUnit r : ℂ)) := by
      simpa [sqrtUnit, Function.comp_def] using
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (Units.continuous_val.comp (continuous_subtypeVal :
            Continuous (Subtype.val : Units.posSubgroup ℝ → ℝˣ))))
    have hi : Continuous (fun r : Units.posSubgroup ℝ ↦ (sqrtUnit r : ℂ)⁻¹) :=
      h.inv₀ fun r ↦ (sqrtUnit r).ne_zero
    -- Unfold the induced topology’s projection and the proposed bundle’s underlying function.
    change Continuous fun r : Units.posSubgroup ℝ ↦
      (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (sqrtUnit r)).val
    simp only [diag2nUnit_coe, Units.val_inv_eq_inv_val]
    exact (continuous_pi fun i ↦ (h.if_const _ (hi.if_const _ continuous_const))).matrix_diagonal

/-- The matrix coordinates of the norm diagonal. -/
@[simp]
theorem normDiagonal_val (r : Units.posSubgroup ℝ) :
    (normDiagonal r).val =
      !![(Real.sqrt (r.val : ℝ) : ℂ), 0; 0, (Real.sqrt (r.val : ℝ) : ℂ)⁻¹] := by
  -- Unfold the bundled continuous homomorphism to use the matrix formula for `diag2nUnit`.
  change (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (sqrtUnit r)).val = _
  rw [← Units.mk0_val (sqrtUnit r) (sqrtUnit r).ne_zero, diag2nUnit_mk0]
  simpa [sqrtUnit] using diag2_coe' (sqrtUnit r).ne_zero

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
  have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = single 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hE]
  -- Unfold the diagonal homomorphism before applying the diagonal matrix-unit formula.
  change (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (sqrtUnit r)).val * single 0 1 1 *
    ((diag2nUnit zero_ne_one (sqrtUnit r))⁻¹).val = _
  rw [diag2nUnit_inv, diag2nUnit_coe, diag2nUnit_coe, diagonal_mul_single_mul_diagonal,
    Matrix.smul_single]
  simp [sqrtUnit, ← pow_two, ← Complex.ofReal_pow,
    Real.sq_sqrt ((Units.mem_posSubgroup _).mp r.property).le]

/-- Conjugation by the norm diagonal scales the parameter of an upper transvection by the norm. -/
theorem normDiagonal_conj_transvection (r : Units.posSubgroup ℝ) (z : ℂ) :
    normDiagonal r * SpecialLinearGroup.transvection zero_ne_one z * (normDiagonal r)⁻¹ =
      SpecialLinearGroup.transvection zero_ne_one (((r.val : ℝ) : ℂ) * z) := by
  apply Subtype.ext
  -- Unfold the diagonal homomorphism before applying the diagonal conjugation formula.
  change (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (sqrtUnit r)).val * Matrix.transvection 0 1 z *
    ((diag2nUnit zero_ne_one (sqrtUnit r))⁻¹).val = Matrix.transvection 0 1 _
  have hsq : (sqrtUnit r : ℂ) * sqrtUnit r = ((r.val : ℝ) : ℂ) := by
    simp [sqrtUnit, ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt ((Units.mem_posSubgroup _).mp r.property).le]
  rw [diag2nUnit_inv, diag2nUnit_coe, diag2nUnit_coe,
    diagonal_mul_transvection_mul_diagonal (fun i ↦ by fin_cases i <;> simp), ← hsq]
  congr 1
  simp [mul_right_comm]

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
theorem isEmbedding_normEmbedding (norm : W →ₜ* Units.posSubgroup ℝ) :
    Topology.IsEmbedding norm.normEmbedding := by
  rw [normEmbedding]
  exact isEmbedding_graph (normDiagonal.comp norm).continuous

end ContinuousMonoidHom
