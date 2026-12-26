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
import TauCeti.Analysis.Complex.Sqrt.OfReal
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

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

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

/-- An element of the positive units is positive. -/
private theorem pos (r : Units.posSubgroup ℝ) : 0 < (r.val : ℝ) :=
  (Units.mem_posSubgroup _).mp r.property

/-- The determinant-one diagonal of the positive square root of a norm value. -/
def normDiagonal : Units.posSubgroup ℝ →ₜ* SL(2, ℂ) where
  toFun r := diag2nUnit zero_ne_one (Complex.ofRealSqrtUnit (pos r))
  map_one' := by
    have h : Complex.ofRealSqrtUnit (pos 1) = 1 := by
      apply Units.ext
      simp
    rw [h, diag2nUnit_one]
  map_mul' r s := by
    rw [← diag2nUnit_mul]
    congr 1
    apply Units.ext
    simp [Real.sqrt_mul (pos r).le]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h : Continuous (fun r : Units.posSubgroup ℝ ↦ (Complex.ofRealSqrtUnit (pos r) : ℂ)) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (Units.continuous_val.comp (continuous_subtypeVal :
            Continuous (Subtype.val : Units.posSubgroup ℝ → ℝˣ))))
    have hi : Continuous (fun r : Units.posSubgroup ℝ ↦ (Complex.ofRealSqrtUnit (pos r) : ℂ)⁻¹) :=
      h.inv₀ fun r ↦ (Complex.ofRealSqrtUnit (pos r)).ne_zero
    -- Unfold the induced topology’s projection and the proposed bundle’s underlying function.
    change Continuous fun r : Units.posSubgroup ℝ ↦
      (diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (Complex.ofRealSqrtUnit (pos r))).val
    simp only [diag2nUnit_coe, Units.val_inv_eq_inv_val]
    exact (continuous_pi fun i ↦ (h.if_const _ (hi.if_const _ continuous_const))).matrix_diagonal

private theorem normDiagonal_apply (r : Units.posSubgroup ℝ) :
    normDiagonal r = diag2nUnit zero_ne_one (Complex.ofRealSqrtUnit (pos r)) :=
  rfl

/-- The matrix coordinates of the norm diagonal. -/
@[simp]
theorem normDiagonal_val (r : Units.posSubgroup ℝ) :
    (normDiagonal r).val =
      !![(Real.sqrt (r.val : ℝ) : ℂ), 0; 0, (Real.sqrt (r.val : ℝ) : ℂ)⁻¹] := by
  rw [normDiagonal_apply, ← Units.mk0_val (Complex.ofRealSqrtUnit (pos r))
    (Complex.ofRealSqrtUnit (pos r)).ne_zero, diag2nUnit_mk0]
  simpa using diag2_coe' (Complex.ofRealSqrtUnit (pos r)).ne_zero

/-- The norm diagonal is injective on positive real units. -/
theorem normDiagonal_injective : Function.Injective normDiagonal := by
  intro r s hrs
  have h := congrArg (fun A : SL(2, ℂ) ↦ A.val 0 0) hrs
  simp only [normDiagonal_val, Matrix.of_apply, Matrix.cons_val_zero,
    Complex.ofReal_inj] at h
  exact Subtype.ext (Units.ext
    ((Real.sqrt_inj (pos r).le (pos s).le).mp h))

/-- The norm diagonal is the identity precisely at the positive unit one. -/
@[simp]
theorem normDiagonal_eq_one_iff (r : Units.posSubgroup ℝ) : normDiagonal r = 1 ↔ r = 1 :=
  map_eq_one_iff normDiagonal normDiagonal_injective

/-- The Weyl representative exchanges the two diagonal entries of the norm diagonal. -/
theorem modularGroup_S_conj_normDiagonal (r : Units.posSubgroup ℝ) :
    (ModularGroup.S : SL(2, ℂ)) * normDiagonal r * (ModularGroup.S : SL(2, ℂ))⁻¹ =
      (normDiagonal r)⁻¹ := by
  apply Matrix.SpecialLinearGroup.S_mul_mul_S_inv_of_isSymm
  rw [normDiagonal_apply, diag2nUnit_coe]
  exact isSymm_diagonal _

/-- Conjugation by the norm diagonal scales the upper matrix unit by the norm. -/
theorem normDiagonal_conj_upper (r : Units.posSubgroup ℝ) :
    (normDiagonal r).val * !![0, 1; 0, 0] * ((normDiagonal r)⁻¹).val =
      ((r.val : ℝ) : ℂ) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = single 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hE, normDiagonal_apply, diag2nUnit_inv, diag2nUnit_coe, diag2nUnit_coe,
    diagonal_mul_single_mul_diagonal, Matrix.smul_single]
  simp [Complex.mul_self_ofReal_sqrt (pos r).le]

/-- Conjugation by the norm diagonal scales the parameter of an upper transvection by the norm. -/
theorem normDiagonal_conj_transvection (r : Units.posSubgroup ℝ) (z : ℂ) :
    normDiagonal r * SpecialLinearGroup.transvection zero_ne_one z * (normDiagonal r)⁻¹ =
      SpecialLinearGroup.transvection zero_ne_one (((r.val : ℝ) : ℂ) * z) := by
  have hdiag : (normDiagonal r).val.IsDiag := by
    rw [normDiagonal_apply, diag2nUnit_coe]
    exact isDiag_diagonal _
  rw [mul_inv_eq_iff_eq_mul, diagonal_mul_transvection zero_ne_one hdiag]
  congr 2
  rw [normDiagonal_apply, diag2nUnit_inv, ← Complex.ofRealSqrtUnit_mul_self (pos r)]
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
