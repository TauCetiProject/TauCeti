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
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.Analysis.Complex.Sqrt.OfReal
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The norm diagonal in the Langlands group

A positive norm value acts via the determinant-one diagonal matrix `normDiagonal` with entries its
positive square root `normSqrt` and the reciprocal square root. Conjugation scales the upper matrix
unit, and the parameter of an upper transvection, by the norm value. For any continuous positive
norm on a group, its graph with this diagonal gives the norm-dependent embedding into the product
with the complex special linear group.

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

/-- The positive square root of a norm value, as a complex unit. -/
def normSqrt : Units.posSubgroup ℝ →ₜ* ℂˣ where
  toFun r := Complex.ofRealSqrtUnit (pos r)
  map_one' := by
    ext
    simp
  map_mul' r s := by
    ext
    simp [Real.sqrt_mul (pos r).le]
  continuous_toFun := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr
      (?_ : Continuous fun r : Units.posSubgroup ℝ ↦ (Complex.ofRealSqrtUnit (pos r) : ℂ))
    simp only [Complex.val_ofRealSqrtUnit]
    fun_prop

/-- The complex number underlying `normSqrt r` is the real square root of `r`. -/
@[simp]
theorem val_normSqrt (r : Units.posSubgroup ℝ) :
    (normSqrt r : ℂ) = (Real.sqrt (r.val : ℝ) : ℂ) :=
  Complex.val_ofRealSqrtUnit (pos r)

/-- The square of `normSqrt r` is `r`. -/
theorem normSqrt_mul_self (r : Units.posSubgroup ℝ) :
    (normSqrt r : ℂ) * normSqrt r = ((r.val : ℝ) : ℂ) :=
  Complex.ofRealSqrtUnit_mul_self (pos r)

/-- The determinant-one diagonal of the positive square root of a norm value. -/
def normDiagonal : Units.posSubgroup ℝ →ₜ* SL(2, ℂ) where
  toFun r := diag2nUnit zero_ne_one (normSqrt r)
  map_one' := by rw [map_one, diag2nUnit_one]
  map_mul' r s := by rw [map_mul, diag2nUnit_mul]
  continuous_toFun := (continuous_diag2nUnit zero_ne_one).comp (map_continuous normSqrt)

/-- The norm diagonal is the diagonal matrix of the unit `normSqrt r`. -/
theorem normDiagonal_apply (r : Units.posSubgroup ℝ) :
    normDiagonal r = diag2nUnit zero_ne_one (normSqrt r) :=
  (rfl)

/-- The matrix coordinates of the norm diagonal. -/
@[simp]
theorem normDiagonal_val (r : Units.posSubgroup ℝ) :
    (normDiagonal r).val =
      !![(Real.sqrt (r.val : ℝ) : ℂ), 0; 0, (Real.sqrt (r.val : ℝ) : ℂ)⁻¹] := by
  rw [normDiagonal_apply, ← Units.mk0_val (normSqrt r) (normSqrt r).ne_zero, diag2nUnit_mk0]
  simpa using diag2_coe' (normSqrt r).ne_zero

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
  rw [normDiagonal_apply, diag2nUnit_inv, ← normSqrt_mul_self]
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
