/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.OnRange
public import TauCeti.Algebra.Lie.UnitaryForm
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The exponential of the unitary Lie algebra of a Hermitian form, and right derivatives

Let `J` be a complex matrix, the Gram matrix of a Hermitian form, and let `𝔲(J)` be its unitary
Lie algebra `TauCeti.unitaryLieAlgebraOf J`. This file builds the analytic foundation layer
for the holomorphic discrete series of the unitary group `U(J)`:

* `TauCeti.expU`: the matrix exponential of an element of `𝔲(J)`, as an element of the
  unitary group `Matrix.unitaryGroupOf J`.
* `TauCeti.smoothMatrixFunctions` and `TauCeti.smoothUnitaryFunctions`: the smooth
  `V`-valued functions on the matrix space, and their restrictions to `U(J)`.
* `TauCeti.rightDerivMatrix` and `TauCeti.rightDeriv`: for a Hermitian involution `J`, the
  action of `𝔤𝔩_n(ℂ)` on these function spaces by right derivatives along `𝔲(J)`, extended
  complex-linearly along the splitting `𝔤𝔩_n(ℂ) = 𝔲(J) ⊕ i • 𝔲(J)`
  (`TauCeti.eq_unitaryLiePart_add_I_smul`), as a Lie homomorphism
  `Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ _`. The action on `U(J)` descends from the action on
  matrices through `LieHom.onRange`.

## Provenance

Adapted from `New.expU` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`New.smoothMatrixFunctions`, `New.rightDerivMatrix`, `New.rightDeriv`
(`src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean`)
of `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
with two formulation changes. First, the group is `Matrix.unitaryGroupOf J` for a
general Gram matrix `J`, not the sign-matrix group `U (signMatrix ε)` of the source,
and the Hermitian-involution hypotheses on `J` are passed as hypotheses. Second, in
place of the source's bundled `GlModule` structure, the action is a bare Lie
homomorphism.
-/

public section

open Matrix
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-! ### The exponential map -/

/-- The exponential of an element of `𝔲(J)`, as an element of the unitary group
`U(J) = Matrix.unitaryGroupOf J`: the unit `TauCeti.expUnit X` of the matrix algebra. -/
noncomputable def expU (X : unitaryLieAlgebraOf J) : Matrix.unitaryGroupOf J :=
  ⟨expUnit (X : Matrix n n ℂ), by
    have h : SemiconjBy J (X : Matrix n n ℂ) (-(X : Matrix n n ℂ)ᴴ) := by
      -- `SemiconjBy` unfolds to this commutation relation.
      change J * (X : Matrix n n ℂ) = -(X : Matrix n n ℂ)ᴴ * J
      rw [neg_mul, conjTranspose_coe_unitaryLieAlgebraOf, neg_neg]
    have key := h.exp_neg_mul_mul_exp_eq_self
    rw [neg_neg] at key
    -- Restate `key` with the exponential of `Xᴴ`, so `Matrix.exp_conjTranspose` applies.
    have key2 : NormedSpace.exp ((X : Matrix n n ℂ)ᴴ) * J
        * NormedSpace.exp (X : Matrix n n ℂ) = J := key
    rw [Matrix.exp_conjTranspose] at key2
    rw [Matrix.mem_unitaryGroupOf_iff, expUnit_coe, star_eq_conjTranspose]
    exact key2⟩

/-- The matrix underlying `expU X` is the matrix exponential of `X`. -/
@[simp]
theorem coe_expU (X : unitaryLieAlgebraOf J) :
    (expU X).val.val = NormedSpace.exp (X : Matrix n n ℂ) :=
  expUnit_coe _

/-- The exponential of `0 ∈ 𝔲(J)` is the identity of `U(J)`. -/
@[simp]
theorem expU_zero : expU (0 : unitaryLieAlgebraOf J) = 1 := by
  ext
  simp

/-- The derivative of the curve `s ↦ g * expU (s • Y)` in `U(J)`: at time `t` it is the
value of the curve times `Y`. -/
theorem hasDerivAt_expU (Y : unitaryLieAlgebraOf J) (g : Matrix.unitaryGroupOf J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU (s • Y)).val.val)
      ((g * expU (t • Y)).val.val * (Y : Matrix n n ℂ)) t := by
  have key : HasDerivAt (fun s : ℝ ↦ g.val.val * NormedSpace.exp (s • (Y : Matrix n n ℂ)))
      (g.val.val * (NormedSpace.exp (t • (Y : Matrix n n ℂ)) * (Y : Matrix n n ℂ))) t :=
    (hasDerivAt_exp_smul_const (Y : Matrix n n ℂ) t).const_mul _
  refine (key.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
  simp [Matrix.mul_assoc]

/-! ### Smooth functions on matrices and their right derivatives -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The space of real-smooth functions from complex `n × n` matrices to `V`. -/
def smoothMatrixFunctions (n : Type*) [Fintype n] (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] : Submodule ℂ (Matrix n n ℂ → V) where
  carrier := {f : Matrix n n ℂ → V | ContDiff ℝ ∞ f}
  add_mem' hf hg := ContDiff.add (𝕜 := ℝ) (n := ∞) hf hg
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (0 : Matrix n n ℂ → V))
  smul_mem' c _ hf := ContDiff.const_smul (𝕜 := ℝ) (n := ∞) c hf

omit [DecidableEq n] in
/-- A function on matrices lies in `smoothMatrixFunctions n V` if and only if it is
smooth. -/
@[simp]
theorem smoothMatrixFunctions.mem_iff {f : Matrix n n ℂ → V} :
    f ∈ smoothMatrixFunctions n V ↔ ContDiff ℝ ∞ f :=
  Iff.rfl

omit [DecidableEq n] in
/-- A smooth function on matrices is differentiable. -/
theorem smoothMatrixFunctions.differentiable_coe (f : smoothMatrixFunctions n V) :
    Differentiable ℝ f.val :=
  ContDiff.differentiable (n := ∞) f.property (by simp)

omit [DecidableEq n] in
/-- A smooth function on matrices is smooth at every point. -/
theorem smoothMatrixFunctions.contDiffAt_coe (f : smoothMatrixFunctions n V)
    (x : Matrix n n ℂ) : ContDiffAt ℝ ∞ f.val x :=
  ContDiff.contDiffAt (𝕜 := ℝ) (n := ∞) (f := f.val) (x := x) f.property

/-- The derivative along the vector field `x ↦ x * Y` on matrices: it sends a smooth
function `f` to `x ↦ df_x (x * Y)`. -/
noncomputable def smoothMatrixFunctions.mulRightDeriv (Y : Matrix n n ℂ) :
    Module.End ℂ (smoothMatrixFunctions n V) where
  toFun f :=
    ⟨fun x ↦ fderiv ℝ f.val x ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Y x),
      (show ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f.val x
          ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Y x)) from
        (contDiff_infty_iff_fderiv.1 f.property).2.clm_apply
          ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Y).contDiff)⟩
  map_add' f g := by
    ext x
    -- The coercion of a sum of smooth functions is the pointwise sum.
    change (fderiv ℝ (f.val + g.val) x) (x * Y)
        = (fderiv ℝ f.val x) (x * Y) + (fderiv ℝ g.val x) (x * Y)
    exact DFunLike.congr_fun (fderiv_add (smoothMatrixFunctions.differentiable_coe f x)
      (smoothMatrixFunctions.differentiable_coe g x)) (x * Y)
  map_smul' c f := by
    ext x
    -- The coercion of a scalar multiple is the pointwise scalar multiple.
    change (fderiv ℝ (c • f.val) x) (x * Y) = c • (fderiv ℝ f.val x) (x * Y)
    exact DFunLike.congr_fun
      (fderiv_const_smul (smoothMatrixFunctions.differentiable_coe f x) c) (x * Y)

/-- The right derivative of a smooth function `f` along `Y`, evaluated at the matrix
`x`, is the derivative of `f` at `x` in the direction `x * Y`. -/
@[simp]
theorem smoothMatrixFunctions.mulRightDeriv_apply (Y : Matrix n n ℂ)
    (f : smoothMatrixFunctions n V) (x : Matrix n n ℂ) :
    (smoothMatrixFunctions.mulRightDeriv Y f).val x = fderiv ℝ f.val x (x * Y) :=
  congrArg (fderiv ℝ f.val x)
    ((ContinuousLinearMap.flip_apply _ _ _).trans (ContinuousLinearMap.mul_apply' _ _ _ _))

/-- The commutator of two right derivatives along matrix directions is the right
derivative along the commutator direction: at the level of values on a smooth function
`f`, `D_P (D_Q f) = D_Q (D_P f) + df (x * (P * Q - Q * P))`. -/
theorem smoothMatrixFunctions.mulRightDeriv_apply_commutator (P Q : Matrix n n ℂ)
    (f : smoothMatrixFunctions n V) (x : Matrix n n ℂ) :
    ((smoothMatrixFunctions.mulRightDeriv P)
        ((smoothMatrixFunctions.mulRightDeriv Q) f)).val x
      = ((smoothMatrixFunctions.mulRightDeriv Q)
          ((smoothMatrixFunctions.mulRightDeriv P) f)).val x
        + (fderiv ℝ f.val x) (x * (P * Q - Q * P)) := by
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  have hV : DifferentiableAt ℝ (fun y : Matrix n n ℂ ↦ y * P) x :=
    differentiableAt_id.mul_const P
  have hW : DifferentiableAt ℝ (fun y : Matrix n n ℂ ↦ y * Q) x :=
    differentiableAt_id.mul_const Q
  have key := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (n := ∞)
    (smoothMatrixFunctions.contDiffAt_coe f x) hmin hV hW
  -- The derivative of the linear map `y ↦ y * R` is itself.
  have hmul (R v : Matrix n n ℂ) : fderiv ℝ (fun y : Matrix n n ℂ ↦ y * R) x v = v * R := by
    have h : HasFDerivAt (fun y : Matrix n n ℂ ↦ y * R)
        ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip R) x :=
      ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip R).hasFDerivAt
    exact (DFunLike.congr_fun h.fderiv v).trans (by simp)
  have hD (R : Matrix n n ℂ) : (smoothMatrixFunctions.mulRightDeriv R f).val
      = fun y ↦ fderiv ℝ f.val y (y * R) :=
    funext (smoothMatrixFunctions.mulRightDeriv_apply R f)
  have e : fderiv ℝ f.val x (x * (P * Q - Q * P))
      = fderiv ℝ f.val x (VectorField.lieBracket ℝ (fun y ↦ y * P) (fun y ↦ y * Q) x) := by
    rw [VectorField.lieBracket_eq]
    beta_reduce
    congr 1
    -- Close by `refine` rather than `rw [hmul]`: the normed-space instances in
    -- `VectorField.lieBracket_eq` agree with those of `hmul` only up to unfolding.
    refine ((congrArg₂ (· - ·) (hmul Q (x * P)) (hmul P (x * Q))).trans ?_).symm
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [smoothMatrixFunctions.mulRightDeriv_apply, smoothMatrixFunctions.mulRightDeriv_apply, hD,
    hD, e]
  exact (eq_add_of_sub_eq key.symm).trans (add_comm _ _)

/-- Right derivatives on smooth functions of a matrix, as a bare Lie homomorphism. For
`X = Y₁ + i • Y₂` with `Y₁ = unitaryLiePart hJ hJJ X` and
`Y₂ = unitaryLiePart hJ hJJ (-i • X)` in the real Lie algebra `𝔲(J)`, `X` sends `f` to
`x ↦ df_x (x * Y₁) + i • df_x (x * Y₂)`. -/
noncomputable def rightDerivMatrix (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (smoothMatrixFunctions n V) where
  toFun X :=
    smoothMatrixFunctions.mulRightDeriv (V := V) (unitaryLiePart hJ hJJ X) +
      Complex.I • smoothMatrixFunctions.mulRightDeriv (V := V)
        (unitaryLiePart hJ hJJ (-Complex.I • X))
  map_add' X Y := by
    ext f x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
      Pi.add_apply, Pi.smul_apply, smoothMatrixFunctions.mulRightDeriv_apply, smul_add,
      coe_unitaryLiePart_add, Matrix.mul_add, map_add]
    abel
  map_smul' := fun ⟨a, b⟩ X ↦ by
    ext f x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
      Pi.add_apply, Pi.smul_apply, smoothMatrixFunctions.mulRightDeriv_apply, RingHom.id_apply]
    simp [Complex.mk_eq_add_mul_I, conjTranspose_smul, add_smul, smul_sub, mul_smul,
      Complex.I_smul_I_smul, mul_add, add_mul, mul_assoc]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, map_add,
      map_sub, map_neg, ContinuousLinearMap.map_smul, smul_comm Complex.I a,
      smul_comm Complex.I b, Complex.I_smul_I_smul, smul_neg,
      RCLike.real_smul_eq_coe_smul (K := ℂ) (E := V)]
    module
  map_lie' := by
    intro X Y
    conv_rhs => rw [Ring.lie_def]
    rw [coe_unitaryLiePart_lie, coe_unitaryLiePart_neg_I_smul_lie]
    ext f x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [smoothMatrixFunctions.mulRightDeriv_apply_commutator
        (unitaryLiePart hJ hJJ X : Matrix n n ℂ) (unitaryLiePart hJ hJJ Y : Matrix n n ℂ) f x,
      smoothMatrixFunctions.mulRightDeriv_apply_commutator
        (unitaryLiePart hJ hJJ X : Matrix n n ℂ)
        (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ) f x,
      smoothMatrixFunctions.mulRightDeriv_apply_commutator
        (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ)
        (unitaryLiePart hJ hJJ Y : Matrix n n ℂ) f x,
      smoothMatrixFunctions.mulRightDeriv_apply_commutator
        (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ)
        (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ) f x]
    simp only [smoothMatrixFunctions.mulRightDeriv_apply, Ring.lie_def, Matrix.mul_sub, map_sub,
      Matrix.mul_add, map_add, smul_add, smul_sub, Complex.I_smul_I_smul]
    module

/-- The right derivative on matrices of a smooth function `f` along `X = Y₁ + i • Y₂`,
with `Y₁ = unitaryLiePart hJ hJJ X` and `Y₂ = unitaryLiePart hJ hJJ (-i • X)`, is
`df_x (x * Y₁) + i • df_x (x * Y₂)` at `x`. -/
@[simp]
theorem rightDerivMatrix_apply_apply (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ)
    (f : smoothMatrixFunctions n V) (x : Matrix n n ℂ) :
    (rightDerivMatrix hJ hJJ X f).val x =
      fderiv ℝ f.val x (x * unitaryLiePart hJ hJJ X) +
        Complex.I • fderiv ℝ f.val x (x * unitaryLiePart hJ hJJ (-Complex.I • X)) := by
  simp [rightDerivMatrix]

/-- The restriction to the group `U(J)` of a smooth function on all matrices. -/
noncomputable def smoothMatrixFunctions.restrictUnitary :
    smoothMatrixFunctions n V →ₗ[ℂ] (Matrix.unitaryGroupOf J → V) :=
  LinearMap.funLeft ℂ V (fun g : Matrix.unitaryGroupOf J ↦ g.val.val) ∘ₗ
    (smoothMatrixFunctions n V).subtype

/-- The restriction of a smooth function `f` on matrices, evaluated at `g ∈ U(J)`, is the
value of `f` at the matrix `g`. -/
@[simp]
theorem smoothMatrixFunctions.restrictUnitary_apply (f : smoothMatrixFunctions n V)
    (g : Matrix.unitaryGroupOf J) :
    smoothMatrixFunctions.restrictUnitary f g = f.val g.val.val :=
  (rfl)

/-- Smooth functions on `U(J)`: the restrictions to the group of the smooth functions on
all matrices. -/
noncomputable abbrev smoothUnitaryFunctions (J : Matrix n n ℂ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] : Submodule ℂ (Matrix.unitaryGroupOf J → V) :=
  LinearMap.range (smoothMatrixFunctions.restrictUnitary (n := n) (V := V))

/-- If a smooth function on matrices vanishes on the group `U(J)`, then so does its right
derivative along every complex matrix `X`. -/
theorem smoothMatrixFunctions.restrictUnitary_rightDerivMatrix_eq_zero (hJ : Jᴴ = J)
    (hJJ : J * J = 1) (X : Matrix n n ℂ) (f : smoothMatrixFunctions n V)
    (hf : smoothMatrixFunctions.restrictUnitary (J := J) f = 0) :
    smoothMatrixFunctions.restrictUnitary (J := J) (rightDerivMatrix hJ hJJ X f) = 0 := by
  funext g
  have h_real (Y : unitaryLieAlgebraOf J) :
      fderiv ℝ f.val g.val.val (g.val.val * (Y : Matrix n n ℂ)) = 0 := by
    have h0 : (g * expU ((0 : ℝ) • Y)).val.val = g.val.val := by
      simp only [zero_smul, expU_zero, mul_one]
    have h_chain : HasDerivAt (fun t : ℝ ↦ f.val (g * expU (t • Y)).val.val)
        (fderiv ℝ f.val g.val.val (g.val.val * (Y : Matrix n n ℂ))) 0 := by
      have hcomp := (smoothMatrixFunctions.differentiable_coe f _).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_expU Y g 0)
      rwa [h0] at hcomp
    exact h_chain.unique ((hasDerivAt_const 0 (0 : V)).congr_of_eventuallyEq
      (.of_forall fun t ↦ (smoothMatrixFunctions.restrictUnitary_apply f _).symm.trans
        (congrFun hf (g * expU (t • Y)))))
  have h1 := h_real (unitaryLiePart hJ hJJ X)
  have h2 := h_real (unitaryLiePart hJ hJJ (-Complex.I • X))
  rw [smoothMatrixFunctions.restrictUnitary_apply, Pi.zero_apply, rightDerivMatrix_apply_apply,
    h1, h2, smul_zero, add_zero]

/-- The action of `𝔤𝔩_n(ℂ)` on smooth functions on `U(J)` by right derivatives, as a bare
Lie homomorphism: the action that `rightDerivMatrix hJ hJJ` induces on restrictions to the
group, well defined by
`smoothMatrixFunctions.restrictUnitary_rightDerivMatrix_eq_zero`. -/
noncomputable def rightDeriv (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (smoothUnitaryFunctions J V) :=
  (rightDerivMatrix hJ hJJ).onRange
    (smoothMatrixFunctions.restrictUnitary (n := n) (J := J) (V := V))
    (fun X ↦ smoothMatrixFunctions.restrictUnitary_rightDerivMatrix_eq_zero hJ hJJ X)

/-- The right derivative along `X` of the restriction to the group of a smooth function
`F` on matrices is the restriction of `rightDerivMatrix hJ hJJ X F`, its right derivative
on matrices. -/
@[simp]
theorem rightDeriv_restrictUnitary (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (X : Matrix n n ℂ) (F : smoothMatrixFunctions n V) :
    rightDeriv hJ hJJ X (smoothMatrixFunctions.restrictUnitary.rangeRestrict F) =
      smoothMatrixFunctions.restrictUnitary.rangeRestrict (rightDerivMatrix hJ hJJ X F) :=
  LieHom.onRange_apply _ _ _ X F

end TauCeti
