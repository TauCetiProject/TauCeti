/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.Algebra.Lie.Unitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination

/-!
# The unitary Lie algebra of a Hermitian form, its exponential, and right derivatives

Let `J` be a complex matrix, the Gram matrix of a Hermitian form. This file builds the
foundation layer for the holomorphic discrete series of the unitary group `U(J)`:

* `TauCeti.unitaryLie J`: the real Lie algebra `𝔲(J)` of the complex matrices `X` with
  `Xᴴ * J + J * X = 0`, as a real Lie subalgebra of `𝔤𝔩_n(ℂ)`. For `J = 1` it is the compact
  unitary Lie algebra `TauCeti.unitaryLieAlgebra n`, and for
  `J = LieAlgebra.Orthogonal.indefiniteDiagonal p q ℂ` it is
  `TauCeti.indefiniteUnitaryLieAlgebra p q`; both specialisations are recorded below.
* `TauCeti.expU`: the matrix exponential of an element of `𝔲(J)`, as an element of the
  unitary group `Matrix.unitaryGroupOf J`.
* `TauCeti.unitaryLiePart` and `TauCeti.eq_unitaryLiePart_add_I_smul`: for a Hermitian
  involution `J` (that is, `Jᴴ = J` and `J * J = 1`), the projection
  `X ↦ (X - J * Xᴴ * J) / 2` of a complex matrix onto `𝔲(J)`, and the complexification
  splitting `X = Y₁ + i • Y₂` of `𝔤𝔩_n(ℂ) = 𝔲(J) ⊕ i • 𝔲(J)` along it.
* `TauCeti.smoothMatrixFunctions` and `TauCeti.smoothUnitaryFunctions`: the smooth
  `V`-valued functions on the matrix space, and their restrictions to `U(J)`.
* `TauCeti.rightDerivMatrix` and `TauCeti.rightDeriv`: the action of `𝔤𝔩_n(ℂ)` on these
  function spaces by right derivatives, as a Lie homomorphism
  `Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ _`.
* `LieHom.onRange`: the Lie homomorphism induced on the range of a linear map whose
  kernel is stable under the action, used to descend `rightDerivMatrix` to `rightDeriv`.

## Provenance

Adapted from `New.unitaryLie`, `New.expU` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`)
and `New.unitaryLiePart`, `New.eq_unitaryLiePart_add_I_smul`,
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

/-! ### The Lie homomorphism induced on the range of a linear map -/

/-- The Lie homomorphism induced on the range of a linear map `ι` whose kernel is stable
under the action: `X` sends `ι x` to `ι (ρ X x)`. -/
@[irreducible]
noncomputable def LieHom.onRange {𝕜 : Type*} [CommRing 𝕜] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]
    {M : Type*} [AddCommGroup M] [Module 𝕜 M] {N : Type*} [AddCommGroup N] [Module 𝕜 N]
    (ρ : L →ₗ⁅𝕜⁆ Module.End 𝕜 M) (ι : M →ₗ[𝕜] N)
    (h_ker : ∀ X : L, ι.ker ≤ ι.ker.comap (ρ X)) :
    L →ₗ⁅𝕜⁆ Module.End 𝕜 ι.range where
  toFun X := ι.quotKerEquivRange.conj (ι.ker.mapQ ι.ker (ρ X) (h_ker X))
  map_add' X Y := by
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image]
  map_smul' c X := by
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image]
  map_lie' := by
    intro X Y
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp [LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image, Ring.lie_def,
      mul_apply_eq_comp, map_lie, LinearMap.sub_apply,
      LinearMap.quotKerEquivRange_apply_mk]

/-- The homomorphism induced on the range, applied to an element in the range: it is the
restriction of the original action. -/
theorem LieHom.onRange_apply {𝕜 : Type*} [CommRing 𝕜] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]
    {M : Type*} [AddCommGroup M] [Module 𝕜 M] {N : Type*} [AddCommGroup N] [Module 𝕜 N]
    (ρ : L →ₗ⁅𝕜⁆ Module.End 𝕜 M) (ι : M →ₗ[𝕜] N)
    (h_ker : ∀ X : L, ι.ker ≤ ι.ker.comap (ρ X)) (X : L) (x : M) :
    ρ.onRange ι h_ker X (ι.rangeRestrict x) = ι.rangeRestrict (ρ X x) := by
  simp [LieHom.onRange, LinearMap.codRestrict, ι.quotKerEquivRange_symm_apply_image,
    Subtype.ext_iff, LinearMap.quotKerEquivRange_apply_mk]

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-! ### The unitary Lie algebra of a Hermitian form -/

/-- The **unitary Lie algebra** `𝔲(J)` of a Hermitian form with Gram matrix `J`: the real
Lie subalgebra of `𝔤𝔩_n(ℂ)` consisting of the matrices `X` with `Xᴴ * J + J * X = 0`. It is
the Lie algebra of the unitary group `Matrix.unitaryGroupOf J`. -/
def unitaryLie (J : Matrix n n ℂ) : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {X | Xᴴ * J + J * X = 0}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    simp only [add_add_add_comm, hX, hY, add_zero]
  zero_mem' := by simp
  smul_mem' r X hX := by
    simp only [Set.mem_ofPred_eq, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul] at hX ⊢
    rw [← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    have hX0 : Xᴴ * J = -(J * X) := eq_neg_of_add_eq_zero_left hX
    have hY0 : Yᴴ * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
    have hX' (A : Matrix n n ℂ) : Xᴴ * (J * A) = -(J * (X * A)) := by
      rw [← Matrix.mul_assoc, hX0, Matrix.neg_mul, Matrix.mul_assoc]
    have hY' (A : Matrix n n ℂ) : Yᴴ * (J * A) = -(J * (Y * A)) := by
      rw [← Matrix.mul_assoc, hY0, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hX0, hY0, hX', hY', Matrix.mul_neg, neg_neg]
    abel

/-- Membership in `𝔲(J)` as the equation `Xᴴ * J + J * X = 0`. -/
@[simp]
theorem mem_unitaryLie_iff {X : Matrix n n ℂ} :
    X ∈ unitaryLie J ↔ Xᴴ * J + J * X = 0 :=
  Iff.rfl

/-- An element `X` of `𝔲(J)` satisfies `Xᴴ * J = -(J * X)`. -/
theorem conjTranspose_coe_unitaryLie (X : unitaryLie J) :
    (X : Matrix n n ℂ)ᴴ * J = -(J * (X : Matrix n n ℂ)) :=
  eq_neg_of_add_eq_zero_left (mem_unitaryLie_iff.1 X.property)

/-- For `J = 1`, the unitary Lie algebra `𝔲(1)` is the compact unitary Lie algebra. -/
theorem unitaryLie_one : unitaryLie (1 : Matrix n n ℂ) = unitaryLieAlgebra n := by
  ext X
  simp [mem_unitaryLie_iff, eq_neg_iff_add_eq_zero]

/-- For `J` the indefinite diagonal matrix, `𝔲(J)` is the indefinite unitary Lie
algebra `𝔲(p, q)`. -/
theorem unitaryLie_indefiniteDiagonal (p q : Type*) [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] :
    unitaryLie (LieAlgebra.Orthogonal.indefiniteDiagonal p q ℂ)
      = indefiniteUnitaryLieAlgebra p q := by
  ext X
  rw [mem_unitaryLie_iff, mem_indefiniteUnitaryLieAlgebra_iff]
  exact eq_neg_iff_add_eq_zero.symm

/-! ### The unitary part of a matrix and the exponential map -/

/-- The **unitary part** of a complex matrix `X`: its projection
`(X - J * Xᴴ * J) / 2` onto `𝔲(J)` along `i • 𝔲(J)`, for a Hermitian involution `J`. -/
@[expose]
noncomputable def unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    unitaryLie J :=
  ⟨(2⁻¹ : ℝ) • (X - J * Xᴴ * J), by
    have hv : ((2⁻¹ : ℝ) • (X - J * Xᴴ * J))ᴴ = (2⁻¹ : ℝ) • (Xᴴ - J * X * J) := by
      simp [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hJ,
        Matrix.mul_assoc]
    rw [mem_unitaryLie_iff, hv]
    have e2 : (Xᴴ - J * X * J) * J = Xᴴ * J - J * X := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (J * X) J J, hJJ, Matrix.mul_one]
    have e3 : J * (X - J * Xᴴ * J) = J * X - Xᴴ * J := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc J (J * Xᴴ) J, ← Matrix.mul_assoc J J Xᴴ, hJJ,
        Matrix.one_mul]
    rw [Matrix.smul_mul, Matrix.mul_smul, e2, e3]
    module⟩

/-- The matrix underlying the unitary part of `X` is `(X - J * Xᴴ * J) / 2`. -/
theorem coe_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ X : Matrix n n ℂ) = (2⁻¹ : ℝ) • (X - J * Xᴴ * J) :=
  rfl

/-- The complexification splitting: every complex matrix is the sum of its unitary part
and `i` times the unitary part of `-i • X`. -/
theorem eq_unitaryLiePart_add_I_smul (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    X = unitaryLiePart hJ hJJ X +
      Complex.I • (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ) := by
  suffices h : ∀ a b : ℂ, a = (2⁻¹ : ℝ) • (a - b)
      + Complex.I * ((2⁻¹ : ℝ) • (-(Complex.I * a) - Complex.I * b)) by
    have hJX : J * (-Complex.I • X)ᴴ * J = Complex.I • (J * Xᴴ * J) := by
      rw [conjTranspose_smul]
      simp
    ext i j
    have e1 : ((unitaryLiePart hJ hJJ X : unitaryLie J) : Matrix n n ℂ) i j
        = (2⁻¹ : ℝ) • (X i j - (J * Xᴴ * J) i j) := by
      change ((2⁻¹ : ℝ) • (X - J * Xᴴ * J)) i j = _
      rw [Matrix.smul_apply, Matrix.sub_apply]
    have e2 : ((unitaryLiePart hJ hJJ (-Complex.I • X) : unitaryLie J) : Matrix n n ℂ) i j
        = (2⁻¹ : ℝ) • (-(Complex.I * X i j) - Complex.I * (J * Xᴴ * J) i j) := by
      change ((2⁻¹ : ℝ) • ((-Complex.I • X) - J * (-Complex.I • X)ᴴ * J)) i j = _
      rw [hJX, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
      simp
    rw [Matrix.add_apply, Matrix.smul_apply, e1, e2]
    exact h _ _
  intro a b
  have hr : ∀ z : ℂ, (2⁻¹ : ℝ) • z = 2⁻¹ * z := fun z ↦ by simp [Algebra.smul_def]
  rw [hr, hr]
  linear_combination ((a + b) / 2) * Complex.I_mul_I

/-- The unitary part of an element of `𝔲(J)` is the element itself. -/
theorem unitaryLiePart_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1) {X : Matrix n n ℂ}
    (hX : X ∈ unitaryLie J) :
    ((unitaryLiePart hJ hJJ X : unitaryLie J) : Matrix n n ℂ) = X := by
  have hX' : Xᴴ * J = -(J * X) := eq_neg_of_add_eq_zero_left (mem_unitaryLie_iff.1 hX)
  have hJX : J * Xᴴ * J = -X := by
    rw [Matrix.mul_assoc, hX', Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  -- Unfold the coercion: the underlying matrix is the defining formula.
  change (2⁻¹ : ℝ) • (X - J * Xᴴ * J) = X
  rw [hJX]
  module

/-- The exponential of an element of `𝔲(J)`, as an element of the unitary group
`U(J) = Matrix.unitaryGroupOf J`. -/
noncomputable def expU (hJu : IsUnit J) (X : unitaryLie J) : Matrix.unitaryGroupOf J :=
  Matrix.unitaryGroupOf.ofMatrix hJu (NormedSpace.exp (X : Matrix n n ℂ)) (by
    have hX : (X : Matrix n n ℂ)ᴴ * J + J * (X : Matrix n n ℂ) = 0 :=
      mem_unitaryLie_iff.1 X.property
    have h : SemiconjBy J (X : Matrix n n ℂ) (-(X : Matrix n n ℂ)ᴴ) := by
      -- `SemiconjBy` unfolds to this commutation relation.
      change J * (X : Matrix n n ℂ) = -(X : Matrix n n ℂ)ᴴ * J
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_right hX
    have key := h.exp_neg_mul_mul_exp_eq_self
    rw [neg_neg] at key
    -- Restate `key` with the exponential of `Xᴴ`, so `Matrix.exp_conjTranspose` applies.
    have key2 : NormedSpace.exp ((X : Matrix n n ℂ)ᴴ) * J
        * NormedSpace.exp (X : Matrix n n ℂ) = J := key
    rw [Matrix.exp_conjTranspose] at key2
    rw [star_eq_conjTranspose]
    exact key2)

/-- The matrix underlying `expU hJu X` is the matrix exponential of `X`. -/
@[simp]
theorem coe_expU (hJu : IsUnit J) (X : unitaryLie J) :
    (expU hJu X).val.val = NormedSpace.exp (X : Matrix n n ℂ) :=
  Matrix.unitaryGroupOf.val_ofMatrix _ _ _

/-- The exponential of `0 ∈ 𝔲(J)` is the identity of `U(J)`. -/
@[simp]
theorem expU_zero (hJu : IsUnit J) : expU hJu 0 = 1 := by
  ext
  simp [coe_expU]

/-- The derivative of the curve `s ↦ g * expU (s • Y)` in `U(J)`: at time `t` it is the
value of the curve times `Y`. -/
theorem hasDerivAt_expU (hJu : IsUnit J) (Y : unitaryLie J) (g : Matrix.unitaryGroupOf J)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g * expU hJu (s • Y)).val.val)
      ((g * expU hJu (t • Y)).val.val * (Y : Matrix n n ℂ)) t := by
  have hfun : ∀ s : ℝ, (g * expU hJu (s • Y)).val.val
      = (g : Matrix.unitaryGroupOf J).val.val
        * NormedSpace.exp (s • (Y : Matrix n n ℂ)) := by
    intro s
    simp [coe_expU]
  have key : HasDerivAt (fun s : ℝ ↦ (g : Matrix.unitaryGroupOf J).val.val
        * NormedSpace.exp (s • (Y : Matrix n n ℂ)))
      ((g : Matrix.unitaryGroupOf J).val.val
        * (NormedSpace.exp (t • (Y : Matrix n n ℂ)) * (Y : Matrix n n ℂ))) t :=
    HasDerivAt.const_mul _ (hasDerivAt_exp_smul_const (Y : Matrix n n ℂ) t)
  -- Rewrite the curve using `coe_expU`; its derivative is `key`.
  rw [show (fun s : ℝ ↦ (g * expU hJu (s • Y)).val.val)
      = (fun s : ℝ ↦ (g : Matrix.unitaryGroupOf J).val.val
        * NormedSpace.exp (s • (Y : Matrix n n ℂ))) from funext hfun, hfun t,
    Matrix.mul_assoc]
  exact key

/-! ### Smooth functions on matrices and their right derivatives -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The space of real-smooth functions from complex `n × n` matrices to `V`. -/
@[expose]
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
@[expose]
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
theorem smoothMatrixFunctions.mulRightDeriv_apply (Y : Matrix n n ℂ)
    (f : smoothMatrixFunctions n V) (x : Matrix n n ℂ) :
    (smoothMatrixFunctions.mulRightDeriv Y f).val x = fderiv ℝ f.val x (x * Y) :=
  congrArg (fderiv ℝ f.val x)
    ((ContinuousLinearMap.flip_apply _ _ _).trans (ContinuousLinearMap.mul_apply' _ _ _ _))

/-- The unitary part of a sum of matrices is the sum of the unitary parts. -/
theorem unitaryLiePart_add (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    ((unitaryLiePart hJ hJJ (X + Y) : unitaryLie J) : Matrix n n ℂ)
      = (unitaryLiePart hJ hJJ X : Matrix n n ℂ) + (unitaryLiePart hJ hJJ Y : Matrix n n ℂ) := by
  -- Unfold the coercion: the underlying matrix is the defining formula.
  change (2⁻¹ : ℝ) • ((X + Y) - J * (X + Y)ᴴ * J)
      = (2⁻¹ : ℝ) • (X - J * Xᴴ * J) + (2⁻¹ : ℝ) • (Y - J * Yᴴ * J)
  simp only [conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  module

/-- Twice applying the scalar action of `i` is negation, in any complex module. -/
theorem smul_I_smul_I {M : Type*} [AddCommGroup M] [Module ℂ M] (w : M) :
    Complex.I • (Complex.I • w) = -w := by
  rw [smul_smul, Complex.I_mul_I]
  simp

/-- The unitary part of `A + i • B` with `A, B ∈ 𝔲(J)` is `A`. -/
theorem unitaryLiePart_add_I_smul_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {A B : Matrix n n ℂ} (hA : A ∈ unitaryLie J) (hB : B ∈ unitaryLie J) :
    ((unitaryLiePart hJ hJJ (A + Complex.I • B) : unitaryLie J) : Matrix n n ℂ) = A := by
  have hA' : Aᴴ * J = -(J * A) := eq_neg_of_add_eq_zero_left (mem_unitaryLie_iff.1 hA)
  have hB' : Bᴴ * J = -(J * B) := eq_neg_of_add_eq_zero_left (mem_unitaryLie_iff.1 hB)
  have hJA : J * Aᴴ * J = -A := by
    rw [Matrix.mul_assoc, hA', Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hJB : J * Bᴴ * J = -B := by
    rw [Matrix.mul_assoc, hB', Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hIB : (Complex.I • B)ᴴ = -Complex.I • Bᴴ := by
    rw [conjTranspose_smul]
    simp
  have hJB' : J * (-Complex.I • Bᴴ) * J = Complex.I • B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hJB, neg_smul, smul_neg, neg_neg]
  -- Unfold the coercion: the underlying matrix is the defining formula.
  change (2⁻¹ : ℝ) • ((A + Complex.I • B) - J * (A + Complex.I • B)ᴴ * J) = A
  rw [conjTranspose_add, hIB, Matrix.mul_add, Matrix.add_mul, hJA, hJB']
  module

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
  have e3 : VectorField.lieBracket ℝ (fun y : Matrix n n ℂ ↦ y * P) (fun y ↦ y * Q) x
      = x * (P * Q - Q * P) := by
    have h1 : fderiv ℝ (fun y : Matrix n n ℂ ↦ y * Q) x (x * P) = (x * P) * Q := by
      have hf : fderiv ℝ (fun y : Matrix n n ℂ ↦ y * Q) x
          = ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Q) := by
        rw [show (fun y : Matrix n n ℂ ↦ y * Q)
            = ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Q) from rfl]
        exact ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Q).hasFDerivAt.fderiv
      rw [hf]
      exact (ContinuousLinearMap.flip_apply _ _ _).trans (ContinuousLinearMap.mul_apply' _ _ _ _)
    have h2 : fderiv ℝ (fun y : Matrix n n ℂ ↦ y * P) x (x * Q) = (x * Q) * P := by
      have hf : fderiv ℝ (fun y : Matrix n n ℂ ↦ y * P) x
          = ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip P) := by
        rw [show (fun y : Matrix n n ℂ ↦ y * P)
            = ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip P) from rfl]
        exact ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip P).hasFDerivAt.fderiv
      rw [hf]
      exact (ContinuousLinearMap.flip_apply _ _ _).trans (ContinuousLinearMap.mul_apply' _ _ _ _)
    -- The map `y ↦ y * Q` is the continuous linear map `flip Q`, by definition.
    change fderiv ℝ (fun y : Matrix n n ℂ ↦ y * Q) x (x * P)
        - fderiv ℝ (fun y : Matrix n n ℂ ↦ y * P) x (x * Q) = x * (P * Q - Q * P)
    rw [h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e3] at key
  -- Unfold the `mulRightDeriv` applications via their defining formula.
  change fderiv ℝ (fun y ↦ fderiv ℝ f.val y (y * Q)) x (x * P)
      = fderiv ℝ (fun y ↦ fderiv ℝ f.val y (y * P)) x (x * Q)
        + (fderiv ℝ f.val x) (x * (P * Q - Q * P))
  exact (eq_add_of_sub_eq key.symm).trans (add_comm _ _)

/-- The Lie bracket of two matrices, decomposed along the unitary-part splitting
`X = Y₁ + i • Y₂`: the bracket is `⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆` plus `i` times
`⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆`. -/
theorem lie_eq_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    ⁅X, Y⁆
      = (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
          - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆)
        + Complex.I • (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
            + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
                (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆) := by
  conv_lhs => rw [eq_unitaryLiePart_add_I_smul hJ hJJ X,
    eq_unitaryLiePart_add_I_smul hJ hJJ Y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul]
  abel

/-- The unitary part of the Lie bracket of two matrices is the difference of the
brackets of their unitary parts. -/
theorem unitaryLiePart_lie (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    ((unitaryLiePart hJ hJJ ⁅X, Y⁆ : unitaryLie J) : Matrix n n ℂ)
      = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
        - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆ := by
  have hA : (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
        (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
      - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆) ∈ unitaryLie J :=
    sub_mem ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ X).property
        (unitaryLiePart hJ hJJ Y).property)
      ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ (-Complex.I • X)).property
        (unitaryLiePart hJ hJJ (-Complex.I • Y)).property)
  have hB : (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
        (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
      + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆) ∈ unitaryLie J :=
    add_mem ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ X).property
        (unitaryLiePart hJ hJJ (-Complex.I • Y)).property)
      ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ (-Complex.I • X)).property
        (unitaryLiePart hJ hJJ Y).property)
  rw [lie_eq_unitaryLiePart hJ hJJ X Y]
  exact unitaryLiePart_add_I_smul_of_mem hJ hJJ hA hB

/-- The unitary part of `-i` times the Lie bracket of two matrices is the sum of the
mixed brackets of their unitary parts. -/
theorem unitaryLiePart_smul_I_lie (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    ((unitaryLiePart hJ hJJ (-Complex.I • ⁅X, Y⁆) : unitaryLie J) : Matrix n n ℂ)
      = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
        + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆ := by
  have hA : (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
        (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
      - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆) ∈ unitaryLie J :=
    sub_mem ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ X).property
        (unitaryLiePart hJ hJJ Y).property)
      ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ (-Complex.I • X)).property
        (unitaryLiePart hJ hJJ (-Complex.I • Y)).property)
  have hB : (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
        (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
      + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆) ∈ unitaryLie J :=
    add_mem ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ X).property
        (unitaryLiePart hJ hJJ (-Complex.I • Y)).property)
      ((unitaryLie J).lie_mem (unitaryLiePart hJ hJJ (-Complex.I • X)).property
        (unitaryLiePart hJ hJJ Y).property)
  have hXY2 : -Complex.I • ⁅X, Y⁆
      = (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
          + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆)
        + Complex.I • (-(⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
          - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆)) := by
    rw [lie_eq_unitaryLiePart hJ hJJ X Y]
    simp only [smul_add, smul_I_smul_I, smul_neg, neg_smul, neg_neg]
    abel
  rw [hXY2]
  exact unitaryLiePart_add_I_smul_of_mem hJ hJJ hB (neg_mem hA)

/-- Right derivatives on smooth functions of a matrix, as a bare Lie homomorphism. For
`X = Y₁ + i • Y₂` with `Y₁ = unitaryLiePart hJ hJJ X` and
`Y₂ = unitaryLiePart hJ hJJ (-i • X)` in the real Lie algebra `𝔲(J)`, `X` sends `f` to
`x ↦ df_x (x * Y₁) + i • df_x (x * Y₂)`. -/
@[expose]
noncomputable def rightDerivMatrix (hJ : Jᴴ = J) (hJJ : J * J = 1) :
    Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (smoothMatrixFunctions n V) where
  toFun X :=
    smoothMatrixFunctions.mulRightDeriv (V := V) (unitaryLiePart hJ hJJ X) +
      Complex.I • smoothMatrixFunctions.mulRightDeriv (V := V)
        (unitaryLiePart hJ hJJ (-Complex.I • X))
  map_add' X Y := by
    ext f x
    -- Unfold `rightDerivMatrix` and the unitary-part coercion in the direction.
    change (fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ (X + Y) : Matrix n n ℂ))
        + Complex.I • fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ (-Complex.I • (X + Y)) :
            Matrix n n ℂ)))
      = (fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ X : Matrix n n ℂ))
          + Complex.I • fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ (-Complex.I • X) :
              Matrix n n ℂ)))
        + (fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ Y : Matrix n n ℂ))
          + Complex.I • fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ (-Complex.I • Y) :
              Matrix n n ℂ)))
    rw [smul_add, unitaryLiePart_add, unitaryLiePart_add, Matrix.mul_add, Matrix.mul_add,
      map_add, map_add, smul_add]
    abel
  map_smul' := fun ⟨a, b⟩ X ↦ by
    ext f x
    -- Unfold `rightDerivMatrix` and the unitary-part coercion in the direction.
    change (fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ ((⟨a, b⟩ : ℂ) • X) : Matrix n n ℂ))
        + Complex.I • fderiv ℝ f.val x
            (x * (unitaryLiePart hJ hJJ (-Complex.I • ((⟨a, b⟩ : ℂ) • X)) : Matrix n n ℂ)))
      = (⟨a, b⟩ : ℂ) • (fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ X : Matrix n n ℂ))
          + Complex.I • fderiv ℝ f.val x
              (x * (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ)))
    simp [unitaryLiePart, Complex.mk_eq_add_mul_I, conjTranspose_smul, add_smul, smul_sub,
      mul_smul, smul_I_smul_I, mul_add, add_mul, mul_assoc]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, map_add,
      map_sub, map_neg, ContinuousLinearMap.map_smul, smul_comm Complex.I a,
      smul_comm Complex.I b, smul_I_smul_I, smul_neg,
      show ∀ (r : ℝ) (w : V), r • w = (r : ℂ) • w from fun _ _ ↦ rfl]
    module

  map_lie' := by
    intro X Y
    refine .trans ?_ (Ring.lie_def ..)
    have hpart1 : ((unitaryLiePart hJ hJJ ⁅X, Y⁆ : unitaryLie J) : Matrix n n ℂ)
        = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
          - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆ :=
      unitaryLiePart_lie hJ hJJ X Y
    have hpart2 : ((unitaryLiePart hJ hJJ (-Complex.I • ⁅X, Y⁆) : unitaryLie J) : Matrix n n ℂ)
        = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
          + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆ :=
      unitaryLiePart_smul_I_lie hJ hJJ X Y
    ext f x
    -- Unfold `rightDerivMatrix` and the unitary-part coercion in the direction.
    change (fderiv ℝ f.val x (x * (unitaryLiePart hJ hJJ ⁅X, Y⁆ : Matrix n n ℂ))
        + Complex.I • fderiv ℝ f.val x
            (x * (unitaryLiePart hJ hJJ (-Complex.I • ⁅X, Y⁆) : Matrix n n ℂ)))
      = ((smoothMatrixFunctions.mulRightDeriv (V := V) (unitaryLiePart hJ hJJ X : Matrix n n ℂ)
            + Complex.I • smoothMatrixFunctions.mulRightDeriv (V := V)
                (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ))
          ((smoothMatrixFunctions.mulRightDeriv (V := V) (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)
            + Complex.I • smoothMatrixFunctions.mulRightDeriv (V := V)
                (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)) f)).val x
        - ((smoothMatrixFunctions.mulRightDeriv (V := V) (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)
            + Complex.I • smoothMatrixFunctions.mulRightDeriv (V := V)
                (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ))
          ((smoothMatrixFunctions.mulRightDeriv (V := V) (unitaryLiePart hJ hJJ X : Matrix n n ℂ)
            + Complex.I • smoothMatrixFunctions.mulRightDeriv (V := V)
                (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ)) f)).val x
    rw [hpart1, hpart2]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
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
    simp only [Ring.lie_def, Matrix.mul_sub, map_sub, Matrix.mul_add, map_add, smul_add,
      smul_sub, smul_I_smul_I]
    module
/-- The right derivative on matrices of a smooth function `f` along `X = Y₁ + i • Y₂`,
with `Y₁ = unitaryLiePart hJ hJJ X` and `Y₂ = unitaryLiePart hJ hJJ (-i • X)`, is
`df_x (x * Y₁) + i • df_x (x * Y₂)` at `x`. -/
theorem rightDerivMatrix_apply_apply (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ)
    (f : smoothMatrixFunctions n V) (x : Matrix n n ℂ) :
    (rightDerivMatrix hJ hJJ X f).val x =
      fderiv ℝ f.val x (x * unitaryLiePart hJ hJJ X) +
        Complex.I • fderiv ℝ f.val x (x * unitaryLiePart hJ hJJ (-Complex.I • X)) :=
  rfl

/-- The restriction to the group `U(J)` of a smooth function on all matrices. -/
abbrev smoothMatrixFunctions.restrictUnitary :
    smoothMatrixFunctions n V →ₗ[ℂ] (Matrix.unitaryGroupOf J → V) :=
  LinearMap.funLeft ℂ V (fun g : Matrix.unitaryGroupOf J ↦ g.val.val) ∘ₗ
    (smoothMatrixFunctions n V).subtype

/-- Smooth functions on `U(J)`: the restrictions to the group of the smooth functions on
all matrices. -/
abbrev smoothUnitaryFunctions (J : Matrix n n ℂ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] : Submodule ℂ (Matrix.unitaryGroupOf J → V) :=
  LinearMap.range (smoothMatrixFunctions.restrictUnitary (n := n) (V := V))

/-- If a smooth function on matrices vanishes on the group `U(J)`, then so does its right
derivative along every complex matrix `X`. -/
theorem smoothMatrixFunctions.restrictUnitary_rightDerivMatrix_eq_zero (hJ : Jᴴ = J)
    (hJJ : J * J = 1) (X : Matrix n n ℂ) (f : smoothMatrixFunctions n V)
    (hf : smoothMatrixFunctions.restrictUnitary (J := J) f = 0) :
    smoothMatrixFunctions.restrictUnitary (J := J) (rightDerivMatrix hJ hJJ X f) = 0 := by
  have hJu : IsUnit J := ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩
  funext g
  have h_real (Y : unitaryLie J) :
      fderiv ℝ f.val g.val.val (g.val.val * (Y : Matrix n n ℂ)) = 0 := by
    have h0 : (g * expU hJu ((0 : ℝ) • Y)).val.val = g.val.val := by
      simp only [zero_smul, expU_zero, mul_one]
    have h_chain : HasDerivAt (fun t : ℝ ↦ f.val (g * expU hJu (t • Y)).val.val)
        (fderiv ℝ f.val g.val.val (g.val.val * (Y : Matrix n n ℂ))) 0 := by
      have hcomp := (smoothMatrixFunctions.differentiable_coe f _).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_expU hJu Y g 0)
      rwa [h0] at hcomp
    exact h_chain.unique ((hasDerivAt_const 0 (0 : V)).congr_of_eventuallyEq
      (.of_forall fun t ↦ congrFun hf (g * expU hJu (t • Y))))
  have h1 := h_real (unitaryLiePart hJ hJJ X)
  have h2 := h_real (unitaryLiePart hJ hJJ (-Complex.I • X))
  -- The value of the restriction at `g` is the value at the underlying matrix.
  change (rightDerivMatrix hJ hJJ X f).val g.val.val = 0
  rw [rightDerivMatrix_apply_apply, h1, h2, smul_zero, add_zero]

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
theorem rightDeriv_restrictUnitary (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (X : Matrix n n ℂ) (F : smoothMatrixFunctions n V) :
    rightDeriv hJ hJJ X (smoothMatrixFunctions.restrictUnitary.rangeRestrict F) =
      smoothMatrixFunctions.restrictUnitary.rangeRestrict (rightDerivMatrix hJ hJJ X F) := by
  have hker : ∀ X : Matrix n n ℂ,
      (smoothMatrixFunctions.restrictUnitary (n := n) (J := J) (V := V)).ker ≤
        (smoothMatrixFunctions.restrictUnitary (n := n) (J := J) (V := V)).ker.comap
          (rightDerivMatrix hJ hJJ X) :=
    fun X ↦ smoothMatrixFunctions.restrictUnitary_rightDerivMatrix_eq_zero hJ hJJ X
  exact LieHom.onRange_apply _ _ hker X F

end TauCeti
