/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.RingTheory.Derivation.ChangeOfVariables.Basic
public import TauCeti.RingTheory.Derivation.Matrix.Basic

/-!
# The connection operator of a matrix

Let `B` be a commutative ring with a derivation `D`. A square matrix `A` over `B` defines the
connection operator `y ↦ y' + A y` on column vectors. This file defines it for vectors with entries
in any left module `M` over the ring `D.OperatorRing` of differential operators `∑ bᵢ Xⁱ`, where `X`
acts in place of `D`. For `M = B` this is the usual operator, and for `M = D.OperatorRing` the
entries are themselves differential operators.

## Main definitions

* `Derivation.matrixConnection D A`: the connection operator `y ↦ y' + A y`.

## Main results

* `Derivation.matrixConnection_matrixGauge`: the gauge transform of `A` by `g` corresponds to
  conjugating the connection operator by `g`.
* `Derivation.matrixGauge_inv_apply_of_matrixConnection_col`: the columns of the gauge transform by
  `g⁻¹` for which the connection operator carries a column of `g` to another one.
* `Derivation.matrixConnection_comp`, `Derivation.map_matrixConnection`: the connection operator is
  natural in the module and in the coefficient ring.
* `Derivation.matrixConnection_smul_map_add_scalar`: the connection operator under a change of
  variables.
-/

public noncomputable section

open TauCeti TauCeti.OreExtension
open scoped Matrix.Module

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module D.OperatorRing M]

/-- The connection operator `D + A` on vectors with entries in a left module `M` over the
differential operators, where `D` acts through `X`: the `i`-th entry of the image of `y` is
`X • yᵢ + ∑ⱼ Aᵢⱼ • yⱼ`. For `M = B` this is the operator `y ↦ y' + A y`
(`Derivation.matrixConnection_eq`). -/
def matrixConnection (A : Matrix ι ι B) : (ι → M) →+ (ι → M) :=
  DistribSMul.toAddMonoidHom (ι → M) (X : D.OperatorRing) +
    DistribSMul.toAddMonoidHom (ι → M) (A.map (C : B → D.OperatorRing))

theorem matrixConnection_def (A : Matrix ι ι B) (y : ι → M) :
    D.matrixConnection A y = (X : D.OperatorRing) • y + A.map (C : B → D.OperatorRing) • y :=
  (rfl)

theorem matrixConnection_apply (A : Matrix ι ι B) (y : ι → M) (i : ι) :
    D.matrixConnection A y i =
      (X : D.OperatorRing) • y i + ∑ j, (C (A i j) : D.OperatorRing) • y j := by
  simp [matrixConnection_def]

/-- On vectors with entries in `B`, the connection operator is `y ↦ y' + A y`. -/
theorem matrixConnection_eq (A : Matrix ι ι B) (y : ι → B) :
    D.matrixConnection A y = D ∘ y + A.mulVec y := by
  ext i
  simp [matrixConnection_apply, Matrix.mulVec, dotProduct]

/-- **The Leibniz rule** for the connection operator on vectors with entries in `B`. -/
theorem matrixConnection_smul (A : Matrix ι ι B) (b : B) (y : ι → B) :
    D.matrixConnection A (b • y) = D b • y + b • D.matrixConnection A y := by
  rw [matrixConnection_eq, matrixConnection_eq, Matrix.mulVec_smul]
  ext i
  simp
  ring

/-- If the connection operator `D + A` carries the `j`-th column of `g` to the `k`-th, then the
`j`-th column of the gauge transform of `A` by `g⁻¹` is the `k`-th standard basis vector. The gauge
transform by `g⁻¹` is the matrix of `D + A` in the basis formed by the columns of `g`. -/
theorem matrixGauge_inv_apply_of_matrixConnection_col {A : Matrix ι ι B}
    {g : Matrix.GeneralLinearGroup ι B} {j k : ι}
    (h : D.matrixConnection A ((g : Matrix ι ι B).col j) = (g : Matrix ι ι B).col k) (i : ι) :
    D.matrixGauge g⁻¹ A i j = (1 : Matrix ι ι B) i k := by
  have h' : (A * (g : Matrix ι ι B) + (g : Matrix ι ι B).map D).col j =
      (g : Matrix ι ι B).col k := by
    rw [← h, matrixConnection_eq, add_comm]
    ext i
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  rw [matrixGauge_inv, Matrix.mul_assoc, ← mul_add, ← Units.inv_mul g]
  simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using
    congrArg (fun v ↦ (↑g⁻¹ : Matrix ι ι B).mulVec v i) h'

/-- The connection operator commutes with maps of modules over the differential operators. -/
theorem matrixConnection_comp {M' : Type*} [AddCommGroup M'] [Module D.OperatorRing M']
    (f : M →ₗ[D.OperatorRing] M') (A : Matrix ι ι B) (y : ι → M) :
    D.matrixConnection A (f ∘ y) = f ∘ D.matrixConnection A y := by
  ext i
  simp [matrixConnection_apply]

/-- **Gauge equivariance**: the connection operator of the gauge transform `g A g⁻¹ - (Dg) g⁻¹`
is the conjugate `g (D + A) g⁻¹`. -/
theorem matrixConnection_matrixGauge (g : Matrix.GeneralLinearGroup ι B) (A : Matrix ι ι B)
    (y : ι → M) :
    D.matrixConnection (D.matrixGauge g A) ((g : Matrix ι ι B).map (C : B → D.OperatorRing) • y) =
      (g : Matrix ι ι B).map (C : B → D.OperatorRing) • D.matrixConnection A y := by
  have hX : (X : D.OperatorRing) • (g : Matrix ι ι B).map (C : B → D.OperatorRing) • y =
      (g : Matrix ι ι B).map (C : B → D.OperatorRing) • (X : D.OperatorRing) • y +
        ((g : Matrix ι ι B).map D).map (C : B → D.OperatorRing) • y := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.Module.smul_apply, Finset.smul_sum,
      Matrix.map_apply, ← Finset.sum_add_distrib, ← mul_smul, OperatorRing.X_mul_C, add_smul]
  have hA : D.matrixGauge g A * (g : Matrix ι ι B) =
      (g : Matrix ι ι B) * A - (g : Matrix ι ι B).map D := by
    rw [D.matrixGauge_eq_iff.1 rfl, sub_sub_cancel]
  have hAy : (D.matrixGauge g A).map (C : B → D.OperatorRing) •
      (g : Matrix ι ι B).map (C : B → D.OperatorRing) • y =
      (g : Matrix ι ι B).map (C : B → D.OperatorRing) • A.map (C : B → D.OperatorRing) • y -
        ((g : Matrix ι ι B).map D).map (C : B → D.OperatorRing) • y := by
    rw [← coe_CRingHom, ← mul_smul, ← Matrix.map_mul, hA, Matrix.map_sub _ (map_sub CRingHom),
      sub_smul, Matrix.map_mul, mul_smul]
  rw [matrixConnection_def, matrixConnection_def, hX, hAy, smul_add]
  abel

section Map

variable {R' B' : Type*} [CommSemiring R'] [CommRing B'] [Algebra R' B'] {D}
  {D' : Derivation R' B' B'} (φ : B →+* B') (hφ : ∀ b, φ (D b) = D' (φ b))

/-- The connection operator is natural in the coefficient ring. -/
theorem map_matrixConnection (A : Matrix ι ι B)
    (y : ι → D.OperatorRing) (i : ι) :
    OperatorRing.map φ hφ (D.matrixConnection A y i) =
      D'.matrixConnection (A.map φ) (OperatorRing.map φ hφ ∘ y) i := by
  simp [matrixConnection_apply]

end Map

section ChangeOfVariables

variable {R' B' : Type*} [CommSemiring R'] [CommRing B'] [Algebra R' B'] {D}
  {D' : Derivation R' B' B'} {σ : B →+* B'} {v : B'ˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b))

/-- **The connection operator under a change of variables.** Pulling `D + A` back along `σ` gives
`D' + v σ(A)`. Let `f` be a map of modules over the differential operators which is semilinear along
the change of variables by `(σ, v, w)`, for instance this change of variables itself, or `σ` if
`w = 0` (`Derivation.OperatorRing.pullback_smul_map`). With `w` as an additional scalar matrix, the
operator of the pullback on `f(y)` is `v` times the image of `(D + A) y`. -/
theorem matrixConnection_smul_map_add_scalar {M' : Type*} [AddCommGroup M']
    [Module D'.OperatorRing M'] {w : B'} (f : M →ₛₗ[OperatorRing.pullback hσ w] M')
    (A : Matrix ι ι B) (y : ι → M) (i : ι) :
    D'.matrixConnection ((v : B') • A.map σ + Matrix.scalar ι w) (f ∘ y) i =
      (C (v : B') : D'.OperatorRing) • f (D.matrixConnection A y i) := by
  have hsum : ∑ j, (C (Matrix.scalar ι w i j) : D'.OperatorRing) • f (y j) =
      (C w : D'.OperatorRing) • f (y i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj.symm]]
    simp
  simp only [matrixConnection_apply, Function.comp_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_add, map_sum, map_smulₛₗ, add_smul, Finset.sum_add_distrib,
    hsum, smul_add, OperatorRing.pullback_C, ← mul_smul, OperatorRing.C_mul_pullback_X,
    Finset.smul_sum, C_mul]
  abel

end ChangeOfVariables

end Derivation
