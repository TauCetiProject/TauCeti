/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.Algebra.OreExtension.Derivation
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
* `Derivation.matrixConnection_comp`, `Derivation.map_matrixConnection`: the connection operator is
  natural in the module and in the coefficient ring.
-/

public noncomputable section

open TauCeti TauCeti.OreExtension
open scoped Matrix.Module

/-- Regarding matrices of coefficients as matrices over an Ore extension is multiplicative. -/
theorem TauCeti.OreExtension.matrixMap_C_mul {k S : Type*} [CommSemiring k] [Semiring S]
    [Algebra k S] {σ : S →ₐ[k] S} {δ : SigmaDerivation σ} {l m n : Type*} [Fintype m]
    (M : Matrix l m S) (N : Matrix m n S) :
    (M * N).map (C : S → OreExtension σ δ) = M.map C * N.map C := by
  have hC : ⇑(CRingHom : S →+* OreExtension σ δ) = C := funext CRingHom_eq_C
  rw [← hC, Matrix.map_mul]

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
    rw [← mul_smul, ← matrixMap_C_mul, hA, Matrix.map_sub _ (map_sub C), sub_smul, matrixMap_C_mul,
      mul_smul]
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

end Derivation
