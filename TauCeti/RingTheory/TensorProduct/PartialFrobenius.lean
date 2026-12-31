/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The partial Frobenius on matrices over a tensor product

Let `k` be a finite field with `q` elements and let `S` and `B` be commutative `k`-algebras. The
_partial Frobenius_ of `S ⊗[k] B` is `c ⊗ x ↦ c ^ q ⊗ x`. A square matrix `A` over `R ⊗[k] B`, for
`S` an `R`-algebra, defines the map `h ↦ A * φ(h)` on matrices over `S ⊗[k] B`, where `φ` is the
partial Frobenius on the entries. It is semilinear with respect to `φ`, and natural in `S` and `B`.

## Main declarations

* `Matrix.partialFrobeniusMul`: the semilinear map `h ↦ A * φ(h)`;
* `Matrix.partialFrobeniusMul_map`, `Matrix.partialFrobeniusMul_map_lTensor`: it commutes with
  algebra maps in `S` and in `B`.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct (rTensor lTensor)
open FiniteField (frobeniusAlgHom)

namespace Matrix

variable {k R S T B ι ι' : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
  [CommRing B] [Algebra k B] [Fintype ι]

/-- The semilinear map `h ↦ A * φ(h)` on matrices over `S ⊗[k] B`, for a matrix `A` over
`R ⊗[k] B` and `φ` the partial Frobenius `c ⊗ x ↦ c ^ q ⊗ x` of `S ⊗[k] B`. -/
noncomputable def partialFrobeniusMul (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    Matrix ι ι' (S ⊗[k] B) :=
  A.map (rTensor B (IsScalarTower.toAlgHom k R S)) * h.map (rTensor B (frobeniusAlgHom k S))

theorem partialFrobeniusMul_def (A : Matrix ι ι (R ⊗[k] B)) (h : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul h = A.map (rTensor B (IsScalarTower.toAlgHom k R S)) *
      h.map (rTensor B (frobeniusAlgHom k S)) :=
  (rfl)

@[simp]
theorem partialFrobeniusMul_zero (A : Matrix ι ι (R ⊗[k] B)) :
    A.partialFrobeniusMul (0 : Matrix ι ι' (S ⊗[k] B)) = 0 := by
  rw [partialFrobeniusMul_def, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]

@[simp]
theorem partialFrobeniusMul_add (A : Matrix ι ι (R ⊗[k] B)) (h h' : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul (h + h') = A.partialFrobeniusMul h + A.partialFrobeniusMul h' := by
  simp only [partialFrobeniusMul_def, Matrix.map_add _ (map_add _), Matrix.mul_add]

/-- The map `h ↦ A * φ(h)` is semilinear with respect to the partial Frobenius `φ`. -/
@[simp]
theorem partialFrobeniusMul_smul (A : Matrix ι ι (R ⊗[k] B)) (c : S ⊗[k] B)
    (h : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul (c • h) =
      rTensor B (frobeniusAlgHom k S) c • A.partialFrobeniusMul h := by
  rw [partialFrobeniusMul_def, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul,
    ← partialFrobeniusMul_def]

/-- Multiplying `h` on the right by `C` multiplies `A * φ(h)` on the right by `φ(C)`. -/
theorem partialFrobeniusMul_mul {ι'' : Type*} [Fintype ι'] (A : Matrix ι ι (R ⊗[k] B))
    (h : Matrix ι ι' (S ⊗[k] B)) (C : Matrix ι' ι'' (S ⊗[k] B)) :
    A.partialFrobeniusMul (h * C) =
      A.partialFrobeniusMul h * C.map (rTensor B (frobeniusAlgHom k S)) := by
  rw [partialFrobeniusMul_def, Matrix.map_mul, ← Matrix.mul_assoc, ← partialFrobeniusMul_def]

/-- The semilinear map `h ↦ A * φ(h)` commutes with base change along an `R`-algebra map. -/
@[simp]
theorem partialFrobeniusMul_map (A : Matrix ι ι (R ⊗[k] B)) (f : S →ₐ[R] T)
    (h : Matrix ι ι' (S ⊗[k] B)) :
    A.partialFrobeniusMul (h.map (rTensor B (f.restrictScalars k))) =
      (A.partialFrobeniusMul h).map (rTensor B (f.restrictScalars k)) := by
  have h₁ : rTensor (R := k) B (IsScalarTower.toAlgHom k R T) =
      (rTensor (R := k) B (f.restrictScalars k)).comp
        (rTensor B (IsScalarTower.toAlgHom k R S)) := by
    ext <;> simp
  have h₂ : (rTensor (R := k) B (frobeniusAlgHom k T)).comp (rTensor B (f.restrictScalars k)) =
      (rTensor B (f.restrictScalars k)).comp (rTensor B (frobeniusAlgHom k S)) := by
    ext <;> simp
  simp only [partialFrobeniusMul_def, h₁, Matrix.map_map, Matrix.map_mul, ← AlgHom.coe_comp, h₂]

/-- The semilinear map `h ↦ A * φ(h)` commutes with a change of the `k`-algebra `B`. -/
@[simp]
theorem partialFrobeniusMul_map_lTensor {C : Type*} [CommRing C] [Algebra k C]
    (A : Matrix ι ι (R ⊗[k] B)) (g : B →ₐ[k] C) (h : Matrix ι ι' (S ⊗[k] B)) :
    (A.map (lTensor (S := k) R g)).partialFrobeniusMul (h.map (lTensor (S := k) S g)) =
      (A.partialFrobeniusMul h).map (lTensor (S := k) S g) := by
  simp only [partialFrobeniusMul_def, Matrix.map_mul, Matrix.map_map, ← AlgHom.coe_comp,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]

end Matrix
