/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Scalar extension of binary product algebras

The product comparison is compatible with scalar maps and its coordinates are the
scalar extensions of the projection algebra maps.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {A B C S T : Type*} [CommSemiring A] [Semiring B] [Semiring C]
  [Algebra A B] [Algebra A C] [CommSemiring S] [Algebra A S]

/-- The projections from the scalar extension of a product are the two coordinates of
the canonical product comparison. -/
theorem prodRight_apply_eq_pair (z : S ⊗[A] (B × C)) :
    prodRight A S S B C z =
      (map (AlgHom.id A S) (AlgHom.fst A B C) z,
        map (AlgHom.id A S) (AlgHom.snd A B C) z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul s b => simp [prodRight_tmul]
  | add x y hx hy => simp [hx, hy, Prod.mk_add_mk]

/-- The extension of the first projection is the first coordinate on a tensor
reconstructed by the inverse product comparison. -/
theorem map_fst_prodRight_symm (z : (S ⊗[A] B) × (S ⊗[A] C)) :
    map (AlgHom.id A S) (AlgHom.fst A B C) ((prodRight A S S B C).symm z) = z.1 := by
  have h := congrArg Prod.fst (prodRight_apply_eq_pair ((prodRight A S S B C).symm z))
  simpa only [AlgEquiv.apply_symm_apply] using h.symm

/-- The extension of the second projection is the second coordinate on a tensor
reconstructed by the inverse product comparison. -/
theorem map_snd_prodRight_symm (z : (S ⊗[A] B) × (S ⊗[A] C)) :
    map (AlgHom.id A S) (AlgHom.snd A B C) ((prodRight A S S B C).symm z) = z.2 := by
  have h := congrArg Prod.snd (prodRight_apply_eq_pair ((prodRight A S S B C).symm z))
  simpa only [AlgEquiv.apply_symm_apply] using h.symm

variable [CommSemiring T] [Algebra A T]

/-- The inverse product comparison commutes with changing the left tensor factor. -/
theorem map_prodRight_symm (φ : S →ₐ[A] T) (x : S ⊗[A] B) (y : S ⊗[A] C) :
    map φ (AlgHom.id A (B × C)) ((prodRight A S S B C).symm (x, y)) =
      (prodRight A T T B C).symm (map φ (AlgHom.id A B) x, map φ (AlgHom.id A C) y) := by
  have natural (z : S ⊗[A] (B × C)) :
      prodRight A T T B C (map φ (AlgHom.id A (B × C)) z) =
        (map φ (AlgHom.id A B) (prodRight A S S B C z).1,
          map φ (AlgHom.id A C) (prodRight A S S B C z).2) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul s b => simp [prodRight_tmul]
    | add z w hz hw => simp [hz, hw, Prod.mk_add_mk]
  apply (prodRight A T T B C).injective
  simp [natural]

end Algebra.TensorProduct
