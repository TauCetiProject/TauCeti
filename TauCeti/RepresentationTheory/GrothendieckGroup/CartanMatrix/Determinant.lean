/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Gram.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix.Basic

/-!
# The determinant consequence of a Gram form for the Cartan matrix

Let `R` be an Artinian ring with exhaustive families `(P i)` of indecomposable projective
modules and `(S i)` of simple modules, indexed by a finite type `I`, with `P i` a projective
cover of `S i`. If the Cartan matrix of these families is a Gram matrix `C = D.transpose * D` for an
integer matrix `D` — as Brauer reciprocity asserts for the decomposition matrix of a modular
system — and the columns of `D` are linearly independent, then the determinant of `C` is nonzero.
(Symmetry of such a `C` is `hC ▸ Matrix.isSymm_transpose_mul_self D`.)

The linear-algebra input is the Gram determinant criterion `Matrix.det_mul_transpose_ne_zero_iff`,
applied over `ℤ` to `D.transpose`.

## Main results

* `TauCeti.cartanMatrix_det_ne_zero_of_eq_transpose_mul_decomposition`: a Cartan matrix in
  Gram form with linearly independent columns has nonzero determinant.

## References

* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
* Peter Webb, *A Course in Finite Group Representation Theory*, 2016, Theorem 9.5.4 and
  Corollary 9.5.6.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.ObjectProperty
open scoped Matrix

universe u v w

variable {R : Type u} [Ring R] [IsArtinianRing R]
variable {I : Type v} [Fintype I]
variable (P : I → (finiteProjectiveModules R).FullSubcategory)
variable (S : I → FGModuleCat.{u} R) [∀ i, IsSimpleModule R (S i)]
variable (hind : ∀ i, IsIndecomposableModule R (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)
variable {κ : Type w} [Fintype κ] (D : Matrix κ I ℤ)

/-- **Nonvanishing of the Cartan determinant from Brauer reciprocity.** If the Cartan matrix
equals `Dᵀ * D` for an integer matrix `D`, as Brauer reciprocity asserts for the decomposition
matrix of a modular system, and the columns of `D` are linearly independent, then the
determinant of the Cartan matrix is nonzero. -/
theorem cartanMatrix_det_ne_zero_of_eq_transpose_mul_decomposition [DecidableEq I]
    (hC : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = D.transpose * D)
    (hD : LinearIndependent ℤ D.col) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  simpa only [hC, Matrix.transpose_transpose] using
    Matrix.det_mul_transpose_ne_zero_iff (A := Dᵀ).mpr hD

end TauCeti
