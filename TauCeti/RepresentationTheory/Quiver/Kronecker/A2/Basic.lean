/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.ResolutionClass
public import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Simple.ExtEuler
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# The Cartan and Euler matrices of the `A₂` quiver

The one-arrow generalized Kronecker quiver is the oriented Dynkin quiver `1 ⟶ 2`. This file
checks the Cartan and Euler conventions of the Grothendieck--Euler formalism on that smallest
nontrivial example. Vertices are ordered source first, unlike
`TauCeti.Quiver.Kronecker.vertexEquiv`, whose target-first order is adapted to upper-triangular
path-algebra matrices.

For an arrow type with one element, the two indecomposable projectives have dimension vectors
`(1, 1)` and `(0, 1)`. Thus, with simple coordinates in the rows and projectives in the columns,
the Cartan matrix is

```text
[1 0]
[1 1].
```

The same matrix is the categorical Cartan matrix of the path algebra, whose entries are the
composition multiplicities `[kQ eⱼ : Sᵢ]` of the vertex projectives: the Cartan map sends `[P₁]`
to `[S₁] + [S₂]` and `[P₂]` to `[S₂]`.

The Ringel Euler matrix is `[1, -1; 0, 1]`. Its product with the transposed Cartan matrix is the
identity on either side, its symmetrization is the type `A₂` Cartan matrix, and its determinant is
`1`. The last theorem computes the same Euler matrix categorically: it applies the Ext-Euler
calculation obtained from the length-one projective resolutions of the two vertex simples.

## Main results

* `TauCeti.Quiver.Kronecker.projectiveDimensionMatrix_eq_cartanMatrixA2`: the projective
  path-counting matrix is `[1, 0; 1, 1]`.
* `TauCeti.Quiver.Kronecker.submatrix_cartanMatrix_vertexProjective_eq_cartanMatrixA2`: the
  categorical Cartan matrix of the path algebra is `[1, 0; 1, 1]`.
* `TauCeti.Quiver.Kronecker.cartanMap_vertexProjective_src` and
  `TauCeti.Quiver.Kronecker.cartanMap_vertexProjective_tgt`: the Cartan map sends `[P₁]` to
  `[S₁] + [S₂]` and `[P₂]` to `[S₂]`.
* `TauCeti.Quiver.Kronecker.cartanEquiv_symm_vertexSimpleModuleFG_src` and
  `TauCeti.Quiver.Kronecker.cartanEquiv_symm_vertexSimpleModuleFG_src_A2`: the inverse of the
  Cartan equivalence sends `[S_src]` to `[P_src] - (#A) • [P_tgt]`, and `[S₁]` to `[P₁] - [P₂]`
  for `A₂`.
* `TauCeti.Quiver.Kronecker.submatrix_toMatrix_eulerForm_eq_eulerMatrixA2`: the quiver Euler
  matrix is
  `[1, -1; 0, 1]`.
* `TauCeti.Quiver.Kronecker.eulerMatrixA2_add_transpose`: its symmetrization is
  `CartanMatrix.A 2`.
* `TauCeti.Quiver.Kronecker.det_eulerMatrixA2`: it is unimodular.
* `TauCeti.Quiver.Kronecker.extEulerMatrix_A2_eq`: the Ext-Euler matrix of the vertex simples is
  the same Euler matrix.

## References

See Assem--Simson--Skowroński, *Elements of the Representation Theory of Associative Algebras
I*, Chapter III, Sections 2--3.
-/

public section

namespace TauCeti

open _root_.Quiver
open scoped _root_.Matrix

universe u v

namespace Quiver.Kronecker

variable {A : Type v}

/-- The Cartan matrix `[1, 0; 1, 1]` of the quiver `1 ⟶ 2`, with simple coordinates in the
rows and indecomposable projectives in the columns. -/
def cartanMatrixA2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]

/-- The entries of the `A₂` Cartan matrix. -/
@[simp]
theorem cartanMatrixA2_apply (i j : Fin 2) :
    cartanMatrixA2 i j = !![1, 0; 1, 1] i j := by
  rw [cartanMatrixA2]

section Unique

variable [Unique A]

/-- The columns of the `A₂` Cartan matrix are the dimension vectors of its indecomposable
projectives. In particular, they are `P₁ = (1, 1)` and `P₂ = (0, 1)`. -/
theorem projectiveDimensionMatrix_eq_cartanMatrixA2 (k : Type u) [Field k] :
    (fun i j : Fin 2 ↦
      (dimVector (indecProjRep k (Kronecker A) (![src, tgt] j)) (![src, tgt] i) : ℤ)) =
        cartanMatrixA2 := by
  ext i j
  rw [dimVector_indecProjRep]
  fin_cases i <;> fin_cases j <;> simp [cartanMatrixA2]

/-- An entry of the projective dimension matrix is the corresponding Cartan matrix entry. -/
@[simp]
theorem projectiveDimensionMatrix_apply (k : Type u) [Field k] (i j : Fin 2) :
    dsimp% only [CategoryTheory.Paths.of_obj]
    (Module.finrank k ((indecProjRep k (Kronecker A) (![src, tgt] j)).obj
      ((CategoryTheory.Paths.of (Kronecker A)).obj (![src, tgt] i))) : ℤ) = cartanMatrixA2 i j := by
  simpa only [dimVector_apply, CategoryTheory.Paths.of_obj] using
    congrFun (congrFun (projectiveDimensionMatrix_eq_cartanMatrixA2 k) i) j

/-- **The categorical Cartan matrix of `1 ⟶ 2` is `[1, 0; 1, 1]`.** In the bases of vertex
projectives `kQ eᵢ` and vertex simples `Sᵢ` of the path algebra, ordered source first, the
composition multiplicities `[kQ eⱼ : Sᵢ]` form `cartanMatrixA2`. -/
theorem submatrix_cartanMatrix_vertexProjective_eq_cartanMatrixA2 (k : Type v) [Field k] :
    (cartanMatrix (PathAlgebra.vertexProjective k (Kronecker A))
        (vertexSimpleModuleFG k (Kronecker A))
        (PathAlgebra.isIndecomposableModule_vertexProjective k (Kronecker A))
        (PathAlgebra.pairwise_isEmpty_linearEquiv_vertexProjective k (Kronecker A))
        (PathAlgebra.isExhaustiveIndecomposableProjectiveFamily_vertexProjective k (Kronecker A))
        (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k (Kronecker A))
        (isExhaustiveSimpleFamily_vertexSimpleModuleFG k (Kronecker A))).submatrix
      ![src, tgt] ![src, tgt] = cartanMatrixA2 := by
  ext i j
  rw [Matrix.submatrix_apply, PathAlgebra.cartanMatrix_vertexProjective_apply,
    ← dimVector_indecProjRep (k := k)]
  exact congrFun (congrFun (projectiveDimensionMatrix_eq_cartanMatrixA2 k) i) j

/-- The Cartan map of `1 ⟶ 2` sends the class of the source projective `P₁` to `[S₁] + [S₂]`. -/
theorem cartanMap_vertexProjective_src (k : Type v) [Field k] :
    cartanMap (pathAlgebra k (Kronecker A))
        (ExactK0.of (PathAlgebra.vertexProjective k (Kronecker A) src)) =
      ExactK0.of (vertexSimpleModuleFG k (Kronecker A) src) +
        ExactK0.of (vertexSimpleModuleFG k (Kronecker A) tgt) := by
  rw [PathAlgebra.cartanMap_vertexProjective]
  simp

/-- The Cartan map of `1 ⟶ 2` sends the class of the target projective `P₂` to `[S₂]`. -/
theorem cartanMap_vertexProjective_tgt (k : Type v) [Field k] :
    cartanMap (pathAlgebra k (Kronecker A))
        (ExactK0.of (PathAlgebra.vertexProjective k (Kronecker A) tgt)) =
      ExactK0.of (vertexSimpleModuleFG k (Kronecker A) tgt) := by
  rw [PathAlgebra.cartanMap_vertexProjective]
  simp

end Unique

/-- **The inverse of the Cartan equivalence on the source vertex simple** of a generalized
Kronecker quiver sends `[S_src]` to `[P_src] - (#A) • [P_tgt]`. -/
theorem cartanEquiv_symm_vertexSimpleModuleFG_src [Finite A] (k : Type v) [Field k] :
    (cartanEquiv (pathAlgebra k (Kronecker A))
        (PathAlgebra.finiteModules_le_admitsFiniteResolution k (Kronecker A))).symm
        (ExactK0.of.{v} (vertexSimpleModuleFG k (Kronecker A) src)) =
      ExactK0.of.{v} (PathAlgebra.vertexProjective k (Kronecker A) src) -
        (Nat.card A : ℤ) • ExactK0.of.{v} (PathAlgebra.vertexProjective k (Kronecker A) tgt) := by
  let _ : Fintype A := Fintype.ofFinite A
  have hcard : Nat.card ((src : Kronecker A) ⟶ tgt) = Nat.card A := by
    rw [Nat.card_eq_fintype_card, card_hom_src_tgt, Nat.card_eq_fintype_card]
  simp only [PathAlgebra.cartanEquiv_symm_vertexSimpleModuleFG, sum_univ, Nat.card_of_isEmpty,
    CharP.cast_eq_zero, zero_smul, hcard, zero_add]

/-- **The inverse of the Cartan equivalence of `1 ⟶ 2` sends `[S₁]` to `[P₁] - [P₂]`**, matching
the finite projective resolution `0 ⟶ P₂ ⟶ P₁ ⟶ S₁ ⟶ 0`. -/
theorem cartanEquiv_symm_vertexSimpleModuleFG_src_A2 [Unique A] (k : Type v) [Field k] :
    (cartanEquiv (pathAlgebra k (Kronecker A))
        (PathAlgebra.finiteModules_le_admitsFiniteResolution k (Kronecker A))).symm
        (ExactK0.of.{v} (vertexSimpleModuleFG k (Kronecker A) src)) =
      ExactK0.of.{v} (PathAlgebra.vertexProjective k (Kronecker A) src) -
        ExactK0.of.{v} (PathAlgebra.vertexProjective k (Kronecker A) tgt) := by
  rw [cartanEquiv_symm_vertexSimpleModuleFG_src (A := A) k, Nat.card_unique, Nat.cast_one,
    one_smul]

/-- The Ringel Euler matrix `[1, -1; 0, 1]` of the quiver `1 ⟶ 2`, with vertices ordered source
first. -/
def eulerMatrixA2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

/-- The entries of the `A₂` Ringel Euler matrix. -/
@[simp]
theorem eulerMatrixA2_apply (i j : Fin 2) :
    eulerMatrixA2 i j = !![1, -1; 0, 1] i j := by
  rw [eulerMatrixA2]

variable [Unique A]

/-- The Ringel Euler matrix of `1 ⟶ 2` is `[1, -1; 0, 1]` in source-first coordinates. -/
theorem submatrix_toMatrix_eulerForm_eq_eulerMatrixA2 :
    ((eulerForm (Kronecker A)).toMatrix (Pi.basisFun ℤ (Kronecker A))).submatrix
      ![src, tgt] ![src, tgt] = eulerMatrixA2 := by
  let _ : Fintype A := Unique.fintype
  ext i j
  simp only [Matrix.submatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    Pi.basisFun_apply]
  fin_cases i <;> fin_cases j <;> rw [eulerForm_apply] <;>
    simp [eulerMatrixA2, Fintype.card_unique]

omit A [Unique A] in
/-- The transposed Cartan matrix times the Euler matrix is the identity. This is the first half of
the integral identity `E = C⁻ᵀ`. -/
@[simp]
theorem cartanMatrixA2_transpose_mul_eulerMatrixA2 :
    cartanMatrixA2ᵀ * eulerMatrixA2 = 1 := by
  decide

omit A [Unique A] in
/-- The Euler matrix times the transposed Cartan matrix is the identity. Together with
`cartanMatrixA2_transpose_mul_eulerMatrixA2`, this proves `E = C⁻ᵀ` over `ℤ`. -/
@[simp]
theorem eulerMatrixA2_mul_cartanMatrixA2_transpose :
    eulerMatrixA2 * cartanMatrixA2ᵀ = 1 := by
  decide

omit A [Unique A] in
/-- The symmetrized Euler matrix of `1 ⟶ 2` is the type `A₂` Cartan matrix. -/
@[simp]
theorem eulerMatrixA2_add_transpose :
    eulerMatrixA2 + eulerMatrixA2ᵀ = CartanMatrix.A 2 := by
  rw [CartanMatrix.A_two]
  decide

omit A [Unique A] in
/-- The Euler matrix of `1 ⟶ 2` is unimodular. The resulting numerical Grothendieck groups of
`1 ⟶ 2` are checked in `TauCeti.Examples.RepresentationTheory.GrothendieckGroup.Quiver.A2Numerical`,
from the perfect-pairing theorems for every finite acyclic quiver. -/
@[simp]
theorem det_eulerMatrixA2 : eulerMatrixA2.det = 1 := by
  simp [eulerMatrixA2, Matrix.det_fin_two_of]

/-- The Ext-Euler matrix computed from the length-one projective resolutions of the vertex simples
is the Ringel Euler matrix `[1, -1; 0, 1]`. This checks the arrow orientation and transpose
conventions against the categorical pairing. -/
theorem extEulerMatrix_A2_eq (k : Type v) [Field k] :
    (fun i j : Fin 2 ↦
      let si : Kronecker A := ![src, tgt] i
      let sj : Kronecker A := ![src, tgt] j
      extEuler k (isEulerAdmissible_vertexSimpleModule k (Kronecker A) si
        (vertexSimpleModule k (Kronecker A) sj)
        (finiteDimensional_vertexSimpleModule_obj (k := k) (Q := Kronecker A) sj si)
        (fun a _ ↦ finiteDimensional_vertexSimpleModule_obj
          (k := k) (Q := Kronecker A) sj a))) = eulerMatrixA2 := by
  let _ : Fintype A := Unique.fintype
  ext i j
  let si : Kronecker A := ![src, tgt] i
  let sj : Kronecker A := ![src, tgt] j
  rw [extEuler_vertexSimpleModule_vertexSimpleModule k (Kronecker A) si sj]
  dsimp [si, sj]
  have h := congrFun
    (congrFun (submatrix_toMatrix_eulerForm_eq_eulerMatrixA2 (A := A)) i) j
  simp only [Matrix.submatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    Pi.basisFun_apply, eulerForm_single_single] at h
  by_cases hij : (![src, tgt] i : Kronecker A) = ![src, tgt] j <;>
    simpa only [hij, ↓reduceIte, Nat.card_eq_fintype_card] using h

end Quiver.Kronecker

end TauCeti
