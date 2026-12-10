/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.Matrix
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.UnimodularCartanMatrix

/-!
# Resolution classes of quiver vertex simples under the inverse Cartan map

Let `Q` be a finite quiver whose path algebra `kQ` is finite-dimensional, so that `Q` is acyclic
with finitely many arrows. Every `kQ`-module has projective dimension at most one
(`TauCeti.hasProjectiveDimensionLT_two_pathAlgebra`), so every finitely generated `kQ`-module admits
a finite resolution by finitely generated projectives
(`TauCeti.PathAlgebra.finiteModules_le_admitsFiniteResolution`), making `TauCeti.cartanEquiv` an
isomorphism whose inverse sends the class of a module to the alternating class
`TauCeti.moduleEulerClassOf` of a finite projective resolution.

For each vertex `j`, the first-arrow projective resolution
`0 ⟶ ⨁_{a : Σ i, (j ⟶ i)} kQ e_{a.1} ⟶ kQ eⱼ ⟶ Sⱼ ⟶ 0` expresses the inverse Cartan image of
`[Sⱼ]` in `K₀(proj kQ)` as `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]`. This file proves that formula by
identifying `TauCeti.inverseCartanMatrix` with `1 - Aᵀ` using
`TauCeti.PathAlgebra.one_sub_transpose_mul_cartanMatrix_vertexProjective_eq_one`, which gives the
coordinates of each simple class in the vertex-projective class basis.

## Main results

* `TauCeti.PathAlgebra.moduleEulerClassOf_vertexSimpleModule`: the Euler class of a finite
  projective resolution of `Sⱼ` is `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]`.
* `TauCeti.PathAlgebra.cartanEquiv_symm_vertexSimpleModuleFG`: the inverse of the Cartan
  equivalence sends `[Sⱼ]` to `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]`.
* `TauCeti.PathAlgebra.moduleEulerClassOf_vertexSimpleModule_of_isSink` and
  `TauCeti.PathAlgebra.cartanEquiv_symm_vertexSimpleModuleFG_of_isSink`: at a sink `j`, the
  resolution class and inverse Cartan image of `[Sⱼ]` reduce to `[kQ eⱼ]`.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter III, Sections 2--3, for the standard projective resolution of a vertex
  simple and the Cartan matrix of a path algebra.
-/

public section

noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory
open scoped Matrix

universe u v

section General

variable (k : Type (max u v)) (Q : Type u) [Field k] [Quiver.{v} Q] [Fintype Q]
  [FiniteDimensional k (pathAlgebra k Q)]

/-- **The resolution class of a vertex simple** is `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]`, giving
the coordinates of `[Sⱼ]` in the vertex-projective class basis. -/
@[simp low] -- Prefer cancelling outer Cartan maps before expanding a vertex simple's class.
theorem moduleEulerClassOf_vertexSimpleModule (j : Q)
    (hj : (ExactStructure.abelian (ModuleCat.{max u v} (pathAlgebra k Q))).admitsFiniteResolution
      (finiteProjectiveModules (pathAlgebra k Q)) (vertexSimpleModule k Q j)) :
    moduleEulerClassOf (pathAlgebra k Q) hj =
      ExactK0.of.{max u v} (vertexProjective k Q j) -
        ∑ i, (Nat.card (j ⟶ i) : ℤ) • ExactK0.of.{max u v} (vertexProjective k Q i) := by
  classical
  let bP := indecomposableProjectiveClassBasis (vertexProjective k Q)
    (isIndecomposableModule_vertexProjective k Q)
    (pairwise_isEmpty_linearEquiv_vertexProjective k Q)
    (isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
  let bS := simpleClassBasis (vertexSimpleModuleFG k Q)
    (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
    (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
  have hinv :
      inverseCartanMatrix (vertexProjective k Q) (vertexSimpleModuleFG k Q)
          (isIndecomposableModule_vertexProjective k Q)
          (pairwise_isEmpty_linearEquiv_vertexProjective k Q)
          (isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
          (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
          (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
          (finiteModules_le_admitsFiniteResolution k Q) =
        1 - (Matrix.of fun i j : Q ↦ (Nat.card (i ⟶ j) : ℤ))ᵀ :=
    Matrix.left_inv_eq_left_inv
      (inverseCartanMatrix_mul_cartanMatrix (vertexProjective k Q) (vertexSimpleModuleFG k Q)
        (isIndecomposableModule_vertexProjective k Q)
        (pairwise_isEmpty_linearEquiv_vertexProjective k Q)
        (isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
        (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
        (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
        (finiteModules_le_admitsFiniteResolution k Q))
      (one_sub_transpose_mul_cartanMatrix_vertexProjective_eq_one k Q)
  have hcoord (i : Q) :
      bP.repr (moduleEulerClassOf (pathAlgebra k Q) hj) i =
        (if i = j then (1 : ℤ) else 0) - (Nat.card (j ⟶ i) : ℤ) := by
    simpa only [bP, bS, inverseCartanMatrix_apply, simpleClassBasis_apply, cartanInverse_of,
      vertexSimpleModuleFG_obj, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
      Matrix.of_apply] using congrFun₂ hinv i j
  calc
    moduleEulerClassOf (pathAlgebra k Q) hj
        = ∑ i, bP.repr (moduleEulerClassOf (pathAlgebra k Q) hj) i • bP i :=
          (bP.sum_repr _).symm
    _ = ∑ i, ((if i = j then (1 : ℤ) else 0) - (Nat.card (j ⟶ i) : ℤ)) •
          ExactK0.of.{max u v} (vertexProjective k Q i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hcoord i, bP, indecomposableProjectiveClassBasis_apply]
    _ = ∑ i, (if i = j then ExactK0.of.{max u v} (vertexProjective k Q i) else 0) -
          ∑ i, (Nat.card (j ⟶ i) : ℤ) • ExactK0.of.{max u v} (vertexProjective k Q i) := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    _ = ExactK0.of.{max u v} (vertexProjective k Q j) -
          ∑ i, (Nat.card (j ⟶ i) : ℤ) • ExactK0.of.{max u v} (vertexProjective k Q i) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The inverse of the Cartan equivalence on a vertex simple** sends `[Sⱼ]` to the alternating
class `[kQ eⱼ] - ∑ i, #(j ⟶ i) • [kQ eᵢ]` of its first-arrow projective resolution. -/
theorem cartanEquiv_symm_vertexSimpleModuleFG (j : Q) :
    (cartanEquiv (pathAlgebra k Q) (finiteModules_le_admitsFiniteResolution k Q)).symm
        (ExactK0.of.{max u v} (vertexSimpleModuleFG k Q j)) =
      ExactK0.of.{max u v} (vertexProjective k Q j) -
        ∑ i, (Nat.card (j ⟶ i) : ℤ) • ExactK0.of.{max u v} (vertexProjective k Q i) := by
  simp

end General

section IsSink

variable (k : Type (max u v)) (Q : Type u) [Field k] [Quiver.{v} Q] [Finite Q]
  [FiniteDimensional k (pathAlgebra k Q)]

/-- Because `j` is a sink (no outgoing arrows), its vertex simple `Sⱼ` has resolution class
`[kQ eⱼ]`. -/
theorem moduleEulerClassOf_vertexSimpleModule_of_isSink (j : Q) (hj : Quiver.IsSink j)
    (h : (ExactStructure.abelian (ModuleCat.{max u v} (pathAlgebra k Q))).admitsFiniteResolution
      (finiteProjectiveModules (pathAlgebra k Q)) (vertexSimpleModule k Q j)) :
    moduleEulerClassOf (pathAlgebra k Q) h =
      ExactK0.of.{max u v} (vertexProjective k Q j) := by
  let _ := Fintype.ofFinite Q
  have hcard (i : Q) : Nat.card (j ⟶ i) = 0 := @Nat.card_of_isEmpty _ (hj.isEmpty_hom i)
  simp [hcard]

/-- Because `j` is a sink (no outgoing arrows), the inverse of the Cartan equivalence sends `[Sⱼ]`
to `[kQ eⱼ]`. -/
theorem cartanEquiv_symm_vertexSimpleModuleFG_of_isSink (j : Q) (hj : Quiver.IsSink j) :
    (cartanEquiv (pathAlgebra k Q) (finiteModules_le_admitsFiniteResolution k Q)).symm
        (ExactK0.of.{max u v} (vertexSimpleModuleFG k Q j)) =
      ExactK0.of.{max u v} (vertexProjective k Q j) := by
  simpa only [cartanEquiv_symm_apply, cartanInverse_of, vertexSimpleModuleFG_obj] using
    moduleEulerClassOf_vertexSimpleModule_of_isSink k Q j hj _

end IsSink

end TauCeti.PathAlgebra
