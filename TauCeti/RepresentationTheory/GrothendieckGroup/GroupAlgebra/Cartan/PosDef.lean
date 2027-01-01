/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Hom
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Nonsingular
import TauCeti.RepresentationTheory.AsModule.Projective.Finrank
import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ProjectiveCover
import TauCeti.RingTheory.Semisimple.Schur

/-!
# The Cartan matrix of a finite group algebra is positive definite

Let `k` be a field and `G` a finite group. For finitely generated projective `k[G]`-modules `P i`,
the matrix of the dimensions `dim_k Hom(P i, P j)` is `Mᵀ M` for a matrix `M` of natural numbers, by
`TauCeti.exists_finrank_linearMap_eq_sum_mul_of_projective`.

When the `P i` are the indecomposable projective modules, each once up to isomorphism, this matrix
is the Cartan matrix `C` with row `i` multiplied by `dim_k End(S i)`. As `C` is nonsingular
(`TauCeti.det_cartanMatrix_ne_zero`), the matrix is positive definite. If every simple module has
endomorphism ring `k`, for instance if `k` is algebraically closed, then `C` itself is symmetric and
positive definite.

These statements need no `p`-modular system, and no hypothesis that `k` splits `G` except for the
last one. The symmetry of `C` itself does need it: in general only `diagonal (dim_k End(S i)) * C`
is symmetric. For instance `𝔽₂[A₄]` has two simple modules, the trivial one and a module of
dimension `2` with endomorphism ring `𝔽₄`, and its Cartan matrix is `[[2,2],[1,3]]`.

If `k` is the residue field of a complete discrete valuation ring `O`, and both `k` and a field `K`
over `O` in which `|G|` is invertible split `G`, then
`TauCeti.cartanMatrix_eq_transpose_mul_decompositionMatrix` gives `C = Dᵀ D` for the decomposition
matrix `D`.

## Main results

* `TauCeti.posDef_finrank_linearMap_of_isProjectiveCover`: the matrix of the
  `dim_k Hom(P i, P j)` is positive definite.
* `TauCeti.posDef_diagonal_finrank_end_mul_cartanMatrix`: so is `diagonal (dim_k End(S i)) * C`.
* `TauCeti.isSymm_cartanMatrix`, `TauCeti.posDef_cartanMatrix`: the Cartan matrix is symmetric and
  positive definite if `End(S i) = k` for every `i`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.5.4 and Corollary 9.5.6.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct Matrix ModuleCat.Algebra

universe u v

namespace TauCeti

section Cartan

variable {k G : Type u} [Field k] [Group G] [Finite G] {I : Type v}
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
variable (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)
variable {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))

section Hom

variable [Finite I]

include hSnoniso hSexhaustive hf in
/-- **The matrix of the dimensions of `Hom` between the indecomposable projective modules is
positive definite.** Let `(P i)` be the indecomposable projective modules over `k[G]`, for any field
`k` and finite group `G`, given as the projective covers of the simple modules `(S i)`, each once up
to isomorphism. Then the matrix
with entries `dim_k Hom(P i, P j)` is positive definite. -/
theorem posDef_finrank_linearMap_of_isProjectiveCover :
    (Matrix.of fun i j ↦ (Module.finrank k ((P i).obj →ₗ[k[G]] (P j).obj) : ℤ)).PosDef := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (ConjClasses G)
  have : IsArtinianRing k[G] := .of_finite k _
  have hind (i : I) : IsIndecomposableModule k[G] (P i).obj := (hf i).isIndecomposableModule
  have hPnoniso := pairwise_isEmpty_linearEquiv_of_isProjectiveCover hSnoniso hSexhaustive hf
  have hPexhaustive :=
    isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover hSnoniso hSexhaustive hf
  have hP (i : I) := finiteProjectiveModules_iff.mp (P i).property
  have (i : I) : Module.Finite k[G] (P i).obj := (hP i).1
  have (i : I) : Module.Projective k[G] (P i).obj := (hP i).2
  obtain ⟨M, hM⟩ := exists_finrank_linearMap_eq_sum_mul_of_projective (k := k) (G := G)
    fun i ↦ ((P i).obj : Type u)
  let N : Matrix (ConjClasses G) I ℤ := M.map (↑)
  have hN : Matrix.of (fun i j ↦ (Module.finrank k ((P i).obj →ₗ[k[G]] (P j).obj) : ℤ)) =
      Nᵀ * N := by
    ext i j
    simp [N, hM, Matrix.mul_apply]
  -- The determinant is the Cartan determinant times the product of the `dim_k End(S i)`.
  have hdet : (Nᵀ * N).det ≠ 0 := by
    rw [← hN, ← diagonal_finrank_end_mul_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive k hf, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      (det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)
    have : Module.Finite k (S i) := .trans k[G] (S i)
    exact Nat.cast_ne_zero.mpr (finrank_end_pos (k := k) (A := k[G]) (S := S i)).ne'
  rw [hN, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine .conjTranspose_mul_self N fun x y hxy ↦ sub_eq_zero.mp ?_
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero.mpr hxy, Matrix.mulVec_zero]

end Hom

variable [Fintype I]

include hf in
/-- **The Cartan matrix becomes positive definite after scaling its rows.** For any field `k` and
finite group `G`, multiplying row `i` of the Cartan matrix of `k[G]` by `dim_k End(S i)` gives a
symmetric positive definite matrix. Here `P i` is a projective cover of `S i`. -/
theorem posDef_diagonal_finrank_end_mul_cartanMatrix [DecidableEq I] :
    (Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) *
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).PosDef := by
  rw [diagonal_finrank_end_mul_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
    k hf]
  exact posDef_finrank_linearMap_of_isProjectiveCover P S hSnoniso hSexhaustive hf

variable (hend : ∀ i, Module.finrank k (Module.End k[G] (S i)) = 1)

include hf hend in
/-- **The Cartan matrix of a finite group algebra is positive definite** (Webb, Corollary 9.5.6).
Let `k` be a field and `G` a finite group, and suppose that every simple `k[G]`-module has
endomorphism ring `k`, for instance that `k` is algebraically closed. Then the Cartan matrix of
`k[G]` is positive definite. Here `P i` is a projective cover of `S i`. -/
theorem posDef_cartanMatrix :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).PosDef := by
  rw [cartanMatrix_eq_finrank_linearMap P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive k hf
    hend]
  exact posDef_finrank_linearMap_of_isProjectiveCover P S hSnoniso hSexhaustive hf

include hf hend in
/-- **The Cartan matrix of a finite group algebra is symmetric** (Webb, Corollary 9.5.6), if every
simple `k[G]`-module has endomorphism ring `k`: the multiplicity of `S i` in `P j` equals that of
`S j` in `P i`. -/
theorem isSymm_cartanMatrix :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf
    hend).isHermitian

end Cartan

end TauCeti
