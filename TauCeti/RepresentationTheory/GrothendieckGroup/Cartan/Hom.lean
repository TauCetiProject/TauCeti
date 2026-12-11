/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.EulerDuality

/-!
# Cartan matrices and dimensions of projective Hom spaces

For projective covers `P i → S i` of a complete family of simple modules of a
finite-dimensional algebra, put `D i = dim_k End_A(S i)`. The matrix `H` with entries
`H i j = dim_k Hom_A(P i, P j)` satisfies `H = diagonal D * C`, where `C` is
`TauCeti.cartanMatrix`. Thus the division-algebra dimension scales the row indexed by
the source of Hom. In particular, `H = C` when all the simples are absolutely simple.

The column convention `C i j = [P j : S i]` and the row convention
`Cᵀ i j = [P i : S j]` are stated explicitly. The Hom description provides a way to
compute Cartan entries without choosing composition series, while retaining the
division-algebra correction over fields that do not split the simple modules.

## References

* Peter Webb, *A Course in Finite Group Representation Theory*, Section 7.4,
  Proposition 7.4.1, for the projective-cover multiplicity formula over arbitrary fields.
* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation
  Theory of Associative Algebras I*, Chapter III, Section 3, for Cartan matrices.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped ModuleCat.Algebra Matrix

universe u v

variable {A : Type u} [Ring A] [IsArtinianRing A] {I : Type v} [Fintype I]
variable (P : I → (finiteProjectiveModules A).FullSubcategory)
variable (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
variable (hind : ∀ i, IsIndecomposableModule A (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)

/-- Transposing the column Cartan matrix gives the row convention: its `(i,j)` entry
is the multiplicity of `S j` in `P i`. This identity needs only an Artinian ring. -/
theorem cartanMatrix_transpose_eq_multiplicity :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)ᵀ =
      Matrix.of fun i j ↦ (jordanHolderMultiplicity A
        (⟨(P i).obj, (ModuleCat.isFG_iff (P i).obj).mpr
          (finiteProjectiveModules_iff.mp (P i).property).1⟩ : FGModuleCat.{u} A)
        (S j) : ℤ) := by
  ext i j
  exact cartanMatrix_apply P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive j i

variable (k : Type*) [Field k] [Algebra k A] [Module.Finite k A]
variable {f : ∀ i, (P i).obj →ₗ[A] S i} (hf : ∀ i, IsProjectiveCover (f i))

include hf in
/-- The dimension of `Hom_A(P i, P j)` is the `(i,j)` Cartan entry times the dimension
of the division algebra `End_A(S i)`. The correction is attached to the source index. -/
theorem finrank_linearMap_projective_eq_cartanMatrix_mul (i j : I) :
    (Module.finrank k ((P i).obj →ₗ[A] (P j).obj) : ℤ) =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j *
        (Module.finrank k (Module.End A (S i)) : ℤ) := by
  have h := projectiveExtEuler_of_left_eq_projectiveSimplePairing_mul
    (k := k) P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf i
    (cartanMap A (ExactK0.of (P j)))
  rw [← cartanMatrix_apply_eq_projectiveSimplePairing, cartanMap_of,
    projectiveExtEuler_of_of] at h
  exact h

include hf in
/-- Over an arbitrary field, the matrix of projective Hom dimensions is the Cartan matrix
with row `i` multiplied by `dim_k End_A(S i)`. No Ext-vanishing hypothesis is needed. -/
theorem diagonal_finrank_end_mul_cartanMatrix [DecidableEq I] :
    Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End A (S i)) : ℤ)) *
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
      Matrix.of fun i j ↦ (Module.finrank k ((P i).obj →ₗ[A] (P j).obj) : ℤ) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.of_apply,
    finrank_linearMap_projective_eq_cartanMatrix_mul P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive k hf]
  exact mul_comm _ _

include hf in
/-- For absolutely simple simples, the column Cartan matrix itself is the matrix of
projective Hom dimensions, with source projectives indexing rows. -/
theorem cartanMatrix_eq_finrank_linearMap
    (hend : ∀ i, Module.finrank k (Module.End A (S i)) = 1) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
      Matrix.of fun i j ↦ (Module.finrank k ((P i).obj →ₗ[A] (P j).obj) : ℤ) := by
  ext i j
  simp only [Matrix.of_apply,
    finrank_linearMap_projective_eq_cartanMatrix_mul P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive k hf, hend, Nat.cast_one, mul_one]

end TauCeti
