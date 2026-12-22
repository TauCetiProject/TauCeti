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

The Hom description provides a way to compute Cartan entries without choosing
composition series, while retaining the division-algebra correction over fields that
do not split the simple modules.

For an arbitrary finitely generated `M` and projective `Q`, the dimension of `Hom_A(Q, M)` is the
sum of the dimensions of the `Hom_A(Q, S i)` weighted by the multiplicities `[M : S i]`
(`TauCeti.finrank_linearMap_eq_sum_jordanHolderMultiplicity_mul`).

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

omit [IsArtinianRing A] [Fintype I] [Module.Finite k A] in
/-- The dimension of `Hom_A(Q, M)` does not depend on the `k`-module structure chosen on `M`
compatibly with the action of the `k`-algebra `A`. -/
private theorem finrank_linearMap_congr_module {Q M : Type*} [AddCommGroup Q] [Module A Q]
    [AddCommGroup M] [Module A M] (i₁ i₂ : Module k M)
    (h₁ : @IsScalarTower k A M _ _ i₁.toSMul) (h₂ : @IsScalarTower k A M _ _ i₂.toSMul) :
    (letI := i₁; Module.finrank k (Q →ₗ[A] M)) = (letI := i₂; Module.finrank k (Q →ₗ[A] M)) := by
  obtain rfl : i₁ = i₂ := Module.ext <| by
    ext c m
    exact (@algebraMap_smul k _ A _ _ M _ _ i₁ h₁ c m).symm.trans
      (@algebraMap_smul k _ A _ _ M _ _ i₂ h₂ c m)
  rfl

include hSnoniso hSexhaustive in
/-- **Expansion of projective Hom dimensions over the simples.** For a finitely generated
projective `A`-module `Q` and a finitely generated `A`-module `M`,
`dim_k Hom_A(Q, M) = ∑ i, [M : S i] · dim_k Hom_A(Q, S i)`, the sum over a complete finite family
of simple modules. -/
theorem finrank_linearMap_eq_sum_jordanHolderMultiplicity_mul (Q M : Type u) [AddCommGroup Q]
    [Module A Q] [Module.Finite A Q] [Module.Projective A Q] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module k M] [IsScalarTower k A M] [∀ i, Module k (S i)]
    [∀ i, IsScalarTower k A (S i)] :
    Module.finrank k (Q →ₗ[A] M) =
      ∑ i, jordanHolderMultiplicity A M (S i) * Module.finrank k (Q →ₗ[A] S i) := by
  let Q' : (finiteProjectiveModules A).FullSubcategory :=
    ⟨ModuleCat.of A Q, finiteProjectiveModules_iff.mpr ⟨‹_›, ‹_›⟩⟩
  have h := congrArg (projectiveExtEuler k A (ExactK0.of Q'))
    ((simpleClassBasis S hSnoniso hSexhaustive).sum_repr (ExactK0.of (FGModuleCat.of A M)))
  simp only [map_sum, map_zsmul, simpleClassBasis_repr_apply, simpleClassBasis_apply,
    projectiveExtEuler_of_of, jordanHolderCoordinate_of, smul_eq_mul] at h
  refine Nat.cast_injective (R := ℤ) ?_
  push_cast
  exact ((congrArg _ (finrank_linearMap_congr_module k _ _ inferInstance
      (ModuleCat.isScalarTower_of_algebra_moduleCat (ModuleCat.of A M)))).trans h.symm).trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg _
      (finrank_linearMap_congr_module k _ _
        (ModuleCat.isScalarTower_of_algebra_moduleCat (S i).obj) inferInstance)))

end TauCeti
