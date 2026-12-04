/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.ExtEulerMatrix

/-!
# The Cartan and Ext-Euler matrices of a semisimple ring

Let `A` be a semisimple ring, with finite exhaustive families of pairwise nonisomorphic
indecomposable finitely generated projective modules `P i` and simple modules `S i`. Every
`A`-module is semisimple, so each `P i` is itself simple, and every simple module is projective.

* If each `P i` surjects onto `S i`, then `P i ≅ S i`, so the composition multiplicity
  `[P j : S i]` is the Kronecker delta: the Cartan matrix `C` is the identity.
* If `A` is an algebra over a field `k`, each `S i` is its own projective cover. Hence the
  Ext-Euler characteristic `χ(S i, S j)` is the Hom dimension `dim_k Hom_A(S i, S j)`, which is
  `dim_k End_A(S i)` on the diagonal and `0` off it by Schur's lemma: the Ext-Euler matrix `E` is
  `diagonal (fun i ↦ dim_k End_A(S i))`.

Both general identities of `TauCeti.RepresentationTheory.GrothendieckGroup.ExtEulerMatrix` thus
become visible on the nose over a semisimple ring: `Cᵀ * E = diagonal (fun i ↦ dim_k End_A(S i))`
with `C = 1`, and this is `1` only when every simple module is absolutely simple. Over a field
that does not split the simple modules, the Ext-Euler matrix records the dimensions of the
division algebras `End_A(S i)` rather than the integral multiplicity pairing.

## Main results

* `TauCeti.cartanMatrix_eq_one_of_isSemisimpleRing`: the Cartan matrix of a semisimple ring is
  the identity when the families are indexed compatibly, i.e. each `P i` surjects onto `S i`.
* `TauCeti.extEulerMatrix_eq_diagonal_of_isSemisimpleRing`: the Ext-Euler matrix of the simple
  modules of a semisimple algebra is `diagonal (fun i ↦ dim_k End_A(S i))`.

## References

* Peter Webb, *A Course in Finite Group Representation Theory*, Chapter 7, Section 7.4, for the
  factor `dim_k End_A(S)` over a general field.
* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3, for the Cartan matrix and the Euler form.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped ModuleCat

universe u v

variable {A : Type u} [Ring A] [IsSemisimpleRing A] {I : Type v} [Fintype I] [DecidableEq I]
variable (P : I → (finiteProjectiveModules A).FullSubcategory)
variable (S : I → FGModuleCat.{u} A) [hS : ∀ i, IsSimpleModule A (S i)]
variable (hind : ∀ i, IsIndecomposableModule A (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↑(P i).obj ≃ₗ[A] ↑(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)

/-- **The Cartan matrix of a semisimple ring is the identity when `P i ↠ S i` for each `i`.** If
each indecomposable projective `P i` surjects onto the simple module `S i`, then `P i`, being
simple, is isomorphic to `S i`, so the composition multiplicity `[P j : S i]` is `1` when `i = j`
and `0` otherwise. Without this compatible indexing the Cartan matrix is only a permutation
matrix. -/
theorem cartanMatrix_eq_one_of_isSemisimpleRing {f : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hf : ∀ i, Function.Surjective (f i)) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = 1 := by
  ext i j
  have : IsSimpleModule A (P j).obj := (hind j).isSimpleModule
  have : IsSimpleModule A (S j).obj := hS j
  -- `f j` is a nonzero map between simple modules, hence an isomorphism `P j ≃ S j`.
  have hne : f j ≠ 0 :=
    have := IsSimpleModule.nontrivial A (S j).obj
    LinearMap.ne_zero_of_surjective (hf j)
  let e := LinearEquiv.ofBijective (f j) (LinearMap.bijective_of_ne_zero hne)
  rw [cartanMatrix_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact_mod_cast jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ e
  · have : IsEmpty ((P j).obj ≃ₗ[A] (S i).obj) := ⟨fun e' ↦ (hSnoniso hij).false (e'.symm.trans e)⟩
    exact_mod_cast jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ this

omit [Fintype I] in
/-- **The Ext-Euler matrix of a semisimple algebra is diagonal.** Over a semisimple algebra `A`
over a field `k`, every simple module is projective, so `χ(S i, S j)` is the Hom dimension
`dim_k Hom_A(S i, S j)`; by Schur's lemma this is `dim_k End_A(S i)` when `i = j` and `0`
otherwise. Over a field that does not split `S i`, the diagonal entry exceeds the multiplicity
`[S i : S i] = 1`. -/
theorem extEulerMatrix_eq_diagonal_of_isSemisimpleRing {k : Type*} [Field k] [Algebra k A]
    (hadm : IsEulerAdmissibleOn.{u} k (ModuleCat.isFG A) (ModuleCat.isFG A)) :
    extEulerMatrix (ModuleCat.isFG A) (ModuleCat.isFG A)
        (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A) hadm
        ((simpleClassBasis S hSnoniso hSexhaustive).map
          (finiteModulesExactK0Equiv A).toIntLinearEquiv)
        ((simpleClassBasis S hSnoniso hSexhaustive).map
          (finiteModulesExactK0Equiv A).toIntLinearEquiv) =
      Matrix.diagonal fun i ↦ (Module.finrank k (Module.End A (S i).obj) : ℤ) := by
  ext i j
  rw [extEulerMatrix_of_of (X := S i) (Y := S j) (hi := by simp) (hj := by simp),
    Matrix.diagonal_apply]
  have : IsSimpleModule A (S i).obj := hS i
  have : IsSimpleModule A (S j).obj := hS j
  have : Module.Projective A (S i).obj := Module.projective_of_isSemisimpleRing A _
  -- Each simple module is its own projective cover along the identity.
  have hcover := isProjectiveCover_id (R := A) (M := (S i).obj)
  split_ifs with hij
  · subst hij
    exact hcover.extEuler_eq_finrank_end (LinearEquiv.refl A _) _
  · exact hcover.extEuler_eq_zero (hSnoniso (Ne.symm hij)) _

end TauCeti
