/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
import Mathlib.Algebra.Category.ModuleCat.Simple
import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# The indecomposable projective modules are the projective covers of the simple modules

Let `R` be a ring, `(S i)` a family of simple `R`-modules containing each simple module exactly once
up to isomorphism, and `P i` a finitely generated projective cover of `S i`. Then the family `(P i)`
contains each indecomposable finitely generated projective module exactly once up to isomorphism. So
the hypotheses on the two families in the definition of the Cartan matrix (`TauCeti.cartanMatrix`)
reduce to the ones on the simple modules.

That the `P i` are pairwise nonisomorphic only needs that the `S i` are, and that they exhaust the
indecomposable projective modules only needs that the `S i` exhaust the simple modules. For a family
satisfying both, `TauCeti.LabelledCovers` packages the modules and the covers.

## Main results

* `TauCeti.pairwise_isEmpty_linearEquiv_of_isProjectiveCover`: the `P i` are pairwise
  nonisomorphic. They are indecomposable by `TauCeti.IsProjectiveCover.isIndecomposableModule`.
* `TauCeti.isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover`: every indecomposable
  finitely generated projective module is isomorphic to one of them.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter I.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

variable {R : Type u} [Ring R] {I : Type v}
  {P : I → (finiteProjectiveModules R).FullSubcategory}
  {S : I → FGModuleCat.{u} R} [∀ i, IsSimpleModule R (S i)]
  {f : ∀ i, (P i).obj →ₗ[R] S i}

/-- **Projective covers of nonisomorphic simple modules are not isomorphic**: if the simple modules
`S i` are pairwise nonisomorphic, then so are their projective covers. This holds over every ring.
-/
theorem pairwise_isEmpty_linearEquiv_of_isProjectiveCover
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
    (hf : ∀ i, IsProjectiveCover (f i)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj) := by
  refine fun i j hij ↦ ⟨fun e ↦ ?_⟩
  have := IsSimpleModule.nontrivial R (S j)
  have hne : f j ∘ₗ e.toLinearMap ≠ 0 :=
    LinearMap.ne_zero_of_surjective ((hf j).surjective.comp e.surjective)
  obtain ⟨a⟩ := (IsProjectiveCover.isEssentialEpi (π := ModuleCat.ofHom (f i))
    (hf i)).nonempty_iso_iff_exists_ne_zero (ModuleCat.of R (S j)) |>.mpr
      ⟨ModuleCat.ofHom (f j ∘ₗ e.toLinearMap),
        fun h ↦ hne (by simpa using congrArg ModuleCat.Hom.hom h)⟩
  exact (hSnoniso hij).false a.toLinearEquiv

/-- **Every indecomposable projective module is the projective cover of a simple module.** If every
simple `R`-module is isomorphic to some `S i`, then every indecomposable finitely generated
projective module is isomorphic to the projective cover of some `S i`. Repetitions among the `S i`
are allowed. This holds over every ring. -/
theorem isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
    (hSexhaustive : IsExhaustiveSimpleFamily S) (hf : ∀ i, IsProjectiveCover (f i)) :
    IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp X.property
  have := hX.nontrivial
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule R X.obj)
  obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive (FGModuleCat.of R (X.obj ⧸ N))
    (isSimpleModule_iff_isCoatom.mpr hN)
  have := IsSimpleModule.nontrivial R (S i)
  exact ⟨i, (hf i).nonempty_linearEquiv_of_surjective hX (g := e.toLinearMap ∘ₗ N.mkQ)
    (e.surjective.comp N.mkQ_surjective)⟩

end TauCeti
