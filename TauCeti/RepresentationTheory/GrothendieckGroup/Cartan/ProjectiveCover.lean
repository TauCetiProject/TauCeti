/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.Algebra.Module.ProjectiveCover.Simple

/-!
# The indecomposable projective modules are the projective covers of the simple modules

Let `R` be an Artinian ring, `(S i)` a family of simple `R`-modules containing each simple module
exactly once up to isomorphism, and `P i` a finitely generated projective cover of `S i`. Then the
family `(P i)` contains each indecomposable finitely generated projective module exactly once up to
isomorphism. So the hypotheses on the two families in the definition of the Cartan matrix
(`TauCeti.cartanMatrix`) reduce to the ones on the simple modules.

## Main results

* `TauCeti.pairwise_isEmpty_linearEquiv_of_isProjectiveCover`: the `P i` are pairwise
  nonisomorphic, over any ring. They are indecomposable by
  `TauCeti.IsProjectiveCover.isIndecomposableModule`.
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

/-- **Projective covers of nonisomorphic simple modules are not isomorphic**, as a projective cover
of a simple module determines that module as its top. This holds over every ring. -/
theorem pairwise_isEmpty_linearEquiv_of_isProjectiveCover
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
    (hf : ∀ i, IsProjectiveCover (f i)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj) := by
  refine fun i j hij ↦ ⟨fun e ↦ (hSnoniso hij).false ?_⟩
  have := IsSimpleModule.nontrivial R (S i)
  have := IsSimpleModule.nontrivial R (S j)
  have hg : IsProjectiveCover (f j ∘ₗ e.toLinearMap) := (hf j).comp_linearEquiv e
  have hne {T : Type u} [AddCommGroup T] [Module R T] [Nontrivial T] {g : (P i).obj →ₗ[R] T}
      (hg : Function.Surjective g) : LinearMap.ker g ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    rintro rfl
    obtain ⟨y, hy⟩ := exists_ne (0 : T)
    obtain ⟨x, rfl⟩ := hg y
    exact hy (LinearMap.zero_apply x)
  -- Each of the two kernels is a proper submodule, so it is contained in the other one.
  have hker : LinearMap.ker (f i) = LinearMap.ker (f j ∘ₗ e.toLinearMap) :=
    (hg.le_ker_of_ne_top (hne (hf i).surjective)).antisymm
      ((hf i).le_ker_of_ne_top (hne hg.surjective))
  exact ((f i).quotKerEquivOfSurjective (hf i).surjective).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective _ hg.surjective))

/-- **Every indecomposable projective module is the projective cover of a simple module.** If the
family `(S i)` contains every simple `R`-module up to isomorphism, then the family of the projective
covers of the `S i` contains every indecomposable finitely generated projective module. -/
theorem isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover [IsArtinianRing R]
    (hSexhaustive : IsExhaustiveSimpleFamily S) (hf : ∀ i, IsProjectiveCover (f i)) :
    IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  have := (finiteProjectiveModules_iff.mp X.property).1
  have := (finiteProjectiveModules_iff.mp X.property).2
  have := isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hX
  obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of R (X.obj ⧸ Ring.jacobson R • (⊤ : Submodule R X.obj))) this
  have := IsSimpleModule.nontrivial R (S i)
  obtain ⟨g, -⟩ := (hX.isProjectiveCover_of_surjective (S i)
    (e.toLinearMap ∘ₗ Submodule.mkQ _)
    (e.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv (hf i)
  exact ⟨i, ⟨g⟩⟩

end TauCeti
