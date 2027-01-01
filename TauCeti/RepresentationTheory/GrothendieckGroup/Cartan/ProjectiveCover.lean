/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers

/-!
# The indecomposable projective modules are the projective covers of the simple modules

Let `R` be a ring, `(S i)` a family of simple `R`-modules containing each simple module exactly once
up to isomorphism, and `P i` a finitely generated projective cover of `S i`. Then the family `(P i)`
contains each indecomposable finitely generated projective module exactly once up to isomorphism. So
the hypotheses on the two families in the definition of the Cartan matrix (`TauCeti.cartanMatrix`)
reduce to the ones on the simple modules.

Such families are an instance of `TauCeti.LabelledCovers`, and the two statements are translations
of `TauCeti.LabelledCovers.nonempty_iso_projective_iff` and
`TauCeti.LabelledCovers.existsUnique_nonempty_iso_projective_iff`.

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

/-- The family of simple modules `S i` with the projective covers `P i`, as a
`TauCeti.LabelledCovers`. -/
private def labelledCovers (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (hf : ∀ i, IsProjectiveCover (f i)) :
    LabelledCovers.{u, u} R I where
  L i := ModuleCat.of R (S i)
  P i := (P i).obj
  simple _ := inferInstance
  complete M _ := by
    obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive (FGModuleCat.of R M)
      (inferInstanceAs (IsSimpleModule R M))
    exact ⟨i, ⟨e.toModuleIso⟩⟩
  distinct i j := fun ⟨e⟩ ↦ by_contra fun hij ↦ (hSnoniso hij).false e.toLinearEquiv
  projection i := ModuleCat.ofHom (f i)
  cover i := hf i

/-- **Projective covers of nonisomorphic simple modules are not isomorphic**: if the family `(S i)`
contains every simple `R`-module exactly once up to isomorphism, then the projective covers of the
`S i` are pairwise nonisomorphic. This holds over every ring. -/
theorem pairwise_isEmpty_linearEquiv_of_isProjectiveCover
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (hf : ∀ i, IsProjectiveCover (f i)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj) :=
  fun i j hij ↦ ⟨fun e ↦ hij <|
    ((labelledCovers hSnoniso hSexhaustive hf).nonempty_iso_projective_iff i j).mp
      ⟨e.toModuleIso⟩⟩

/-- **Every indecomposable projective module is the projective cover of a simple module.** If the
family `(S i)` contains every simple `R`-module exactly once up to isomorphism, then the family of
the projective covers of the `S i` contains every indecomposable finitely generated projective
module. This holds over every ring. -/
theorem isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (hf : ∀ i, IsProjectiveCover (f i)) :
    IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  obtain ⟨hfin, hproj⟩ := finiteProjectiveModules_iff.mp X.property
  obtain ⟨i, ⟨e⟩, -⟩ := ((labelledCovers hSnoniso hSexhaustive
    hf).existsUnique_nonempty_iso_projective_iff X.obj).mpr ⟨hfin, hproj, hX⟩
  exact ⟨i, ⟨e.toLinearEquiv⟩⟩

end TauCeti
