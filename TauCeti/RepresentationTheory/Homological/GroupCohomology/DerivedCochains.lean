/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic

/-!
# Derived group cohomology

For a representation `A` of a group `G` over a commutative ring `k`, the derived cohomology
`RΓ(G, A)` is the object of the derived category of `k`-modules represented by the complex of
inhomogeneous cochains. This file defines the functor `A ↦ RΓ(G, A)`
(`TauCeti.groupCohomology.derivedCochainsFunctor`) and identifies its cohomology in degree `n` with
the group cohomology `Hⁿ(G, A)`, naturally in `A`
(`TauCeti.groupCohomology.derivedCochainsHomologyNatIso`).
-/

public section

noncomputable section

universe u w

open CategoryTheory DerivedCategory ComplexShape

namespace TauCeti.groupCohomology

variable (k G : Type u) [CommRing k] [Group G] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- The derived cohomology `RΓ(G, A)` of a representation `A`, as a functor to the derived category
of `k`-modules: the class of the complex of inhomogeneous cochains, extended by zero to a complex
indexed by `ℤ`. -/
abbrev derivedCochainsFunctor : Rep.{u} k G ⥤ DerivedCategory (ModuleCat.{u} k) :=
  _root_.groupCohomology.cochainsFunctor k G ⋙ embeddingUpNat.extendFunctor _ ⋙ Q

/-- The cohomology of `RΓ(G, A)` in degree `n` is the group cohomology `Hⁿ(G, A)`, naturally in
`A`. -/
def derivedCochainsHomologyNatIso (n : ℕ) :
    derivedCochainsFunctor k G ⋙ homologyFunctor (ModuleCat.{u} k) (n : ℤ) ≅
      _root_.groupCohomology.functor k G n :=
  Functor.isoWhiskerLeft
      (_root_.groupCohomology.cochainsFunctor k G ⋙ embeddingUpNat.extendFunctor _)
      (homologyFunctorFactors (ModuleCat.{u} k) (n : ℤ)) ≪≫
    Functor.isoWhiskerLeft (_root_.groupCohomology.cochainsFunctor k G)
      (embeddingUpNat.extendFunctorCompHomologyFunctorIso (ModuleCat.{u} k) rfl)

/-- The identification of the cohomology of `RΓ(G, A)` with `Hⁿ(G, A)` is the identification of the
cohomology of an object of the derived category represented by a complex with the cohomology of that
complex, followed by the comparison of the cohomology of the extension by zero with the cohomology
of the inhomogeneous cochains. -/
@[simp]
theorem derivedCochainsHomologyNatIso_hom_app (n : ℕ) (A : Rep.{u} k G) :
    (derivedCochainsHomologyNatIso k G n).hom.app A =
      (homologyFunctorFactors (ModuleCat.{u} k) (n : ℤ)).hom.app
          ((_root_.groupCohomology.inhomogeneousCochains A).extend embeddingUpNat) ≫
        ((_root_.groupCohomology.inhomogeneousCochains A).extendHomologyIso
          embeddingUpNat rfl).hom :=
  -- The components of the whiskered isomorphisms are those of the two factors by definition.
  congrArg (_ ≫ ·) (embeddingUpNat.extendFunctorCompHomologyFunctorIso_hom_app _ _ _)

end TauCeti.groupCohomology
