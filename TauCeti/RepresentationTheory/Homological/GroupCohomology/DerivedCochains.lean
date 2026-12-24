/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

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
    NatIso.ofComponents (fun A ↦
      (_root_.groupCohomology.inhomogeneousCochains A).extendHomologyIso embeddingUpNat rfl)
      fun φ ↦ HomologicalComplex.extendHomologyIso_hom_naturality
        (_root_.groupCohomology.cochainsMap (MonoidHom.id G) φ) embeddingUpNat rfl

end TauCeti.groupCohomology
