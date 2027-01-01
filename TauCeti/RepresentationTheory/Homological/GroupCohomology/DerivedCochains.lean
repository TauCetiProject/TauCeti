/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Derived group cohomology

For a representation `A` of a group `G` over a commutative ring `k`, the derived cohomology
`RΓ(G, A)` is the object of the derived category of `k`-modules represented by the complex of
inhomogeneous cochains. This file defines the functor `A ↦ RΓ(G, A)`
(`TauCeti.groupCohomology.derivedCochainsFunctor`) and identifies its cohomology in degree `n` with
the group cohomology `Hⁿ(G, A)`, naturally in `A`
(`TauCeti.groupCohomology.derivedCochainsHomologyNatIso`).

Let `S` be a normal subgroup of `G`. Inflation is a natural map `RΓ(G ⧸ S, A^S) → RΓ(G, A)`
(`TauCeti.groupCohomology.derivedInflation`). It is an isomorphism for each `A` with `Hⁱ(S, A) = 0`
for all `i > 0` (`TauCeti.groupCohomology.isIso_derivedInflation_app`), and so for all `A` if the
order of `S` is invertible in `k` (`TauCeti.groupCohomology.derivedInflationIso`).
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

section Inflation

variable {G} (S : Subgroup G) [S.Normal]

/-- Inflation `RΓ(G ⧸ S, A^S) → RΓ(G, A)` on derived cohomology, natural in `A`. The invariants
`A^S` are the underived ones. -/
def derivedInflation :
    Rep.quotientToInvariantsFunctor k S ⋙ derivedCochainsFunctor k (G ⧸ S) ⟶
      derivedCochainsFunctor k G :=
  Functor.whiskerRight (cochainsInfNatTrans k S) (embeddingUpNat.extendFunctor _ ⋙ Q)

@[simp]
theorem derivedInflation_app (A : Rep.{u} k G) :
    (derivedInflation k S).app A =
      Q.map (HomologicalComplex.extendMap ((cochainsInfNatTrans k S).app A) embeddingUpNat) :=
  (rfl)

variable {k S} in
/-- **Inflation is an isomorphism `RΓ(G ⧸ S, A^S) ≅ RΓ(G, A)`** for each representation `A` with
`Hⁱ(S, A) = 0` for all `i > 0`. -/
theorem isIso_derivedInflation_app (A : Rep.{u} k G)
    (hA : ∀ i, Limits.IsZero (groupCohomology (Rep.res S.subtype A) (i + 1))) :
    IsIso ((derivedInflation k S).app A) := by
  have := quasiIso_cochainsInfNatTrans_app A hA
  have h : IsIso (Q.map (HomologicalComplex.extendMap ((cochainsInfNatTrans k S).app A)
      embeddingUpNat)) := by
    rw [isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]
    infer_instance
  -- The component of the whiskered transformation is this map by definition.
  exact h

variable {k S} in
/-- **Inflation is an isomorphism `RΓ(G ⧸ S, A^S) ≅ RΓ(G, A)`** if the order of the normal subgroup
`S` is invertible in `k`. -/
theorem isIso_derivedInflation (hS : IsUnit (Nat.card S : k)) : IsIso (derivedInflation k S) :=
  have (A : Rep.{u} k G) : IsIso ((derivedInflation k S).app A) :=
    isIso_derivedInflation_app A fun i ↦
      have := _root_.groupCohomology.subsingleton_of_isUnit_natCard (Rep.res S.subtype A) hS i
      ModuleCat.isZero_of_subsingleton _
  NatIso.isIso_of_isIso_app _

variable {k S} in
/-- The isomorphism `RΓ(G ⧸ S, A^S) ≅ RΓ(G, A)` given by inflation, natural in `A`, for a normal
subgroup `S` whose order is invertible in `k`. -/
def derivedInflationIso (hS : IsUnit (Nat.card S : k)) :
    Rep.quotientToInvariantsFunctor k S ⋙ derivedCochainsFunctor k (G ⧸ S) ≅
      derivedCochainsFunctor k G :=
  have := isIso_derivedInflation.{u, w} hS
  asIso (derivedInflation k S)

@[simp]
theorem derivedInflationIso_hom (hS : IsUnit (Nat.card S : k)) :
    (derivedInflationIso.{u, w} hS).hom = derivedInflation k S :=
  (rfl)

/-- On cohomology, `derivedInflation` is the inflation map `Hⁿ(G ⧸ S, A^S) → Hⁿ(G, A)`. -/
@[reassoc]
theorem homologyMap_derivedInflation_app (n : ℕ) (A : Rep.{u} k G) :
    (homologyFunctor (ModuleCat.{u} k) (n : ℤ)).map ((derivedInflation k S).app A) ≫
        (derivedCochainsHomologyNatIso k G n).hom.app A =
      (derivedCochainsHomologyNatIso k (G ⧸ S) n).hom.app (A.quotientToInvariants S) ≫
        (_root_.groupCohomology.infNatTrans k S n).app A := by
  rw [derivedCochainsHomologyNatIso_hom_app, derivedCochainsHomologyNatIso_hom_app,
    derivedInflation_app]
  have h₁ := (homologyFunctorFactors (ModuleCat.{u} k) (n : ℤ)).hom.naturality
    (HomologicalComplex.extendMap ((cochainsInfNatTrans k S).app A) embeddingUpNat)
  have h₂ := HomologicalComplex.extendHomologyIso_hom_naturality ((cochainsInfNatTrans k S).app A)
    embeddingUpNat (rfl : embeddingUpNat.f n = n)
  rw [homologyMap_cochainsInfNatTrans_app] at h₂
  -- The goal is the composite square, since `Q ⋙ homologyFunctor` applies `homologyFunctor` to the
  -- value of `Q` by definition.
  exact ((CommSq.mk h₁).vert_comp (CommSq.mk h₂)).w

end Inflation

end TauCeti.groupCohomology
