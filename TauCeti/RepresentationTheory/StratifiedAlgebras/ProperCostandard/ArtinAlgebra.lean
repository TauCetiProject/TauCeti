/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.ArtinAlgebra
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic

/-!
# Finite length of proper costandards over Artin algebras

A finite essential submodule in the ambient module suffices, independently of
the maps used to define the proper costandard.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

/-- A proper costandard inside an essential extension of a finite module
over an Artin algebra has finite length. -/
theorem isFiniteLength_properCostandard (R : Type*) [CommRing R] [IsArtinianRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] {I : Type w} [LT I]
    {L E : I → ModuleCat.{v} A} (ι : ∀ i, L i ⟶ E i) (j : I)
    {p : Submodule A (E j)} [Module.Finite A p] (hp : IsEssential p) :
    IsFiniteLength A (properCostandard ι j) :=
  (hp.isFiniteLength_of_finite R).of_injective
    ((ModuleCat.mono_iff_injective (properCostandardι ι j)).mp inferInstance)

variable (R : Type*) [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] {I : Type w} [LT I]
  {L E : I → ModuleCat.{v} A} (ι : ∀ i, L i ⟶ E i) (j : I) [Module.Finite A (L j)]

include R in
/-- Over an Artin algebra, a proper costandard in an essential extension of a
finitely generated module is Noetherian. -/
theorem isNoetherian_properCostandard (h : IsEssentialMono (ι j)) :
    IsNoetherian A (properCostandard ι j) :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_properCostandard R ι j ((ModuleCat.isEssentialMono_iff _).mp h).2)).1

include R in
/-- Over an Artin algebra, a proper costandard in an essential extension of a
finitely generated module is Artinian. -/
theorem isArtinian_properCostandard (h : IsEssentialMono (ι j)) :
    IsArtinian A (properCostandard ι j) :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_properCostandard R ι j ((ModuleCat.isEssentialMono_iff _).mp h).2)).2

end TauCeti.StratifiedAlgebras
