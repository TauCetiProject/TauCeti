/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.ArtinAlgebra
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Basic

/-!
# Finite length of costandards over Artin algebras

Only the essential submodule at the given label needs to be finitely generated.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w t

variable (R : Type u) [CommRing R] [IsArtinianRing R] {A : Type v} [Ring A] [Algebra R A]
  [Module.Finite R A]

include R in
/-- Over an Artin algebra the costandard at i has finite length as soon as the ambient
module at i is an essential extension of a finitely generated module. -/
theorem isFiniteLength_costandard {I : Type t} [LE I] (E : I → ModuleCat.{w} A) (i : I)
    {p : Submodule A (E i)} [Module.Finite A p] (h : IsEssential p) :
    IsFiniteLength A (costandard E i) :=
  (h.isFiniteLength_of_finite R).of_injective
    ((ModuleCat.mono_iff_injective (costandardι E i)).1 inferInstance)

end TauCeti.StratifiedAlgebras
