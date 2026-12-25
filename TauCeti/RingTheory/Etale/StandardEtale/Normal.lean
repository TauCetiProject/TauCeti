/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic

import TauCeti.RingTheory.Etale.StandardEtale.Quotient

/-!
# Quotients of standard étale algebras over a normal domain

Let `S` be a quotient of a standard étale algebra over an integrally closed ring `A`, with a map to
a domain `V` in which `A` embeds (so `A` is a normal domain). The image in `V` of the generator is
integral over `A`, so by normality its minimal polynomial divides every polynomial vanishing at it.
Hence `S` becomes étale over `A` after inverting an element whose image in `V` is a unit
(`Algebra.exists_etale_away_of_faithfulSMul`), by
`StandardEtalePresentation.exists_etale_away_of_surjective`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.exists_etale_away_of_faithful`).
-/

public section

open Localization

namespace Algebra

/-- Let `S` be a quotient of a standard étale algebra over an integrally closed ring `A`, with a
map to a domain `V` in which `A` embeds (so `A` is a domain). Then `S` is étale over `A` after
inverting some `g` whose image in `V` is a unit. -/
theorem exists_etale_away_of_faithfulSMul {A S V : Type*} [CommRing A] [IsIntegrallyClosed A]
    [CommRing S] [CommRing V] [IsDomain V] [Algebra A S] [Algebra A V]
    [Algebra S V] [IsScalarTower A S V] [FaithfulSMul A V] (C : StandardEtalePair A)
    (π : C.Ring →ₐ[A] S) (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧ Algebra.Etale A (Away g) := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A V).isDomain _
  obtain ⟨⟨P⟩⟩ : IsStandardEtale A C.Ring := inferInstance
  -- By normality, the minimal polynomial of the image of `P.x`, a root of the monic `P.f`, divides
  -- every polynomial vanishing there.
  exact P.exists_etale_away_of_surjective π hπ fun a ha ↦ minpoly.isIntegrallyClosed_dvd
    ⟨P.f, P.monic_f, ((P.hasMap.map π).map (IsScalarTower.toAlgHom A S V)).1⟩ ha

end Algebra
