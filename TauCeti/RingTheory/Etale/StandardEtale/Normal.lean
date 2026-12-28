/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic

import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.RingTheory.Etale.StandardEtale.Quotient

/-!
# Quotients of standard étale algebras over a normal domain

Let `S` be a quotient of a standard étale algebra over an integrally closed domain `A`, with a map
of `A`-algebras, with central image, to a torsion-free `A`-algebra `V`, not necessarily commutative.
The image in `V` of the generator is integral over `A`, so by normality its minimal polynomial
divides every polynomial over `A` vanishing at it. Hence `S` becomes étale over `A` after inverting
an element whose image in `V` is a unit
(`StandardEtalePair.exists_etale_away_of_isTorsionFree`), by
`StandardEtalePresentation.exists_etale_away_of_surjective`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.exists_etale_away_of_faithful`).
-/

public section

open Localization

namespace StandardEtalePair

/-- Let `S` be a quotient of a standard étale algebra over an integrally closed domain `A`, with a
map of `A`-algebras, with central image, to a torsion-free `A`-algebra `V`, not necessarily
commutative. Then `S` is étale over `A` after inverting some `g` whose image in `V` is a unit. -/
theorem exists_etale_away_of_isTorsionFree {A S V : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing S] [Ring V] [Algebra A S] [Algebra A V] [Algebra S V]
    [IsScalarTower A S V] [Module.IsTorsionFree A V] (C : StandardEtalePair A)
    (π : C.Ring →ₐ[A] S) (hπ : Function.Surjective π) :
    ∃ g : S, IsUnit (algebraMap S V g) ∧ Algebra.Etale A (Away g) := by
  obtain ⟨⟨P⟩⟩ : Algebra.IsStandardEtale A C.Ring := inferInstance
  have hint : IsIntegral A (π P.x) := ⟨P.f, P.monic_f, (P.hasMap.map π).1⟩
  exact P.exists_etale_away_of_surjective π hπ fun _ ↦
    (TauCeti.minpoly.isIntegrallyClosed_dvd_iff_of_isTorsionFree hint.algebraMap).mpr

end StandardEtalePair
