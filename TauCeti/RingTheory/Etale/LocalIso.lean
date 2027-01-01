/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalIso
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal

/-!
# Local isomorphisms of commutative rings are étale

An algebra `S` over a commutative ring `R` is a local isomorphism (`Algebra.IsLocalIso`) if it is
Zariski-locally on `S` a principal localization of `R`. Such an algebra is étale. The two rings may
live in different universes.

## Main results

* `Algebra.IsLocalIso.etale`: a local isomorphism of commutative rings is étale.
-/

public section

/-- A local isomorphism of commutative rings is étale: étaleness is local on the target and
principal localizations are étale. -/
theorem Algebra.IsLocalIso.etale (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsLocalIso R S] : Algebra.Etale R S := by
  have hspan := Algebra.IsLocalIso.span_isStandardOpenImmersion_eq_top R S
  have hg (g : S) (hg : Algebra.IsStandardOpenImmersion R (Localization.Away g)) :
      Algebra.Etale R (Localization.Away g) := by
    obtain ⟨r, _⟩ := (Algebra.isStandardOpenImmersion_iff _ _).mp hg
    exact .of_isLocalizationAway r
  have : Algebra.FinitePresentation R S :=
    .of_span_eq_top_target _ hspan fun g h ↦ (hg g h).finitePresentation
  refine Algebra.etaleLocus_eq_univ_iff_etale.mp (Set.eq_univ_of_forall fun q ↦ ?_)
  obtain ⟨g, hgq, h⟩ := Algebra.IsLocalIso.exists_notMem_isStandardOpenImmersion (R := R) q.asIdeal
  exact Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr (hg g h) hgq
