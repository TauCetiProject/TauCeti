/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nagata.Descent
public import TauCeti.RingTheory.Nagata.Local
public import TauCeti.RingTheory.RegularLocalRing.Excellent
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Reduced

import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Local criteria for Nagata rings

For a J-2 ring it suffices to check the Nagata property at maximal ideals. Indeed, every
finite algebra that is a domain has an open regular locus containing its generic point.
It is therefore normal on a nonempty principal open, which allows one to deduce N-1
from N-1 at the maximal ideals.

For a quasi-excellent ring it consequently suffices to prove the Nagata property for
the completions of its local rings at maximal ideals. We descend along each completion
map using the geometrically regular formal fibres.

## References

* [Stacks Project, Tag 07QV](https://stacks.math.columbia.edu/tag/07QV), for the
  reduction via the regular locus and formal fibres.
* [Stacks Project, Tag 0333](https://stacks.math.columbia.edu/tag/0333), the local
  criterion for N-1.
-/

public section

open IsLocalRing PrimeSpectrum

namespace TauCeti

open Excellence TauCeti.Ring

variable {R : Type*} [CommRing R]

/-- In a Noetherian domain whose regular locus contains a nonempty open set,
finiteness of normalization can be checked at the maximal ideals. -/
theorem Ring.isN1_iff_localization_maximal_of_nonempty_interior_regularLocus [IsDomain R]
    [IsNoetherianRing R] (h : (interior (regularLocus R)).Nonempty) :
    IsN1 R ↔ ∀ (m : Ideal R) [m.IsMaximal], IsN1 (Localization.AtPrime m) := by
  rw [isN1_iff_exists_isIntegrallyClosed_localization_away_and_isN1_localization_atPrime]
  apply and_iff_right
  obtain ⟨p, hp⟩ := h
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    isTopologicalBasis_basic_opens.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have : IsRegularRing (Localization.Away f) := by
    rw [← regularLocus_eq_univ_iff, ← (Submonoid.powers f).preimage_comap_regularLocus,
      Set.preimage_eq_univ_iff, localization_away_comap_range _ f]
    exact hsub
  exact ⟨f, fun h0 ↦ (mem_basicOpen f p).mp hf (h0 ▸ p.asIdeal.zero_mem), inferInstance⟩

/-- A J-2 ring is Nagata if and only if its localizations at all maximal ideals are Nagata. -/
theorem Ring.isNagata_iff_localization_maximal_of_isJ2 [IsJ2 R] :
    IsNagata R ↔ ∀ (m : Ideal R) [m.IsMaximal], IsNagata (Localization.AtPrime m) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ isNagata_iff_forall_isN1_of_finite.mpr ?_⟩
  intro S _ _ _ _
  have := IsNoetherianRing.of_finite R S
  have hopen := IsJ2.isOpen_regularLocus_of_finiteType (R := R) (B := S)
  have hη : (⟨⊥, inferInstance⟩ : PrimeSpectrum S) ∈ regularLocus S := by
    have : IsLocalization.AtPrime (FractionRing S) (⊥ : Ideal S) := by
      rw [IsLocalization.AtPrime, Ideal.primeCompl_bot]
      infer_instance
    exact (mem_regularLocus_iff_of_isLocalization (FractionRing S)).mpr inferInstance
  apply (Ring.isN1_iff_localization_maximal_of_nonempty_interior_regularLocus
    ⟨_, hopen.interior_eq.symm ▸ hη⟩).mpr
  intro q _
  have := h (q.under R)
  have := IsNagata.localization_atPrime_of_finite R q
  infer_instance

/-- A quasi-excellent ring is Nagata if the completed local rings at its maximal ideals
are Nagata. -/
theorem Excellence.IsQuasiExcellentRing.isNagata_of_isNagata_adicCompletion
    [IsQuasiExcellentRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      IsNagata (AdicCompletion (maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))) :
    IsNagata R := by
  apply Ring.isNagata_iff_localization_maximal_of_isJ2.mpr
  intro m _
  have := h m
  exact IsNagata.of_faithfullyFlat
    (AdicCompletion (maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))

end TauCeti
