/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Testing regularity at maximal ideals

If the local ring of `R` at a prime `q` is regular, then so is the local ring at every prime
contained in `q`, which is a localization of it
(`TauCeti.isRegularLocalRing_localization_atPrime_of_le`). Since every prime is contained in a
maximal ideal, a noetherian ring is regular if and only if its localizations at maximal ideals are
regular local rings. This criterion lets maximal-ideal computations establish
regularity without repeating those computations at nonmaximal primes.

## References

* Stacks Project, Section 10.110, especially Lemma 10.110.6 (Tag 0AFS): localizations of regular
  local rings are regular local rings.
-/

public section

namespace TauCeti

/-- **Regularity passes to generizations.** If the local ring of `R` at a prime `q` is regular, then
so is the local ring at every prime `p ≤ q`, which is a localization of it. -/
theorem isRegularLocalRing_localization_atPrime_of_le {R : Type*} [CommRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) [IsRegularLocalRing (Localization.AtPrime q)] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨P, _, -, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime q.primeCompl
    (Localization.AtPrime q) p (Set.disjoint_left.mpr fun _ hx hxp ↦ hx (hpq hxp))
  exact .of_ringEquiv e.symm

/-- A noetherian ring is regular exactly when its localizations at maximal ideals are regular
local rings. -/
theorem isRegularRing_iff_localization_maximal (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsRegularRing R ↔ ∀ (m : Ideal R) [m.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime m) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ isRegularRing_iff.mpr fun p _ ↦ ?_⟩
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p Ideal.IsPrime.ne_top'
  have := h m
  exact isRegularLocalRing_localization_atPrime_of_le hpm

end TauCeti
