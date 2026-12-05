/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Away localizations and universe lifts

If `S` is a localization of `R` away from `r`, then the universe lift `ULift S` is a localization
of `ULift R` away from `ULift.up r`, along the universe lift `RingHom.ulift` of the localization
map. This moves localizations into a larger universe, for instance to read a localization of
rings in `Type` as one of rings in `Type u`, where the spectra of schemes in universe `u` live.

## Main results

* `IsLocalization.Away.ulift`: `ULift S` is a localization of `ULift R` away from `ULift.up r`.
-/

public section

universe u v w₁ w₂

/-- **Universe lifts of away localizations.** If `S` is a localization of `R` away from `r`, then
`ULift S` is a localization of `ULift R` away from `ULift.up r`, along the universe lift of the
localization map. -/
theorem IsLocalization.Away.ulift {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] :
    letI := (algebraMap R S).ulift.{w₁, w₂}.toAlgebra
    IsLocalization.Away (ULift.up.{w₁} r) (ULift.{w₂} S) := by
  let := (algebraMap R S).ulift.{w₁, w₂}.toAlgebra
  refine .mk _ ?_ (fun s ↦ ?_) fun a b h ↦ ?_
  · exact (IsLocalization.Away.algebraMap_isUnit r).map ULift.ringEquiv.{v, w₂}.symm
  · obtain ⟨n, a, h⟩ := IsLocalization.Away.surj r s.down
    exact ⟨n, ULift.up a, ULift.ext h⟩
  · obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq r (congrArg ULift.down h)
    exact ⟨n, ULift.ext h⟩
