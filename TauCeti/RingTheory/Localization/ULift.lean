/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localizations and universe lifts

If `S` is a localization of `R` at a submonoid `M`, then the universe lift `ULift S` is a
localization of `ULift R` at the image of `M`, along the universe lift `RingHom.ulift` of the
localization map. This moves localizations into a larger universe, for instance to read a
localization of rings in `Type` as one of rings in `Type u`, where the spectra of schemes in
universe `u` live.

## Main results

* `IsLocalization.ulift`: `ULift S` is a localization of `ULift R` at the image of `M` under
  `ULift.ringEquiv.symm`.
* `IsLocalization.Away.ulift`: `ULift S` is a localization of `ULift R` away from `ULift.up r`.
-/

public section

universe u v w₁ w₂

/-- **Universe lifts of localizations.** If `S` is a localization of `R` at `M`, then `ULift S` is
a localization of `ULift R` at the image of `M` under `ULift.ringEquiv.symm`, along the universe
lift of the localization map. -/
theorem IsLocalization.ulift {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    letI := (algebraMap R S).ulift.{w₁, w₂}.toAlgebra
    IsLocalization (M.map ULift.ringEquiv.{u, w₁}.symm) (ULift.{w₂} S) := by
  let := (algebraMap R S).ulift.{w₁, w₂}.toAlgebra
  refine ⟨fun y ↦ ?_, fun s ↦ ?_, fun {a b} h ↦ ?_⟩
  · obtain ⟨m, hm, hy⟩ := Submonoid.mem_map.mp y.property
    rw [← hy]
    exact (IsLocalization.map_units S ⟨m, hm⟩).map ULift.ringEquiv.{v, w₂}.symm
  · obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M s.down
    exact ⟨⟨ULift.up a, ⟨ULift.up m, Submonoid.mem_map_of_mem _ m.property⟩⟩, ULift.ext h⟩
  · obtain ⟨c, h⟩ := IsLocalization.exists_of_eq (M := M) (congrArg ULift.down h)
    exact ⟨⟨ULift.up c, Submonoid.mem_map_of_mem _ c.property⟩, ULift.ext h⟩

/-- **Universe lifts of away localizations.** If `S` is a localization of `R` away from `r`, then
`ULift S` is a localization of `ULift R` away from `ULift.up r`, along the universe lift of the
localization map. -/
theorem IsLocalization.Away.ulift {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] :
    letI := (algebraMap R S).ulift.{w₁, w₂}.toAlgebra
    IsLocalization.Away (ULift.up.{w₁} r) (ULift.{w₂} S) := by
  let := (algebraMap R S).ulift.{w₁, w₂}.toAlgebra
  have := IsLocalization.ulift.{u, v, w₁, w₂} (Submonoid.powers r) (S := S)
  rwa [Submonoid.map_powers] at this
