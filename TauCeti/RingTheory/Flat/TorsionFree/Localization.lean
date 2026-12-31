/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Torsion-free localizations of generically flat algebras

Let `S` be an `R`-algebra whose localization at a submonoid of nonzerodivisors is flat over `R`,
for instance an algebra on which `f` is a nonzerodivisor and with `S[1/f]` étale over `R`. Then `S`
is torsion free over `R` (`Module.IsTorsionFree.of_flat_localization`). This file shows that, for
every localization `R'` of `R`, every localization of `S` that is an `R'`-algebra is torsion free
over `R'`, for instance the local ring of `S` at a prime over the local ring of `R` at the prime
below it. Torsion freeness by itself does not localize over a base with zero
divisors, since a nonzerodivisor of a localization of `R` need not come from one of `R`.

## Main results

* `Module.IsTorsionFree.localization_of_flat_localization`: if the localization of an `R`-algebra
  `S` at a submonoid of nonzerodivisors is flat over `R`, then every localization of `S`
  that is an algebra over a localization `R'` of `R` is torsion free over `R'`.
-/

public section

/-- Let `S` be an `R`-algebra whose localization at a submonoid `M` of nonzerodivisors is flat over
`R`, for instance étale. Let `S'` be a localization of `S` that is an algebra over a localization
`R'` of `R`, for instance the localization of `S` at the image of the same submonoid of `R`, or the
local rings `S_q` and `R_p` for a prime `q` over `p`. Then `S'` is torsion free over `R'`: it embeds
in its localization at `M`, which is flat over `R'`. -/
theorem Module.IsTorsionFree.localization_of_flat_localization {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {M : Submonoid S} (hM : M ≤ nonZeroDivisors S)
    [Module.Flat R (Localization M)] (N : Submonoid R) (N' : Submonoid S) (R' S' : Type*)
    [CommRing R'] [Algebra R R'] [IsLocalization N R'] [CommRing S'] [Algebra S S']
    [IsLocalization N' S'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R S S']
    [IsScalarTower R R' S'] : Module.IsTorsionFree R' S' := by
  let M' : Submonoid S' := M.map (algebraMap S S')
  let T := Localization M'
  -- `T` is a localization of the flat `R`-algebra `S_M`.
  have : IsLocalization (IsLocalization.localizationLocalizationSubmodule N' M') T :=
    IsLocalization.localization_localization_isLocalization N' M' T
  have hle : M ≤ IsLocalization.localizationLocalizationSubmodule N' M' := fun m hm ↦
    IsLocalization.mem_localizationLocalizationSubmodule.mpr
      ⟨⟨_, Submonoid.mem_map_of_mem (algebraMap S S') hm⟩, 1, by simp⟩
  have : Module.Flat R T := .of_isLocalization_of_le hle (Localization M) T
  have : Module.Flat R' T := (Module.flat_iff_of_isLocalization R' N T).mpr this
  exact .of_flat_localization (M := M') (Submonoid.map_le_iff_le_comap.mpr
    (hM.trans (IsLocalization.nonZeroDivisors_le_comap N' S')))
