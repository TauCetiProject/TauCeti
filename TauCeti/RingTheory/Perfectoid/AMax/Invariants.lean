/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.EqLocus
public import TauCeti.RingTheory.Perfectoid.AMax.ACris

/-!
# Frobenius-fixed subrings of `A_max`, `B⁺_max`, and their localizations

For a perfect ring `S` of characteristic `p` and `ε : S`,
`TauCeti.RingTheory.Perfectoid.AMax.ACris` constructs the comparison maps
`toAMax : A_cris →ₐ[W(S)] A_max` and `toBMaxPlus : B_cris⁺ →+* B⁺_max` together with the Frobenius
factorizations `frobeniusToACris : A_max →+* A_cris` and
`frobeniusToBCrisPlus : B⁺_max →+* B_cris⁺`.

Because `ι ∘ ψ = φ_max` and `ψ ∘ ι = φ_cris`, `RingHom.eqLocusEquivOfFactor` identifies the
Frobenius-fixed subrings `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`
with no injectivity assumption on `toAMax` or `toBMaxPlus`.

More generally, for any element `t : Localization.Away (p : Dhat)` whose Frobenius image becomes a
unit in `Localization.Away t`, the Frobenius factorization and Frobenius endomorphisms extend
uniquely to `Localization.Away t` and `Localization.Away (toBMaxPlus p ε t)` compatibly with
`Localization.awayMap (toBMaxPlus p ε) t`, yielding a ring isomorphism between their
Frobenius-fixed subrings.

## Main definitions and results

* `TauCeti.Perfectoid.aMaxFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.map_aCrisFrobeniusEqLocus_toAMax`:
  `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `toAMax(A_cris^{φ=1}) = A_max^{φ=1}`.
* `TauCeti.Perfectoid.bMaxPlusFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.map_bCrisPlusFrobeniusEqLocus_toBMaxPlus`:
  `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}` and `toBMaxPlus((B_cris⁺)^{φ=1}) = (B⁺_max)^{φ=1}`.
* `TauCeti.Perfectoid.frobeniusToBCrisAway`, `TauCeti.Perfectoid.bCrisAwayFrobenius`,
  `TauCeti.Perfectoid.bMaxAwayFrobenius`,
  `TauCeti.Perfectoid.awayMap_toBMaxPlus_comp_frobeniusToBCrisAway`,
  `TauCeti.Perfectoid.frobeniusToBCrisAway_comp_awayMap_toBMaxPlus`:
  localized Frobenius factorization on `Localization.Away t` and
  `Localization.Away (toBMaxPlus p ε t)` compatible with `Localization.awayMap (toBMaxPlus p ε) t`.
* `TauCeti.Perfectoid.bMaxAwayFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus`:
  Frobenius-fixed subring isomorphism and image equality between `Localization.Away t` and
  `Localization.Away (toBMaxPlus p ε t)`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.ACris` and
`TauCeti.Algebra.Ring.EqLocus`.
-/

public section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] (ε : S)

local notation "W" => WittVector p S
local notation "Dhat" => periodPDEnvelopeCompletion p W (xi p ε)
local notation "BCrisPlus" => Localization.Away (p : Dhat)
local notation "φACris" => periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)
local notation "φBCrisPlus" => Localization.awayNatCastMap p φACris

/-- `toAMax` and `frobeniusToACris` restrict to inverse ring isomorphisms
`A_cris^{φ=1} ≃+* A_max^{φ=1}`. -/
noncomputable def aMaxFrobeniusEqLocusEquiv :
    (φACris).eqLocus (RingHom.id Dhat) ≃+* (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.eqLocusEquivOfFactor (frobeniusToACris p ε)
    (RingHom.ext (toAMax_frobeniusToACris p ε)) (RingHom.ext (frobeniusToACris_toAMax p ε))

/-- `A_max^{φ=1} = toAMax(A_cris^{φ=1})`. -/
theorem map_aCrisFrobeniusEqLocus_toAMax :
    ((φACris).eqLocus (RingHom.id Dhat)).map (toAMax p ε).toRingHom =
      (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.map_eqLocus_eq_of_factor (frobeniusToACris p ε)
    (RingHom.ext (toAMax_frobeniusToACris p ε)) (RingHom.ext (frobeniusToACris_toAMax p ε))

/-- `toBMaxPlus` and `frobeniusToBCrisPlus` restrict to inverse ring isomorphisms
`(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`. -/
noncomputable def bMaxPlusFrobeniusEqLocusEquiv :
    (φBCrisPlus).eqLocus (RingHom.id BCrisPlus) ≃+*
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).eqLocusEquivOfFactor (frobeniusToBCrisPlus p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p ε))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p ε))

/-- `(B⁺_max)^{φ=1} = toBMaxPlus((B_cris⁺)^{φ=1})`. -/
theorem map_bCrisPlusFrobeniusEqLocus_toBMaxPlus :
    ((φBCrisPlus).eqLocus (RingHom.id BCrisPlus)).map (toBMaxPlus p ε) =
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).map_eqLocus_eq_of_factor (frobeniusToBCrisPlus p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p ε))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p ε))

section Away

/-- Localized Frobenius factorization `Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t`
whenever the Frobenius image of `t` becomes a unit in `Localization.Away t`. -/
noncomputable def frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp (frobeniusToBCrisPlus p ε))
    (by simpa only [RingHom.comp_apply, frobeniusToBCrisPlus_toBMaxPlus] using ht)

/-- Localized Frobenius endomorphism on `Localization.Away t`. -/
noncomputable def bCrisAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away t →+* Localization.Away t :=
  IsLocalization.Away.lift t
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp φBCrisPlus) ht

/-- Localized Frobenius endomorphism on `Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away (toBMaxPlus p ε t) :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))).comp
      (BMaxPlus.frobenius p ε))
    (by
      have hmap := ht.map (Localization.awayMap (toBMaxPlus p ε) t)
      have hcomm :
          Localization.awayMap (toBMaxPlus p ε) t
              (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)) =
            algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
              (BMaxPlus.frobenius p ε (toBMaxPlus p ε t)) := by
        simp [Localization.awayMap, frobenius_toBMaxPlus]
      simpa only [RingHom.comp_apply, hcomm] using hmap)

/-- `Localization.awayMap (toBMaxPlus p ε) t ∘ frobeniusToBCrisAway = bMaxAwayFrobenius`. -/
theorem awayMap_toBMaxPlus_comp_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (Localization.awayMap (toBMaxPlus p ε) t).comp (frobeniusToBCrisAway p ε t ht) =
      bMaxAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε t))
  ext x
  simp [Localization.awayMap, frobeniusToBCrisAway, bMaxAwayFrobenius]

/-- `frobeniusToBCrisAway ∘ Localization.awayMap (toBMaxPlus p ε) t = bCrisAwayFrobenius`. -/
theorem frobeniusToBCrisAway_comp_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (frobeniusToBCrisAway p ε t ht).comp (Localization.awayMap (toBMaxPlus p ε) t) =
      bCrisAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext x
  simp [Localization.awayMap, frobeniusToBCrisAway, bCrisAwayFrobenius]

/-- `Localization.awayMap (toBMaxPlus p ε) t` and `frobeniusToBCrisAway` restrict to inverse ring
isomorphisms between the Frobenius-fixed subrings of `Localization.Away t` and
`Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobeniusEqLocusEquiv (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t)) ≃+*
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).eqLocusEquivOfFactor (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

/-- The image of the Frobenius-fixed subring of `Localization.Away t` under
`Localization.awayMap (toBMaxPlus p ε) t` equals the Frobenius-fixed subring of
`Localization.Away (toBMaxPlus p ε t)`. -/
theorem map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    ((bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))).map
        (Localization.awayMap (toBMaxPlus p ε) t) =
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).map_eqLocus_eq_of_factor (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

end Away

end TauCeti.Perfectoid
