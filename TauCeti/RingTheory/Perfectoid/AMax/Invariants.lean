/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Subring.EqLocus
public import TauCeti.RingTheory.Perfectoid.AMax.ACris

/-!
# Frobenius-fixed subrings of `A_max`, `B⁺_max`, and their localizations

For a perfect ring `S` of characteristic `p` and `ε : S`,
`TauCeti.RingTheory.Perfectoid.AMax.ACris` constructs the comparison maps
`toAMax : A_cris →ₐ[W(S)] A_max` and `toBMaxPlus : B_cris⁺ →+* B⁺_max` together with the Frobenius
factorizations `frobeniusToACrisPrincipal : A_max →+* A_cris` and
`frobeniusToBCrisPlusPrincipal : B⁺_max →+* B_cris⁺`.

Because `ι ∘ ψ = φ_max` and `ψ ∘ ι = φ_cris`, `RingHom.eqLocusIdEquivOfFactor` identifies the
Frobenius-fixed subrings `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`
with no injectivity assumption on `toAMax` or `toBMaxPlus`.

More generally, for any element `t : Localization.Away (p : Dhat)` whose Frobenius image becomes a
unit in `Localization.Away t`, the Frobenius factorization and Frobenius endomorphisms extend
uniquely to `Localization.Away t` and `Localization.Away (toBMaxPlus p ε t)` compatibly with
`Localization.awayMap (toBMaxPlus p ε) t`, yielding a ring isomorphism between their
Frobenius-fixed subrings.

## Main definitions and results

* `TauCeti.Perfectoid.aMaxFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.coe_aMaxFrobeniusEqLocusEquiv_apply`,
  `TauCeti.Perfectoid.coe_aMaxFrobeniusEqLocusEquiv_symm_apply`,
  `TauCeti.Perfectoid.map_aCrisFrobeniusEqLocus_toAMax`:
  `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `toAMax(A_cris^{φ=1}) = A_max^{φ=1}`.
* `TauCeti.Perfectoid.bMaxPlusFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.coe_bMaxPlusFrobeniusEqLocusEquiv_apply`,
  `TauCeti.Perfectoid.coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply`,
  `TauCeti.Perfectoid.map_bCrisPlusFrobeniusEqLocus_toBMaxPlus`:
  `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}` and `toBMaxPlus((B_cris⁺)^{φ=1}) = (B⁺_max)^{φ=1}`.
* `TauCeti.Perfectoid.frobeniusToBCrisAway`, `TauCeti.Perfectoid.frobeniusToBCrisAway_algebraMap`,
  `TauCeti.Perfectoid.bCrisAwayFrobenius`, `TauCeti.Perfectoid.bCrisAwayFrobenius_algebraMap`,
  `TauCeti.Perfectoid.bMaxAwayFrobenius`, `TauCeti.Perfectoid.bMaxAwayFrobenius_algebraMap`,
  `TauCeti.Perfectoid.awayMap_toBMaxPlus_comp_frobeniusToBCrisAway`,
  `TauCeti.Perfectoid.awayMap_toBMaxPlus_frobeniusToBCrisAway`,
  `TauCeti.Perfectoid.frobeniusToBCrisAway_comp_awayMap_toBMaxPlus`,
  `TauCeti.Perfectoid.frobeniusToBCrisAway_awayMap_toBMaxPlus`,
  `TauCeti.Perfectoid.bMaxAwayFrobenius_awayMap_toBMaxPlus`:
  localized Frobenius factorization on `Localization.Away t` and
  `Localization.Away (toBMaxPlus p ε t)` compatible with `Localization.awayMap (toBMaxPlus p ε) t`.
* `TauCeti.Perfectoid.bMaxAwayFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.coe_bMaxAwayFrobeniusEqLocusEquiv_apply`,
  `TauCeti.Perfectoid.coe_bMaxAwayFrobeniusEqLocusEquiv_symm_apply`,
  `TauCeti.Perfectoid.map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus`:
  Frobenius-fixed subring isomorphism and image equality between `Localization.Away t` and
  `Localization.Away (toBMaxPlus p ε t)`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.ACris` and
`TauCeti.Algebra.Ring.Subring.EqLocus`.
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

/-- `toAMax` and `frobeniusToACrisPrincipal` restrict to inverse ring isomorphisms
`A_cris^{φ=1} ≃+* A_max^{φ=1}`. -/
noncomputable def aMaxFrobeniusEqLocusEquiv :
    (φACris).eqLocus (RingHom.id Dhat) ≃+* (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.eqLocusIdEquivOfFactor (frobeniusToACrisPrincipal p ε)
    (RingHom.ext (toAMax_frobeniusToACrisPrincipal p ε))
    (RingHom.ext (frobeniusToACrisPrincipal_toAMax p ε))

/-- Coercion of `aMaxFrobeniusEqLocusEquiv p ε y` to `AMax p ε` is `toAMax p ε y`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_apply (y : (φACris).eqLocus (RingHom.id Dhat)) :
    (aMaxFrobeniusEqLocusEquiv p ε y : AMax p ε) = toAMax p ε y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of `(aMaxFrobeniusEqLocusEquiv p ε).symm x` to `A_cris` is
`frobeniusToACrisPrincipal p ε x`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_symm_apply
    (x : (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε))) :
    ((aMaxFrobeniusEqLocusEquiv p ε).symm x : Dhat) = frobeniusToACrisPrincipal p ε x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- `A_max^{φ=1} = toAMax(A_cris^{φ=1})`. -/
theorem map_aCrisFrobeniusEqLocus_toAMax :
    ((φACris).eqLocus (RingHom.id Dhat)).map (toAMax p ε : Dhat →+* AMax p ε) =
      (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.map_eqLocus_id_eq_of_factor (frobeniusToACrisPrincipal p ε)
    (RingHom.ext (toAMax_frobeniusToACrisPrincipal p ε))
    (RingHom.ext (frobeniusToACrisPrincipal_toAMax p ε))

/-- `toBMaxPlus` and `frobeniusToBCrisPlusPrincipal` restrict to inverse ring isomorphisms
`(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`. -/
noncomputable def bMaxPlusFrobeniusEqLocusEquiv :
    (φBCrisPlus).eqLocus (RingHom.id BCrisPlus) ≃+*
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).eqLocusIdEquivOfFactor (frobeniusToBCrisPlusPrincipal p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlusPrincipal p ε))
    (RingHom.ext (frobeniusToBCrisPlusPrincipal_toBMaxPlus p ε))

/-- Coercion of `bMaxPlusFrobeniusEqLocusEquiv p ε y` to `BMaxPlus p ε` is `toBMaxPlus p ε y`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_apply (y : (φBCrisPlus).eqLocus (RingHom.id BCrisPlus)) :
    (bMaxPlusFrobeniusEqLocusEquiv p ε y : BMaxPlus p ε) = toBMaxPlus p ε y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of `(bMaxPlusFrobeniusEqLocusEquiv p ε).symm x` to `B_cris⁺` is
`frobeniusToBCrisPlusPrincipal p ε x`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply
    (x : (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε))) :
    ((bMaxPlusFrobeniusEqLocusEquiv p ε).symm x : BCrisPlus) =
      frobeniusToBCrisPlusPrincipal p ε x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- `(B⁺_max)^{φ=1} = toBMaxPlus((B_cris⁺)^{φ=1})`. -/
theorem map_bCrisPlusFrobeniusEqLocus_toBMaxPlus :
    ((φBCrisPlus).eqLocus (RingHom.id BCrisPlus)).map (toBMaxPlus p ε) =
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).map_eqLocus_id_eq_of_factor (frobeniusToBCrisPlusPrincipal p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlusPrincipal p ε))
    (RingHom.ext (frobeniusToBCrisPlusPrincipal_toBMaxPlus p ε))

section Away

/-- Localized Frobenius factorization `Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t`
whenever the Frobenius image of `t` becomes a unit in `Localization.Away t`. -/
noncomputable def frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp (frobeniusToBCrisPlusPrincipal p ε))
    (by simpa only [RingHom.comp_apply, frobeniusToBCrisPlusPrincipal_toBMaxPlus] using ht)

/-- `frobeniusToBCrisAway` extends `frobeniusToBCrisPlusPrincipal` along `algebraMap`. -/
@[simp]
theorem frobeniusToBCrisAway_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) (y : BMaxPlus p ε) :
    frobeniusToBCrisAway p ε t ht
        (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t)) y) =
      algebraMap BCrisPlus (Localization.Away t) (frobeniusToBCrisPlusPrincipal p ε y) :=
  IsLocalization.Away.lift_eq (toBMaxPlus p ε t) _ y

/-- Localized Frobenius endomorphism on `Localization.Away t`. -/
noncomputable def bCrisAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away t →+* Localization.Away t :=
  IsLocalization.Away.lift t
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp φBCrisPlus) ht

/-- `bCrisAwayFrobenius` extends `φBCrisPlus` along `algebraMap`. -/
@[simp]
theorem bCrisAwayFrobenius_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) (y : BCrisPlus) :
    bCrisAwayFrobenius p ε t ht (algebraMap BCrisPlus (Localization.Away t) y) =
      algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus y) :=
  IsLocalization.Away.lift_eq t _ y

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

/-- `bMaxAwayFrobenius` extends `BMaxPlus.frobenius` along `algebraMap`. -/
@[simp]
theorem bMaxAwayFrobenius_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) (y : BMaxPlus p ε) :
    bMaxAwayFrobenius p ε t ht
        (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t)) y) =
      algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
        (BMaxPlus.frobenius p ε y) :=
  IsLocalization.Away.lift_eq (toBMaxPlus p ε t) _ y

/-- `Localization.awayMap (toBMaxPlus p ε) t ∘ frobeniusToBCrisAway = bMaxAwayFrobenius`. -/
theorem awayMap_toBMaxPlus_comp_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (Localization.awayMap (toBMaxPlus p ε) t).comp (frobeniusToBCrisAway p ε t ht) =
      bMaxAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε t))
  ext x
  simp [Localization.awayMap]

/-- Element-wise form of `awayMap_toBMaxPlus_comp_frobeniusToBCrisAway`. -/
@[simp]
theorem awayMap_toBMaxPlus_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (y : Localization.Away (toBMaxPlus p ε t)) :
    Localization.awayMap (toBMaxPlus p ε) t (frobeniusToBCrisAway p ε t ht y) =
      bMaxAwayFrobenius p ε t ht y :=
  RingHom.congr_fun (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht) y

/-- `frobeniusToBCrisAway ∘ Localization.awayMap (toBMaxPlus p ε) t = bCrisAwayFrobenius`. -/
theorem frobeniusToBCrisAway_comp_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (frobeniusToBCrisAway p ε t ht).comp (Localization.awayMap (toBMaxPlus p ε) t) =
      bCrisAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext x
  simp [Localization.awayMap]

/-- Element-wise form of `frobeniusToBCrisAway_comp_awayMap_toBMaxPlus`. -/
@[simp]
theorem frobeniusToBCrisAway_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (x : Localization.Away t) :
    frobeniusToBCrisAway p ε t ht (Localization.awayMap (toBMaxPlus p ε) t x) =
      bCrisAwayFrobenius p ε t ht x :=
  RingHom.congr_fun (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht) x

/-- `Localization.awayMap (toBMaxPlus p ε) t` intertwines `bCrisAwayFrobenius` and
`bMaxAwayFrobenius`. -/
theorem bMaxAwayFrobenius_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (x : Localization.Away t) :
    bMaxAwayFrobenius p ε t ht (Localization.awayMap (toBMaxPlus p ε) t x) =
      Localization.awayMap (toBMaxPlus p ε) t (bCrisAwayFrobenius p ε t ht x) := by
  rw [← frobeniusToBCrisAway_awayMap_toBMaxPlus p ε t ht, awayMap_toBMaxPlus_frobeniusToBCrisAway]

/-- `Localization.awayMap (toBMaxPlus p ε) t` and `frobeniusToBCrisAway` restrict to inverse ring
isomorphisms between the Frobenius-fixed subrings of `Localization.Away t` and
`Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobeniusEqLocusEquiv (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t)) ≃+*
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).eqLocusIdEquivOfFactor (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

/-- Coercion of `bMaxAwayFrobeniusEqLocusEquiv p ε t ht y` to `Localization.Away (toBMaxPlus p ε t)`
is `Localization.awayMap (toBMaxPlus p ε) t y`. -/
theorem coe_bMaxAwayFrobeniusEqLocusEquiv_apply (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (y : (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))) :
    (bMaxAwayFrobeniusEqLocusEquiv p ε t ht y : Localization.Away (toBMaxPlus p ε t)) =
      Localization.awayMap (toBMaxPlus p ε) t y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of `(bMaxAwayFrobeniusEqLocusEquiv p ε t ht).symm x` to `Localization.Away t` is
`frobeniusToBCrisAway p ε t ht x`. -/
theorem coe_bMaxAwayFrobeniusEqLocusEquiv_symm_apply (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (x : (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t)))) :
    ((bMaxAwayFrobeniusEqLocusEquiv p ε t ht).symm x : Localization.Away t) =
      frobeniusToBCrisAway p ε t ht x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- The image of the Frobenius-fixed subring of `Localization.Away t` under
`Localization.awayMap (toBMaxPlus p ε) t` equals the Frobenius-fixed subring of
`Localization.Away (toBMaxPlus p ε t)`. -/
theorem map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    ((bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))).map
        (Localization.awayMap (toBMaxPlus p ε) t) =
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).map_eqLocus_id_eq_of_factor
    (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

end Away

end TauCeti.Perfectoid
