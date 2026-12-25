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

Let `R` be a p-adically complete untilt with `p` a nonunit, and let `e : PreTilt R p`
satisfy `ker θ = (xi p e)`. The maps `ACris.toAMax` and `BCrisPlus.toBMaxPlus` compare
`ACris p R` and `BCrisPlus p R` with the maximal rings of this presentation.
Their composites in either order with `frobeniusToACris` and `frobeniusToBCrisPlus`
are the respective Frobenius maps. Thus `RingHom.eqLocusIdEquivOfFactor` identifies the
integral and rational Frobenius-fixed subrings without assuming injectivity.

The `Away` section works with principal presentations over any perfect ring `S` of
characteristic `p` and any `ε : S`. For any element `t` of the principal presentation of `B_cris⁺`
whose Frobenius image becomes a unit in `Localization.Away t`, the Frobenius factorization
and Frobenius endomorphisms extend
uniquely to `Localization.Away t` and `Localization.Away (toBMaxPlus p ε t)` compatibly with
`Localization.awayMap (toBMaxPlus p ε) t`, yielding a ring isomorphism between their
Frobenius-fixed subrings.

## Main definitions and results

* `TauCeti.Perfectoid.aMaxFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.coe_aMaxFrobeniusEqLocusEquiv_apply`,
  `TauCeti.Perfectoid.coe_aMaxFrobeniusEqLocusEquiv_symm_apply`,
  `TauCeti.Perfectoid.map_aCrisFrobeniusEqLocus_toAMax`:
  `A_cris^{φ=1} ≃+* A_max^{φ=1}` and `ACris.toAMax(A_cris^{φ=1}) = A_max^{φ=1}`.
* `TauCeti.Perfectoid.bMaxPlusFrobeniusEqLocusEquiv`,
  `TauCeti.Perfectoid.coe_bMaxPlusFrobeniusEqLocusEquiv_apply`,
  `TauCeti.Perfectoid.coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply`,
  `TauCeti.Perfectoid.map_bCrisPlusFrobeniusEqLocus_toBMaxPlus`:
  `(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}` and `BCrisPlus.toBMaxPlus((B_cris⁺)^{φ=1}) = (B⁺_max)^{φ=1}`.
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
local notation "BPrin" => Localization.Away (p : Dhat)
local notation "φAPrin" => periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)
local notation "φBPrin" => Localization.awayNatCastMap p φAPrin

section CrystallineCarrier

open scoped ACris

variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] {e : PreTilt R p}
  (he : RingHom.ker (_root_.WittVector.fontaineTheta R p) = Ideal.span {xi p e})

local notation "φA" => ACris.wittFrobenius p (R := R)
local notation "φB" => BCrisPlus.wittFrobenius p (R := R)

/-- `ACris.toAMax` and `frobeniusToACris` restrict to inverse ring isomorphisms
`A_cris^{φ=1} ≃+* A_max^{φ=1}`. -/
noncomputable def aMaxFrobeniusEqLocusEquiv :
    (φA).eqLocus (RingHom.id (ACris p R)) ≃+*
      (AMax.frobenius p e).eqLocus (RingHom.id (AMax p e)) :=
  (ACris.toAMax p he).toRingHom.eqLocusIdEquivOfFactor (frobeniusToACris p he)
    (RingHom.ext (toAMax_frobeniusToACris p he))
    (RingHom.ext (frobeniusToACris_toAMax p he))

/-- Coercion of `aMaxFrobeniusEqLocusEquiv p he y` to `AMax p e` is `ACris.toAMax p he y`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_apply (y : (φA).eqLocus (RingHom.id (ACris p R))) :
    (aMaxFrobeniusEqLocusEquiv p he y : AMax p e) = ACris.toAMax p he y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of `(aMaxFrobeniusEqLocusEquiv p he).symm x` to `A_cris` is
`frobeniusToACris p he x`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_symm_apply
    (x : (AMax.frobenius p e).eqLocus (RingHom.id (AMax p e))) :
    ((aMaxFrobeniusEqLocusEquiv p he).symm x : ACris p R) = frobeniusToACris p he x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- `A_max^{φ=1} = ACris.toAMax(A_cris^{φ=1})`. -/
theorem map_aCrisFrobeniusEqLocus_toAMax :
    ((φA).eqLocus (RingHom.id (ACris p R))).map (ACris.toAMax p he).toRingHom =
      (AMax.frobenius p e).eqLocus (RingHom.id (AMax p e)) :=
  (ACris.toAMax p he).toRingHom.map_eqLocus_id_eq_of_factor (frobeniusToACris p he)
    (RingHom.ext (toAMax_frobeniusToACris p he))
    (RingHom.ext (frobeniusToACris_toAMax p he))

/-- `BCrisPlus.toBMaxPlus` and `frobeniusToBCrisPlus` restrict to inverse ring isomorphisms
`(B_cris⁺)^{φ=1} ≃+* (B⁺_max)^{φ=1}`. -/
noncomputable def bMaxPlusFrobeniusEqLocusEquiv :
    (φB).eqLocus (RingHom.id (BCrisPlus p R)) ≃+*
      (BMaxPlus.frobenius p e).eqLocus (RingHom.id (BMaxPlus p e)) :=
  (BCrisPlus.toBMaxPlus p he).eqLocusIdEquivOfFactor (frobeniusToBCrisPlus p he)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p he))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p he))

/-- Coercion of `bMaxPlusFrobeniusEqLocusEquiv p he y` to `BMaxPlus p e` is
`BCrisPlus.toBMaxPlus p he y`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_apply (y : (φB).eqLocus (RingHom.id (BCrisPlus p R))) :
    (bMaxPlusFrobeniusEqLocusEquiv p he y : BMaxPlus p e) = BCrisPlus.toBMaxPlus p he y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of `(bMaxPlusFrobeniusEqLocusEquiv p he).symm x` to `B_cris⁺` is
`frobeniusToBCrisPlus p he x`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply
    (x : (BMaxPlus.frobenius p e).eqLocus (RingHom.id (BMaxPlus p e))) :
    ((bMaxPlusFrobeniusEqLocusEquiv p he).symm x : BCrisPlus p R) =
      frobeniusToBCrisPlus p he x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- `(B⁺_max)^{φ=1} = BCrisPlus.toBMaxPlus((B_cris⁺)^{φ=1})`. -/
theorem map_bCrisPlusFrobeniusEqLocus_toBMaxPlus :
    ((φB).eqLocus (RingHom.id (BCrisPlus p R))).map (BCrisPlus.toBMaxPlus p he) =
      (BMaxPlus.frobenius p e).eqLocus (RingHom.id (BMaxPlus p e)) :=
  (BCrisPlus.toBMaxPlus p he).map_eqLocus_id_eq_of_factor (frobeniusToBCrisPlus p he)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p he))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p he))

end CrystallineCarrier

section Away

/-- Localized Frobenius factorization `Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t`
whenever the Frobenius image of `t` becomes a unit in `Localization.Away t`. -/
noncomputable def frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap BPrin (Localization.Away t)).comp (frobeniusToBCrisPlusPrincipal p ε))
    (by simpa only [RingHom.comp_apply, frobeniusToBCrisPlusPrincipal_toBMaxPlus] using ht)

/-- `frobeniusToBCrisAway` extends `frobeniusToBCrisPlusPrincipal` along `algebraMap`. -/
@[simp]
theorem frobeniusToBCrisAway_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) (y : BMaxPlus p ε) :
    frobeniusToBCrisAway p ε t ht
        (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t)) y) =
      algebraMap BPrin (Localization.Away t) (frobeniusToBCrisPlusPrincipal p ε y) :=
  IsLocalization.Away.lift_eq (toBMaxPlus p ε t) _ y

/-- Localized Frobenius endomorphism on `Localization.Away t`. -/
noncomputable def bCrisAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    Localization.Away t →+* Localization.Away t :=
  IsLocalization.Away.lift t
    (g := (algebraMap BPrin (Localization.Away t)).comp φBPrin) ht

/-- `bCrisAwayFrobenius` extends the localized Witt Frobenius on the principal
presentation of `A_cris[1/p]` along `algebraMap`. -/
@[simp]
theorem bCrisAwayFrobenius_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) (y : BPrin) :
    bCrisAwayFrobenius p ε t ht (algebraMap BPrin (Localization.Away t) y) =
      algebraMap BPrin (Localization.Away t) (φBPrin y) :=
  IsLocalization.Away.lift_eq t _ y

/-- Localized Frobenius endomorphism on `Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away (toBMaxPlus p ε t) :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))).comp
      (BMaxPlus.frobenius p ε))
    (by
      have hmap := ht.map (Localization.awayMap (toBMaxPlus p ε) t)
      have hcomm :
          Localization.awayMap (toBMaxPlus p ε) t
              (algebraMap BPrin (Localization.Away t) (φBPrin t)) =
            algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
              (BMaxPlus.frobenius p ε (toBMaxPlus p ε t)) := by
        simp [Localization.awayMap, frobenius_toBMaxPlus]
      simpa only [RingHom.comp_apply, hcomm] using hmap)

/-- `bMaxAwayFrobenius` extends `BMaxPlus.frobenius` along `algebraMap`. -/
@[simp]
theorem bMaxAwayFrobenius_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) (y : BMaxPlus p ε) :
    bMaxAwayFrobenius p ε t ht
        (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t)) y) =
      algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
        (BMaxPlus.frobenius p ε y) :=
  IsLocalization.Away.lift_eq (toBMaxPlus p ε t) _ y

/-- `Localization.awayMap (toBMaxPlus p ε) t ∘ frobeniusToBCrisAway = bMaxAwayFrobenius`. -/
theorem awayMap_toBMaxPlus_comp_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    (Localization.awayMap (toBMaxPlus p ε) t).comp (frobeniusToBCrisAway p ε t ht) =
      bMaxAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε t))
  ext x
  simp [Localization.awayMap]

/-- Element-wise form of `awayMap_toBMaxPlus_comp_frobeniusToBCrisAway`. -/
@[simp]
theorem awayMap_toBMaxPlus_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t)))
    (y : Localization.Away (toBMaxPlus p ε t)) :
    Localization.awayMap (toBMaxPlus p ε) t (frobeniusToBCrisAway p ε t ht y) =
      bMaxAwayFrobenius p ε t ht y :=
  RingHom.congr_fun (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht) y

/-- `frobeniusToBCrisAway ∘ Localization.awayMap (toBMaxPlus p ε) t = bCrisAwayFrobenius`. -/
theorem frobeniusToBCrisAway_comp_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    (frobeniusToBCrisAway p ε t ht).comp (Localization.awayMap (toBMaxPlus p ε) t) =
      bCrisAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext x
  simp [Localization.awayMap]

/-- Element-wise form of `frobeniusToBCrisAway_comp_awayMap_toBMaxPlus`. -/
@[simp]
theorem frobeniusToBCrisAway_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t)))
    (x : Localization.Away t) :
    frobeniusToBCrisAway p ε t ht (Localization.awayMap (toBMaxPlus p ε) t x) =
      bCrisAwayFrobenius p ε t ht x :=
  RingHom.congr_fun (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht) x

/-- `Localization.awayMap (toBMaxPlus p ε) t` intertwines `bCrisAwayFrobenius` and
`bMaxAwayFrobenius`. -/
theorem bMaxAwayFrobenius_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t)))
    (x : Localization.Away t) :
    bMaxAwayFrobenius p ε t ht (Localization.awayMap (toBMaxPlus p ε) t x) =
      Localization.awayMap (toBMaxPlus p ε) t (bCrisAwayFrobenius p ε t ht x) := by
  rw [← frobeniusToBCrisAway_awayMap_toBMaxPlus p ε t ht, awayMap_toBMaxPlus_frobeniusToBCrisAway]

/-- `Localization.awayMap (toBMaxPlus p ε) t` and `frobeniusToBCrisAway` restrict to inverse ring
isomorphisms between the Frobenius-fixed subrings of `Localization.Away t` and
`Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobeniusEqLocusEquiv (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t)) ≃+*
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).eqLocusIdEquivOfFactor (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

/-- Coercion of `bMaxAwayFrobeniusEqLocusEquiv p ε t ht y` to `Localization.Away (toBMaxPlus p ε t)`
is `Localization.awayMap (toBMaxPlus p ε) t y`. -/
theorem coe_bMaxAwayFrobeniusEqLocusEquiv_apply (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t)))
    (y : (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))) :
    (bMaxAwayFrobeniusEqLocusEquiv p ε t ht y : Localization.Away (toBMaxPlus p ε t)) =
      Localization.awayMap (toBMaxPlus p ε) t y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of `(bMaxAwayFrobeniusEqLocusEquiv p ε t ht).symm x` to `Localization.Away t` is
`frobeniusToBCrisAway p ε t ht x`. -/
theorem coe_bMaxAwayFrobeniusEqLocusEquiv_symm_apply (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t)))
    (x : (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t)))) :
    ((bMaxAwayFrobeniusEqLocusEquiv p ε t ht).symm x : Localization.Away t) =
      frobeniusToBCrisAway p ε t ht x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- The image of the Frobenius-fixed subring of `Localization.Away t` under
`Localization.awayMap (toBMaxPlus p ε) t` equals the Frobenius-fixed subring of
`Localization.Away (toBMaxPlus p ε t)`. -/
theorem map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BPrin (Localization.Away t) (φBPrin t))) :
    ((bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))).map
        (Localization.awayMap (toBMaxPlus p ε) t) =
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).map_eqLocus_id_eq_of_factor
    (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

end Away

end TauCeti.Perfectoid
