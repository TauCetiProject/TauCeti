/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Subring.EqLocus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison

/-!
# Frobenius-fixed subrings of the crystalline and maximal plus period rings

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The Frobenius endomorphisms of
`A_cris` and `A_max` are the two composites of the comparison map `toAMax : A_cris → A_max` and the
Frobenius factorization `frobeniusToACris : A_max → A_cris`. By `RingHom.eqLocusIdEquivOfFactor`
these maps restrict to inverse isomorphisms between the subrings of elements fixed by Frobenius. The
same holds for `B⁺_cris` and `B⁺_max`. Injectivity of the comparison maps is not needed.

## Main definitions

* `aMaxFrobeniusEqLocusEquiv p R`: the isomorphism `A_cris^{φ=1} ≃+* A_max^{φ=1}`.
* `bMaxPlusFrobeniusEqLocusEquiv p R`: the isomorphism `(B⁺_cris)^{φ=1} ≃+* (B⁺_max)^{φ=1}`.

## Main results

* `map_aCrisFrobeniusEqLocus_toAMax`, `map_bCrisPlusFrobeniusEqLocus_toBMaxPlus`: the images of the
  fixed subrings under the comparison maps are the fixed subrings.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.
-/

public noncomputable section

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "A_cris^φ" =>
  RingHom.eqLocus (ACris.frobenius p R : ACris p R →+* ACris p R)
    (RingHom.id (ACris p R))
local notation "A_max^φ" =>
  RingHom.eqLocus (AMax.frobenius p R : AMax p R →+* AMax p R)
    (RingHom.id (AMax p R))
local notation "B⁺_cris^φ" =>
  RingHom.eqLocus (BCrisPlus.frobenius p R : BCrisPlus p R →+* BCrisPlus p R)
    (RingHom.id (BCrisPlus p R))
local notation "B⁺_max^φ" =>
  RingHom.eqLocus (BMaxPlus.frobenius p R : BMaxPlus p R →+* BMaxPlus p R)
    (RingHom.id (BMaxPlus p R))

/-- The maps `toAMax` and `frobeniusToACris` restrict to inverse ring isomorphisms
`A_cris^{φ=1} ≃+* A_max^{φ=1}`. -/
def aMaxFrobeniusEqLocusEquiv : A_cris^φ ≃+* A_max^φ :=
  (toAMax p R : ACris p R →+* AMax p R).eqLocusIdEquivOfFactor
    (frobeniusToACris p R : AMax p R →+* ACris p R)
    (RingHom.ext (toAMax_frobeniusToACris p)) (RingHom.ext (frobeniusToACris_toAMax p))

variable {R} in
/-- The isomorphism of Frobenius-fixed subrings is given by `toAMax`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_apply (x : A_cris^φ) :
    (aMaxFrobeniusEqLocusEquiv p R x : AMax p R) = toAMax p R x :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ x

variable {R} in
/-- The inverse isomorphism of Frobenius-fixed subrings is given by `frobeniusToACris`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_symm_apply (y : A_max^φ) :
    ((aMaxFrobeniusEqLocusEquiv p R).symm y : ACris p R) = frobeniusToACris p R y :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ y

/-- The image under `toAMax` of the Frobenius-fixed subring of `A_cris` is that of `A_max`. -/
theorem map_aCrisFrobeniusEqLocus_toAMax :
    (A_cris^φ).map (toAMax p R : ACris p R →+* AMax p R) = A_max^φ :=
  (toAMax p R : ACris p R →+* AMax p R).map_eqLocus_id_eq_of_factor
    (frobeniusToACris p R : AMax p R →+* ACris p R)
    (RingHom.ext (toAMax_frobeniusToACris p)) (RingHom.ext (frobeniusToACris_toAMax p))

/-- The maps `toBMaxPlus` and `frobeniusToBCrisPlus` restrict to inverse ring isomorphisms
`(B⁺_cris)^{φ=1} ≃+* (B⁺_max)^{φ=1}`. -/
def bMaxPlusFrobeniusEqLocusEquiv : B⁺_cris^φ ≃+* B⁺_max^φ :=
  (toBMaxPlus p R : BCrisPlus p R →+* BMaxPlus p R).eqLocusIdEquivOfFactor
    (frobeniusToBCrisPlus p R : BMaxPlus p R →+* BCrisPlus p R)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p))

variable {R} in
/-- The isomorphism of Frobenius-fixed subrings is given by `toBMaxPlus`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_apply (x : B⁺_cris^φ) :
    (bMaxPlusFrobeniusEqLocusEquiv p R x : BMaxPlus p R) = toBMaxPlus p R x :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ x

variable {R} in
/-- The inverse isomorphism of Frobenius-fixed subrings is given by `frobeniusToBCrisPlus`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply (y : B⁺_max^φ) :
    ((bMaxPlusFrobeniusEqLocusEquiv p R).symm y : BCrisPlus p R) = frobeniusToBCrisPlus p R y :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ y

/-- The image under `toBMaxPlus` of the Frobenius-fixed subring of `B⁺_cris` is that of
`B⁺_max`. -/
theorem map_bCrisPlusFrobeniusEqLocus_toBMaxPlus :
    (B⁺_cris^φ).map (toBMaxPlus p R : BCrisPlus p R →+* BMaxPlus p R) = B⁺_max^φ :=
  (toBMaxPlus p R : BCrisPlus p R →+* BMaxPlus p R).map_eqLocus_id_eq_of_factor
    (frobeniusToBCrisPlus p R : BMaxPlus p R →+* BCrisPlus p R)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p))

end TauCeti.Perfectoid.Canonical
