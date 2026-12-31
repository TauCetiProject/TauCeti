/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer.Factor
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison.Basic

/-!
# Frobenius-fixed subalgebras of the crystalline and maximal plus period rings

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The Frobenius endomorphisms of
`A_cris` and `A_max` are the two composites of the comparison map `toAMax : A_cris → A_max` and the
Frobenius factorization `frobeniusToACris : A_max → A_cris`. By `AlgHom.equalizerIdEquivOfFactor`
these maps restrict to inverse isomorphisms between the `ℤ_p`-subalgebras of elements fixed by
Frobenius. The same holds for `B⁺_cris` and `B⁺_max` over `ℚ_p`. Injectivity of the comparison maps
is not needed.

## Main definitions

* `aMaxFrobeniusEqualizerEquiv p R`: the isomorphism `A_cris^{φ=1} ≃ₐ[ℤ_[p]] A_max^{φ=1}`.
* `bMaxPlusFrobeniusEqualizerEquiv p R`: the isomorphism `(B⁺_cris)^{φ=1} ≃ₐ[ℚ_[p]] (B⁺_max)^{φ=1}`.

## Main results

* `map_aCrisFrobeniusEqualizer_toAMax`, `map_bCrisPlusFrobeniusEqualizer_toBMaxPlus`: the images of
  the fixed subalgebras under the comparison maps are the fixed subalgebras.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.
-/

public noncomputable section

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "A_cris^φ" => AlgHom.equalizer (ACris.frobenius p R) (AlgHom.id ℤ_[p] (ACris p R))
local notation "A_max^φ" => AlgHom.equalizer (AMax.frobenius p R) (AlgHom.id ℤ_[p] (AMax p R))
local notation "B⁺_cris^φ" =>
  AlgHom.equalizer (BCrisPlus.frobenius p R) (AlgHom.id ℚ_[p] (BCrisPlus p R))
local notation "B⁺_max^φ" =>
  AlgHom.equalizer (BMaxPlus.frobenius p R) (AlgHom.id ℚ_[p] (BMaxPlus p R))

/-- The maps `toAMax` and `frobeniusToACris` restrict to inverse isomorphisms of `ℤ_p`-algebras
`A_cris^{φ=1} ≃ A_max^{φ=1}`. -/
def aMaxFrobeniusEqualizerEquiv : A_cris^φ ≃ₐ[ℤ_[p]] A_max^φ :=
  AlgHom.equalizerIdEquivOfFactor ((toAMax p R).restrictScalars ℤ_[p]) (frobeniusToACris p R)
    (toAMax_frobeniusToACris p) (frobeniusToACris_toAMax p)

variable {R} in
/-- The isomorphism of Frobenius-fixed subalgebras is given by `toAMax`. -/
@[simp]
theorem coe_aMaxFrobeniusEqualizerEquiv_apply (x : A_cris^φ) :
    (aMaxFrobeniusEqualizerEquiv p R x : AMax p R) = toAMax p R x :=
  AlgHom.coe_equalizerIdEquivOfFactor_apply _ _ _ _ x

variable {R} in
/-- The inverse isomorphism of Frobenius-fixed subalgebras is given by `frobeniusToACris`. -/
@[simp]
theorem coe_aMaxFrobeniusEqualizerEquiv_symm_apply (y : A_max^φ) :
    ((aMaxFrobeniusEqualizerEquiv p R).symm y : ACris p R) = frobeniusToACris p R y :=
  AlgHom.coe_equalizerIdEquivOfFactor_symm_apply _ _ _ _ y

/-- The image under `toAMax` of the Frobenius-fixed subalgebra of `A_cris` is that of `A_max`. -/
theorem map_aCrisFrobeniusEqualizer_toAMax :
    (A_cris^φ).map ((toAMax p R).restrictScalars ℤ_[p]) = A_max^φ :=
  AlgHom.map_equalizer_id_eq_of_factor _ (frobeniusToACris p R) (toAMax_frobeniusToACris p)
    (frobeniusToACris_toAMax p)

/-- The maps `toBMaxPlus` and `frobeniusToBCrisPlus` restrict to inverse isomorphisms of
`ℚ_p`-algebras `(B⁺_cris)^{φ=1} ≃ (B⁺_max)^{φ=1}`. -/
def bMaxPlusFrobeniusEqualizerEquiv : B⁺_cris^φ ≃ₐ[ℚ_[p]] B⁺_max^φ :=
  AlgHom.equalizerIdEquivOfFactor (toBMaxPlus p R) (frobeniusToBCrisPlus p R)
    (toBMaxPlus_frobeniusToBCrisPlus p) (frobeniusToBCrisPlus_toBMaxPlus p)

variable {R} in
/-- The isomorphism of Frobenius-fixed subalgebras is given by `toBMaxPlus`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqualizerEquiv_apply (x : B⁺_cris^φ) :
    (bMaxPlusFrobeniusEqualizerEquiv p R x : BMaxPlus p R) = toBMaxPlus p R x :=
  AlgHom.coe_equalizerIdEquivOfFactor_apply _ _ _ _ x

variable {R} in
/-- The inverse isomorphism of Frobenius-fixed subalgebras is given by `frobeniusToBCrisPlus`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqualizerEquiv_symm_apply (y : B⁺_max^φ) :
    ((bMaxPlusFrobeniusEqualizerEquiv p R).symm y : BCrisPlus p R) = frobeniusToBCrisPlus p R y :=
  AlgHom.coe_equalizerIdEquivOfFactor_symm_apply _ _ _ _ y

/-- The image under `toBMaxPlus` of the Frobenius-fixed subalgebra of `B⁺_cris` is that of
`B⁺_max`. -/
theorem map_bCrisPlusFrobeniusEqualizer_toBMaxPlus :
    (B⁺_cris^φ).map (toBMaxPlus p R) = B⁺_max^φ :=
  AlgHom.map_equalizer_id_eq_of_factor _ (frobeniusToBCrisPlus p R)
    (toBMaxPlus_frobeniusToBCrisPlus p) (frobeniusToBCrisPlus_toBMaxPlus p)

end TauCeti.Perfectoid
