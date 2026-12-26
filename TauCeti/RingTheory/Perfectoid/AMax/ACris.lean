/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.AMax

import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Comparison between `A_cris` and `A_max`

For a perfect ring `S` of characteristic `p`, an element `ε : S`, and
`ξ = TauCeti.Perfectoid.xi p ε`, this file constructs the canonical comparison maps between the
principal Fontaine divided-power envelope `periodPDEnvelope p (WittVector p S) ξ` (and its
`p`-adic completion `periodPDEnvelopeCompletion`) and Colmez's period rings
`AMaxPre p ε`, `AMax p ε`, and `BMaxPlus p ε`. Here `A_cris` denotes the principal presentation
and `B_cris⁺` its localization at p.

Because `(p ^ n / n!) ∈ ℤ_[p]` (`PadicInt.dividedPowers p`), every divided-power generator
`ξ ^ n / n! = (p ^ n / n!) * (ξ / p) ^ n` lies in `AMaxPre p ε = W(S)[ξ/p]`, yielding an injective
inclusion `toAMaxPre`, which extends to a `W(S)`-algebra map `toAMax : A_cris →ₐ[W(S)] A_max` on
`p`-adic completions (injectivity of `toAMax` is not proved here). Conversely, since
`φ(ξ) ∈ p · periodPDEnvelope` (`periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast`),
Frobenius on `AMaxPre`, `AMax`, and `BMaxPlus` factors through `toAMaxPre`, `toAMax`, and
`toBMaxPlus` via `frobeniusToACrisPre`, `frobeniusToACrisPrincipal`, and
`frobeniusToBCrisPlusPrincipal`, giving
the Frobenius-image inclusions `φ(A_max) ⊆ ι(A_cris)` and `φ(B⁺_max) ⊆ ι(B_cris⁺)`.

## Main definitions and results

* `TauCeti.Perfectoid.coe_dp_eq_dpow_mul_xiDivP_pow`,
  `TauCeti.Perfectoid.periodPDEnvelope_le_aMaxPre`, `TauCeti.Perfectoid.toAMaxPre`,
  `TauCeti.Perfectoid.coe_toAMaxPre`, `TauCeti.Perfectoid.toAMaxPre_injective`,
  `TauCeti.Perfectoid.toAMaxPre_dp`: the `W(S)`-algebra inclusion
  `periodPDEnvelope p (WittVector p S) (xi p ε) ≤ AMaxPre p ε` with the explicit formula
  `ξ ^ n / n! ↦ (p ^ n / n!) * (ξ / p) ^ n`.
* `TauCeti.Perfectoid.frobenius_mem_periodPDEnvelope`, `TauCeti.Perfectoid.frobeniusToACrisPre`,
  `TauCeti.Perfectoid.toAMaxPre_frobeniusToACrisPre`,
  `TauCeti.Perfectoid.frobeniusToACrisPre_toAMaxPre`, `TauCeti.Perfectoid.frobenius_toAMaxPre`:
  factorization of `AMaxPre.frobenius` through `toAMaxPre` and Frobenius compatibility.
* `TauCeti.Perfectoid.toAMax`, `TauCeti.Perfectoid.toAMax_of`, `TauCeti.Perfectoid.toAMax_dp`,
  `TauCeti.Perfectoid.toAMax_unique`: the completed `W(S)`-algebra comparison map
  `A_cris →ₐ[W(S)] A_max` and its uniqueness on Witt vectors.
* `TauCeti.Perfectoid.frobeniusToACrisPrincipal`, `TauCeti.Perfectoid.frobeniusToACrisPrincipal_of`,
  `TauCeti.Perfectoid.frobeniusToACrisPrincipal_unique`,
  `TauCeti.Perfectoid.toAMax_frobeniusToACrisPrincipal`,
  `TauCeti.Perfectoid.frobeniusToACrisPrincipal_toAMax`, `TauCeti.Perfectoid.frobenius_toAMax`,
  `TauCeti.Perfectoid.range_frobenius_subset_range_toAMax`: factorization of `AMax.frobenius`
  through `toAMax`, uniqueness, Frobenius compatibility, and `φ(A_max) ⊆ ι(A_cris)`.
* When `xi p e` generates `ker θ`, `frobeniusToACris` and `frobeniusToBCrisPlus` factor
  Frobenius through `ACris p R` and `BCrisPlus p R` via the inverse of `ACris.presentation`
  and its localization. The theorem `frobeniusToBCrisPlus_algebraMap` relates the two maps.
* `TauCeti.Perfectoid.toBMaxPlus`, `TauCeti.Perfectoid.toBMaxPlus_algebraMap`,
  `TauCeti.Perfectoid.toBMaxPlus_invSelf`, `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal_algebraMap`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal_invSelf`,
  `TauCeti.Perfectoid.toBMaxPlus_frobeniusToBCrisPlusPrincipal`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal_toBMaxPlus`,
  `TauCeti.Perfectoid.frobenius_toBMaxPlus`,
  `TauCeti.Perfectoid.range_frobenius_subset_range_toBMaxPlus`: rationalized comparison
  `B_cris⁺ →+* B⁺_max`, Frobenius compatibility, and `φ(B⁺_max) ⊆ ι(B_cris⁺)`.
* `TauCeti.Perfectoid.frobeniusToACrisPrincipal_algebraMap_padicInt`,
  `TauCeti.Perfectoid.toBMaxPlus_algebraMap_padicInt`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal_algebraMap_padicInt`:
  the comparison maps and Frobenius factorizations fix `ℤ_p`.
* `TauCeti.Perfectoid.toBMaxPlus_algebraMap_padic`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal_algebraMap_padic`: for an untilt `O`, the maps
  `B⁺_cris → B⁺_max` and `B⁺_max → B⁺_cris` fix `ℚ_p`.
* `TauCeti.Perfectoid.ACris.toAMax` and `TauCeti.Perfectoid.BCrisPlus.toBMaxPlus`:
  comparisons from the canonical crystalline carriers, with Frobenius round-trip laws
  for the canonical maps.
* `TauCeti.Perfectoid.toAMaxPre_mapPeriodPDEnvelope`,
  `TauCeti.Perfectoid.toAMax_mapPeriodPDEnvelopeCompletion`: naturality of `toAMaxPre` and `toAMax`
  in ring homomorphisms `σ : W(S) →+* W(S')` with `ξ' ∣ σ ξ`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §§4–5.
-/

public section

open _root_.WittVector DividedPowers Ideal Nat

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] (ε : S)

local notation "W" => WittVector p S
local notation "D" => periodPDEnvelope p (WittVector p S) (xi p ε)
local notation "Dhat" => periodPDEnvelopeCompletion p (WittVector p S) (xi p ε)

/-- In `W(S)[1/p]`, the divided power `ξ ^ n / n!` equals `(p ^ n / n!) * (ξ / p) ^ n`. -/
theorem coe_dp_eq_dpow_mul_xiDivP_pow (n : ℕ) :
    (periodPDEnvelope.dp p W (xi p ε) n : Localization.Away (p : W)) =
      algebraMap ℤ_[p] (Localization.Away (p : W))
          ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        (AMaxPre.xiDivP p ε : Localization.Away (p : W)) ^ n := by
  apply (PadicInt.isUnit_factorial_localizationAway p W n).mul_left_cancel
  have hc : (n ! : ℤ_[p]) * (PadicInt.dividedPowers p).dpow n (p : ℤ_[p]) = (p : ℤ_[p]) ^ n :=
    DividedPowers.factorial_mul_dpow_eq_pow (PadicInt.dividedPowers p)
      (Ideal.mem_span_singleton_self (p : ℤ_[p]))
  have hmul : (n ! : Localization.Away (p : W)) *
      algebraMap ℤ_[p] (Localization.Away (p : W))
        ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) =
      (p : Localization.Away (p : W)) ^ n := by
    rw [← map_natCast (algebraMap ℤ_[p] (Localization.Away (p : W))), ← map_mul, hc, map_pow,
      map_natCast]
  have hdp : (n ! : Localization.Away (p : W)) *
      (periodPDEnvelope.dp p W (xi p ε) n : Localization.Away (p : W)) =
      algebraMap W (Localization.Away (p : W)) (xi p ε) ^ n := by
    have h := congrArg (D).val (periodPDEnvelope.factorial_mul_dp p W (xi p ε) n)
    simpa only [map_mul, map_natCast, map_pow, Subalgebra.coe_val,
      Subalgebra.coe_algebraMap] using h
  have hxi : (p : Localization.Away (p : W)) * (AMaxPre.xiDivP p ε : Localization.Away (p : W)) =
      algebraMap W (Localization.Away (p : W)) (xi p ε) := by
    have h := congrArg (AMaxPre p ε).val (AMaxPre.natCast_mul_xiDivP p ε)
    simpa only [map_mul, map_natCast, Subalgebra.coe_val, Subalgebra.coe_algebraMap] using h
  rw [hdp, ← mul_assoc, hmul, ← mul_pow, hxi]

/-- Every divided-power generator `ξ ^ n / n!` lies in `AMaxPre p ε = W(S)[ξ/p]`, since
`p ^ n / n! ∈ ℤ_[p]`. -/
theorem periodPDEnvelope_le_aMaxPre : D ≤ AMaxPre p ε := by
  rw [periodPDEnvelope_le_iff]
  intro n
  rw [← periodPDEnvelope.coe_dp p W (xi p ε) n, coe_dp_eq_dpow_mul_xiDivP_pow p ε n,
    IsScalarTower.algebraMap_apply ℤ_[p] W (Localization.Away (p : W))]
  exact mul_mem (algebraMap_mem (AMaxPre p ε) _) (pow_mem (AMaxPre.xiDivP p ε).property n)

/-- Canonical `W(S)`-algebra inclusion
`periodPDEnvelope p (WittVector p S) (xi p ε) →ₐ[W(S)] AMaxPre p ε`. -/
noncomputable def toAMaxPre : D →ₐ[W] AMaxPre p ε :=
  Subalgebra.inclusion (periodPDEnvelope_le_aMaxPre p ε)

/-- `toAMaxPre` commutes with the coercions into `W(S)[1/p]`. -/
@[simp]
theorem coe_toAMaxPre (x : D) :
    ((toAMaxPre p ε x : AMaxPre p ε) : Localization.Away (p : W)) = x := by
  simp [toAMaxPre]

/-- `toAMaxPre` is injective. -/
theorem toAMaxPre_injective : Function.Injective (toAMaxPre p ε) :=
  Subalgebra.inclusion_injective (periodPDEnvelope_le_aMaxPre p ε)

/-- Explicit formula `toAMaxPre (ξ ^ n / n!) = (p ^ n / n!) * (ξ / p) ^ n`. -/
@[simp]
theorem toAMaxPre_dp (n : ℕ) :
    toAMaxPre p ε (periodPDEnvelope.dp p W (xi p ε) n) =
      algebraMap ℤ_[p] (AMaxPre p ε) ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        AMaxPre.xiDivP p ε ^ n := by
  ext
  simp only [coe_toAMaxPre, Subalgebra.coe_mul, Subalgebra.coe_pow]
  rw [IsScalarTower.algebraMap_apply ℤ_[p] W (AMaxPre p ε), Subalgebra.coe_algebraMap,
    ← IsScalarTower.algebraMap_apply ℤ_[p] W (Localization.Away (p : W))]
  exact coe_dp_eq_dpow_mul_xiDivP_pow p ε n

/-- For every `y ∈ AMaxPre p ε`, `AMaxPre.frobenius p ε y` lies in `periodPDEnvelope`. -/
theorem frobenius_mem_periodPDEnvelope (y : AMaxPre p ε) :
    ((AMaxPre.frobenius p ε y : AMaxPre p ε) : Localization.Away (p : W)) ∈ D := by
  have hxi : ((AMaxPre.frobenius p ε (AMaxPre.xiDivP p ε) : AMaxPre p ε) :
      Localization.Away (p : W)) ∈ D := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      (periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast p W (xi p ε)
        (WittVector.frobenius (p := p) (R := S)) (WittVector.isFrobeniusLift_frobenius p S))
    have hzeq : AMaxPre.frobenius p ε (AMaxPre.xiDivP p ε) = toAMaxPre p ε z :=
      AMaxPre.isSMulRegular_natCast p ε <| by
        have hmul : (p : AMaxPre p ε) * AMaxPre.frobenius p ε (AMaxPre.xiDivP p ε) =
            (p : AMaxPre p ε) * toAMaxPre p ε z := by
          have hmap := congrArg (toAMaxPre p ε) hz
          simp only [map_mul, map_natCast, AlgHom.commutes] at hmap
          simp [xiTilde_eq, WittVector.frobeniusEquiv_apply, hmap]
        exact hmul
    simpa only [hzeq, coe_toAMaxPre] using z.property
  let T : Subalgebra W (Localization.Away (p : W)) :=
    { ((D).toSubring.comap (Localization.awayNatCastMap p
        (WittVector.frobenius (p := p) (R := S)))) with
      algebraMap_mem' := fun a ↦ by
        rw [Subring.mem_carrier, Subring.mem_comap, Localization.awayNatCastMap_algebraMap]
        exact algebraMap_mem D (WittVector.frobenius a) }
  have hsub : AMaxPre p ε ≤ T := by
    rw [AMaxPre, Ideal.affineBlowup_span_pair_eq_adjoin, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe]
    simpa only [T, Subalgebra.mem_mk, Subring.mem_toSubsemiring, Subring.mem_comap,
      Subalgebra.mem_toSubring, ← AMaxPre.coe_xiDivP, ← AMaxPre.coe_frobenius] using hxi
  have hy : (y : Localization.Away (p : W)) ∈ T := hsub y.property
  simpa only [T, Subalgebra.mem_mk, Subring.mem_toSubsemiring, Subring.mem_comap,
    Subalgebra.mem_toSubring, ← AMaxPre.coe_frobenius] using hy

/-- Factorization of `AMaxPre.frobenius` through `toAMaxPre`, using
`φ(ξ) ∈ p · periodPDEnvelope`. -/
noncomputable def frobeniusToACrisPre : AMaxPre p ε →+* D :=
  ((AMaxPre p ε).val.toRingHom.comp (AMaxPre.frobenius p ε)).codRestrict
    (D).toSubring (frobenius_mem_periodPDEnvelope p ε)

/-- `toAMaxPre ∘ frobeniusToACrisPre = AMaxPre.frobenius`. -/
@[simp]
theorem toAMaxPre_frobeniusToACrisPre (y : AMaxPre p ε) :
    toAMaxPre p ε (frobeniusToACrisPre p ε y) = AMaxPre.frobenius p ε y :=
  Subtype.ext (by simp [frobeniusToACrisPre])

/-- `frobeniusToACrisPre ∘ toAMaxPre = periodPDEnvelope.wittFrobenius`. -/
@[simp]
theorem frobeniusToACrisPre_toAMaxPre (x : D) :
    frobeniusToACrisPre p ε (toAMaxPre p ε x) = periodPDEnvelope.wittFrobenius p S (xi p ε) x := by
  have h : (frobeniusToACrisPre p ε).comp (toAMaxPre p ε).toRingHom =
      periodPDEnvelope.wittFrobenius p S (xi p ε) := by
    apply periodPDEnvelope.ringHom_ext p W (xi p ε)
      (Subalgebra.isSMulRegular_factorial_localizationAway p _)
    intro a
    apply toAMaxPre_injective p ε
    simp [WittVector.frobeniusEquiv_apply]
  exact RingHom.congr_fun h x

/-- `toAMaxPre` intertwines `periodPDEnvelope.wittFrobenius` with `AMaxPre.frobenius`. -/
theorem frobenius_toAMaxPre (x : D) :
    AMaxPre.frobenius p ε (toAMaxPre p ε x) =
      toAMaxPre p ε (periodPDEnvelope.wittFrobenius p S (xi p ε) x) := by
  rw [← frobeniusToACrisPre_toAMaxPre, toAMaxPre_frobeniusToACrisPre]

/-- Canonical `p`-adically completed `W(S)`-algebra comparison map
`toAMax : periodPDEnvelopeCompletion p (WittVector p S) (xi p ε) →ₐ[W(S)] AMax p ε`. -/
noncomputable def toAMax : Dhat →ₐ[W] AMax p ε :=
  AdicCompletion.mapₐ (toAMaxPre p ε) Ideal.span_natCast_le_comap

/-- `toAMax` agrees with `toAMaxPre` on the uncompleted envelope. -/
@[simp]
theorem toAMax_of (x : D) :
    toAMax p ε (algebraMap D Dhat x) =
      algebraMap (AMaxPre p ε) (AMax p ε) (toAMaxPre p ε x) :=
  AdicCompletion.mapₐ_of (toAMaxPre p ε) Ideal.span_natCast_le_comap x

/-- Explicit formula `toAMax (ξ ^ n / n!) = (p ^ n / n!) * (ξ / p) ^ n` in `A_max`. -/
theorem toAMax_dp (n : ℕ) :
    toAMax p ε (algebraMap D Dhat (periodPDEnvelope.dp p W (xi p ε) n)) =
      algebraMap ℤ_[p] (AMax p ε) ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        AMax.xiDivP p ε ^ n := by
  rw [toAMax_of, toAMaxPre_dp, map_mul, map_pow, AMax.algebraMap_xiDivP,
    ← IsScalarTower.algebraMap_apply ℤ_[p] (AMaxPre p ε) (AMax p ε)]

/-- The comparison is determined by its restriction to Witt vectors. -/
theorem toAMax_unique (g : Dhat →+* AMax p ε)
    (hg : ∀ a : W, g (algebraMap W Dhat a) = algebraMap W (AMax p ε) a) :
    g = (toAMax p ε).toRingHom := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p
    (AMax.isSMulRegular_natCast p ε)
  exact fun a ↦ (hg a).trans ((toAMax p ε).commutes a).symm

/-- Completed factorization of `AMax.frobenius` through the principal crystalline ring. -/
noncomputable def frobeniusToACrisPrincipal : AMax p ε →+* Dhat :=
  AdicCompletion.liftOfComplete (J := Ideal.span {(p : Dhat)})
    ((algebraMap D Dhat).comp (frobeniusToACrisPre p ε))
    (Ideal.map_span_natCast _ p).le

/-- `frobeniusToACrisPrincipal` agrees with `frobeniusToACrisPre` on `AMaxPre p ε`. -/
@[simp]
theorem frobeniusToACrisPrincipal_of (y : AMaxPre p ε) :
    frobeniusToACrisPrincipal p ε (algebraMap (AMaxPre p ε) (AMax p ε) y) =
      algebraMap D Dhat (frobeniusToACrisPre p ε y) :=
  AdicCompletion.liftOfComplete_algebraMap _ _ y

/-- `toAMax ∘ frobeniusToACrisPrincipal = AMax.frobenius`. -/
@[simp]
theorem toAMax_frobeniusToACrisPrincipal (y : AMax p ε) :
    toAMax p ε (frobeniusToACrisPrincipal p ε y) = AMax.frobenius p ε y := by
  have h : (toAMax p ε).toRingHom.comp (frobeniusToACrisPrincipal p ε) = AMax.frobenius p ε := by
    apply AMax.ringHom_ext
    · intro a
      simp [IsScalarTower.algebraMap_apply W (AMaxPre p ε) (AMax p ε)]
    · simp [← AMax.algebraMap_xiDivP]
  exact RingHom.congr_fun h y

/-- `frobeniusToACrisPrincipal ∘ toAMax = periodPDEnvelopeCompletion.wittFrobenius`. -/
@[simp]
theorem frobeniusToACrisPrincipal_toAMax (x : Dhat) :
    frobeniusToACrisPrincipal p ε (toAMax p ε x) =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) x := by
  have h : (frobeniusToACrisPrincipal p ε).comp (toAMax p ε).toRingHom =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) := by
    apply periodPDEnvelopeCompletion.wittFrobenius_unique
    intro y
    simp
  exact RingHom.congr_fun h x

/-- The Frobenius factorization is determined on Witt vectors. -/
theorem frobeniusToACrisPrincipal_unique (g : AMax p ε →+* Dhat)
    (hg : ∀ a : W, g (algebraMap W (AMax p ε) a) = algebraMap W Dhat (WittVector.frobenius a)) :
    g = frobeniusToACrisPrincipal p ε := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway (AMaxPre p ε) p
    (periodPDEnvelopeCompletion.isSMulRegular_natCast p W (xi p ε))
  intro a
  rw [hg, ← (toAMax p ε).commutes, frobeniusToACrisPrincipal_toAMax]
  simp

/-- `toAMax` intertwines `periodPDEnvelopeCompletion.wittFrobenius` with `AMax.frobenius`. -/
theorem frobenius_toAMax (x : Dhat) :
    AMax.frobenius p ε (toAMax p ε x) =
      toAMax p ε (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) x) := by
  rw [← frobeniusToACrisPrincipal_toAMax, toAMax_frobeniusToACrisPrincipal]

/-- The Frobenius-image inclusion `φ(A_max) ⊆ ι(A_cris)`. -/
theorem range_frobenius_subset_range_toAMax :
    Set.range (AMax.frobenius p ε) ⊆ Set.range (toAMax p ε) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToACrisPrincipal p ε y, toAMax_frobeniusToACrisPrincipal p ε y⟩

/-- Rationalized comparison map `B_cris⁺ = A_cris[1/p] →+* B⁺_max = A_max[1/p]`. -/
noncomputable def toBMaxPlus : Localization.Away (p : Dhat) →+* BMaxPlus p ε :=
  Localization.awayNatCastMap p (toAMax p ε).toRingHom

/-- `toBMaxPlus` extends `toAMax` along `algebraMap`. -/
@[simp]
theorem toBMaxPlus_algebraMap (x : Dhat) :
    toBMaxPlus p ε (algebraMap Dhat (Localization.Away (p : Dhat)) x) =
      algebraMap (AMax p ε) (BMaxPlus p ε) (toAMax p ε x) :=
  Localization.awayNatCastMap_algebraMap p (toAMax p ε).toRingHom x

/-- `toBMaxPlus` sends `1 / p` to `1 / p`. -/
@[simp]
theorem toBMaxPlus_invSelf :
    toBMaxPlus p ε (IsLocalization.Away.invSelf (S := Localization.Away (p : Dhat)) (p : Dhat)) =
      IsLocalization.Away.invSelf (p : AMax p ε) :=
  Localization.awayNatCastMap_invSelf p (toAMax p ε).toRingHom

/-- Rationalized factorization `B⁺_max →+* B_cris⁺` of `BMaxPlus.frobenius`. -/
noncomputable def frobeniusToBCrisPlusPrincipal :
    BMaxPlus p ε →+* Localization.Away (p : Dhat) :=
  Localization.awayNatCastMap p (frobeniusToACrisPrincipal p ε)

/-- `frobeniusToBCrisPlusPrincipal` extends `frobeniusToACrisPrincipal` along `algebraMap`. -/
@[simp]
theorem frobeniusToBCrisPlusPrincipal_algebraMap (x : AMax p ε) :
    frobeniusToBCrisPlusPrincipal p ε (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap Dhat (Localization.Away (p : Dhat)) (frobeniusToACrisPrincipal p ε x) :=
  Localization.awayNatCastMap_algebraMap p (frobeniusToACrisPrincipal p ε) x

/-- `frobeniusToBCrisPlusPrincipal` sends `1 / p` to `1 / p`. -/
@[simp]
theorem frobeniusToBCrisPlusPrincipal_invSelf :
    frobeniusToBCrisPlusPrincipal p ε
        (IsLocalization.Away.invSelf (S := BMaxPlus p ε) (p : AMax p ε)) =
      IsLocalization.Away.invSelf (p : Dhat) :=
  Localization.awayNatCastMap_invSelf p (frobeniusToACrisPrincipal p ε)

/-- `toBMaxPlus ∘ frobeniusToBCrisPlusPrincipal = BMaxPlus.frobenius`. -/
@[simp]
theorem toBMaxPlus_frobeniusToBCrisPlusPrincipal (y : BMaxPlus p ε) :
    toBMaxPlus p ε (frobeniusToBCrisPlusPrincipal p ε y) = BMaxPlus.frobenius p ε y := by
  have h : (toBMaxPlus p ε).comp (frobeniusToBCrisPlusPrincipal p ε) = BMaxPlus.frobenius p ε := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε))
    ext x
    simp
  exact RingHom.congr_fun h y

/-- `frobeniusToBCrisPlusPrincipal ∘ toBMaxPlus` equals the localized
`periodPDEnvelopeCompletion.wittFrobenius`. -/
@[simp]
theorem frobeniusToBCrisPlusPrincipal_toBMaxPlus (x : Localization.Away (p : Dhat)) :
    frobeniusToBCrisPlusPrincipal p ε (toBMaxPlus p ε x) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) x := by
  have h : (frobeniusToBCrisPlusPrincipal p ε).comp (toBMaxPlus p ε) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : Dhat))
    ext y
    simp [Localization.awayNatCastMap_algebraMap]
  exact RingHom.congr_fun h x

/-- `toBMaxPlus` intertwines the localized `periodPDEnvelopeCompletion.wittFrobenius` with
`BMaxPlus.frobenius`. -/
theorem frobenius_toBMaxPlus (x : Localization.Away (p : Dhat)) :
    BMaxPlus.frobenius p ε (toBMaxPlus p ε x) =
      toBMaxPlus p ε
        (Localization.awayNatCastMap p
          (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) x) := by
  rw [← frobeniusToBCrisPlusPrincipal_toBMaxPlus, toBMaxPlus_frobeniusToBCrisPlusPrincipal]

/-- The rationalized Frobenius-image inclusion `φ(B⁺_max) ⊆ ι(B_cris⁺)`. -/
theorem range_frobenius_subset_range_toBMaxPlus :
    Set.range (BMaxPlus.frobenius p ε) ⊆ Set.range (toBMaxPlus p ε) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToBCrisPlusPrincipal p ε y, toBMaxPlus_frobeniusToBCrisPlusPrincipal p ε y⟩

/-- `frobeniusToACrisPrincipal` fixes the image of `ℤ_p`. -/
@[simp]
theorem frobeniusToACrisPrincipal_algebraMap_padicInt (a : ℤ_[p]) :
    frobeniusToACrisPrincipal p ε (algebraMap ℤ_[p] (AMax p ε) a) = algebraMap ℤ_[p] Dhat a :=
  RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
    ((frobeniusToACrisPrincipal p ε).comp (algebraMap ℤ_[p] (AMax p ε))) (algebraMap ℤ_[p] Dhat)) a

/-- `toBMaxPlus` fixes the image of `ℤ_p`. -/
@[simp]
theorem toBMaxPlus_algebraMap_padicInt (a : ℤ_[p]) :
    toBMaxPlus p ε (algebraMap ℤ_[p] (Localization.Away (p : Dhat)) a) =
      algebraMap ℤ_[p] (BMaxPlus p ε) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] Dhat (Localization.Away (p : Dhat)),
    toBMaxPlus_algebraMap, IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p S) Dhat,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- `frobeniusToBCrisPlusPrincipal` fixes the image of `ℤ_p`. -/
@[simp]
theorem frobeniusToBCrisPlusPrincipal_algebraMap_padicInt (a : ℤ_[p]) :
    frobeniusToBCrisPlusPrincipal p ε (algebraMap ℤ_[p] (BMaxPlus p ε) a) =
      algebraMap ℤ_[p] (Localization.Away (p : Dhat)) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (AMax p ε) (BMaxPlus p ε),
    frobeniusToBCrisPlusPrincipal_algebraMap, frobeniusToACrisPrincipal_algebraMap_padicInt,
    ← IsScalarTower.algebraMap_apply]

section Untilt

open scoped ACris

variable {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]

/-- The comparison map `B⁺_cris → B⁺_max` fixes the image of `ℚ_p`. -/
@[simp]
theorem toBMaxPlus_algebraMap_padic (ε : PreTilt O p) (c : ℚ_[p]) :
    toBMaxPlus p ε (algebraMap ℚ_[p] (BCrisPlus.Principal p (xi p ε)) c) =
      algebraMap ℚ_[p] (BMaxPlus p ε) c :=
  Localization.awayNatCastMap_algebraMap_of_isLocalization (R := ℤ_[p]) p
    (toAMax p ε).toRingHom ((toAMax p ε).restrictScalars ℤ_[p]).commutes c

/-- The Frobenius factorization `B⁺_max → B⁺_cris` fixes the image of `ℚ_p`. -/
@[simp]
theorem frobeniusToBCrisPlusPrincipal_algebraMap_padic (ε : PreTilt O p) (c : ℚ_[p]) :
    frobeniusToBCrisPlusPrincipal p ε (algebraMap ℚ_[p] (BMaxPlus p ε) c) =
      algebraMap ℚ_[p] (BCrisPlus.Principal p (xi p ε)) c :=
  Localization.awayNatCastMap_algebraMap_of_isLocalization (R := ℤ_[p]) p
    (frobeniusToACrisPrincipal p ε) (frobeniusToACrisPrincipal_algebraMap_padicInt p ε) c

end Untilt

section CrystallineCarrier

open scoped ACris

variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] {e : PreTilt R p}
  (he : RingHom.ker (fontaineTheta R p) = span {xi p e})

/-- The comparison from the canonical crystalline ring to the maximal ring of the chart `e`. -/
noncomputable def ACris.toAMax : ACris p R →ₐ[WittVector p (PreTilt R p)] AMax p e :=
  (Perfectoid.toAMax p e).comp (ACris.presentation p he).toAlgHom

/-- The comparison is the principal comparison after the presentation equivalence. -/
theorem ACris.toAMax_def (x : ACris p R) :
    ACris.toAMax p he x = Perfectoid.toAMax p e (ACris.presentation p he x) :=
  (rfl)

@[simp]
theorem ACris.toAMax_algebraMap_padicInt (a : ℤ_[p]) :
    ACris.toAMax p he (algebraMap ℤ_[p] (ACris p R) a) = algebraMap ℤ_[p] (AMax p e) a :=
  ((ACris.toAMax p he).restrictScalars ℤ_[p]).commutes a

/-- On the uncompleted envelope the comparison is the principal inclusion in the chart. -/
@[simp]
theorem ACris.toAMax_of (x : periodPDEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p))) :
    ACris.toAMax p he (algebraMap (periodPDEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p)))
      (ACris p R) x) = algebraMap (AMaxPre p e) (AMax p e)
        (toAMaxPre p e (periodPDEnvelopeOfIdeal.presentation p he x)) := by
  rw [ACris.toAMax_def, ACris.presentation_of, Perfectoid.toAMax_of]

/-- The comparison sends the divided powers of the chart generator to
`(p^n / n!) * (ξ / p)^n`. -/
theorem ACris.toAMax_dp (n : ℕ) :
    ACris.toAMax p he (algebraMap (periodPDEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p)))
      (ACris p R) (periodPDEnvelopeOfIdeal.inclusion p _
        ⟨xi p e, RingHom.mem_ker.mpr (PreTilt.fontaineTheta_xi_eq_zero_of_ker he)⟩
        (periodPDEnvelope.dp p _ (xi p e) n))) =
      algebraMap ℤ_[p] (AMax p e) ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        AMax.xiDivP p e ^ n := by
  rw [ACris.toAMax_def, ACris.presentation_of]
  rw [← Perfectoid.toAMax_dp]
  congr 2
  exact Subtype.ext ((periodPDEnvelopeOfIdeal.coe_presentation p he _).trans
    (periodPDEnvelopeOfIdeal.coe_inclusion p _
      ⟨xi p e, RingHom.mem_ker.mpr (PreTilt.fontaineTheta_xi_eq_zero_of_ker he)⟩ _))

/-- The comparison is determined by its restriction to Witt vectors. -/
theorem ACris.toAMax_unique (g : ACris p R →+* AMax p e)
    (hg : ∀ a : WittVector p (PreTilt R p),
      g (algebraMap _ (ACris p R) a) = algebraMap _ (AMax p e) a) :
    g = (ACris.toAMax p he).toRingHom := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway
    (periodPDEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p))) p (AMax.isSMulRegular_natCast p e)
  exact fun a ↦ (hg a).trans ((ACris.toAMax p he).commutes a).symm

/-- The comparison from the canonical rational crystalline plus ring to the maximal plus ring. -/
noncomputable def BCrisPlus.toBMaxPlus : BCrisPlus p R →+* BMaxPlus p e :=
  (Perfectoid.toBMaxPlus p e).comp (BCrisPlus.presentation p he).toRingHom

/-- The rational comparison is the principal comparison after the rational presentation. -/
theorem BCrisPlus.toBMaxPlus_def (x : BCrisPlus p R) :
    BCrisPlus.toBMaxPlus p he x = Perfectoid.toBMaxPlus p e (BCrisPlus.presentation p he x) :=
  (rfl)

/-- The comparison on plus carriers extends the integral comparison. -/
@[simp]
theorem BCrisPlus.toBMaxPlus_algebraMap (x : ACris p R) :
    BCrisPlus.toBMaxPlus p he (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap (AMax p e) (BMaxPlus p e) (ACris.toAMax p he x) := by
  rw [BCrisPlus.toBMaxPlus_def, BCrisPlus.presentation_algebraMap,
    Perfectoid.toBMaxPlus_algebraMap, ACris.toAMax_def]

section Theta

variable (hp : IsRegular (p : R))
  (hreg : IsSMulRegular (WittVector p (PreTilt R p) ⧸
    Ideal.span {(p : WittVector p (PreTilt R p))}) (xi p e))

/-- The integral comparison preserves Fontaine's augmentation. -/
theorem ACris.theta_toAMax (x : ACris p R) :
    AMax.theta p e hreg (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) (ACris.toAMax p he x) =
      ACris.theta p hp x :=
  RingHom.congr_fun (ACris.theta_unique p hp
    ((AMax.theta p e hreg (PreTilt.fontaineTheta_xi_eq_zero_of_ker he)).comp
      (ACris.toAMax p he).toRingHom) (fun a ↦ by simp)) x

/-- The rational comparison preserves Fontaine's augmentation. -/
theorem BCrisPlus.theta_toBMaxPlus (x : BCrisPlus p R) :
    BMaxPlus.theta p e hreg (PreTilt.fontaineTheta_xi_eq_zero_of_ker he)
      (BCrisPlus.toBMaxPlus p he x) = BCrisPlus.theta p hp x :=
  RingHom.congr_fun
    (f := (BMaxPlus.theta p e hreg (PreTilt.fontaineTheta_xi_eq_zero_of_ker he)).comp
      (BCrisPlus.toBMaxPlus p he)) (g := BCrisPlus.theta p hp)
    (IsLocalization.ringHom_ext (Submonoid.powers (p : ACris p R))
      (RingHom.ext fun a ↦ by simp [ACris.theta_toAMax p he hp])) x

end Theta

@[simp]
theorem BCrisPlus.toBMaxPlus_invSelf :
    BCrisPlus.toBMaxPlus p he (IsLocalization.Away.invSelf (S := BCrisPlus p R) (p : ACris p R)) =
      IsLocalization.Away.invSelf (p : AMax p e) := by
  rw [BCrisPlus.toBMaxPlus_def, BCrisPlus.presentation_apply,
    Localization.awayNatCastMap_invSelf, Perfectoid.toBMaxPlus_invSelf]

/-- When `xi p e` generates `ker θ`, transport the factorization of `AMax.frobenius` through
`toAMax` along the inverse of `ACris.presentation` to get a map from `AMax p e` to `ACris p R`. -/
noncomputable def frobeniusToACris : AMax p e →+* ACris p R :=
  (ACris.presentation p he).symm.toRingHom.comp (frobeniusToACrisPrincipal p e)

/-- On `AMaxPre p e`, `frobeniusToACris` is `frobeniusToACrisPre` followed by the inverse
presentation of the uncompleted envelope and the map to its completion. -/
@[simp]
theorem frobeniusToACris_of (y : AMaxPre p e) :
    frobeniusToACris p he (algebraMap (AMaxPre p e) (AMax p e) y) =
      algebraMap (periodPDEnvelopeOfIdeal p (RingHom.ker (fontaineTheta R p))) (ACris p R)
        ((periodPDEnvelopeOfIdeal.presentation p he).symm (frobeniusToACrisPre p e y)) := by
  rw [frobeniusToACris, RingHom.comp_apply, frobeniusToACrisPrincipal_of]
  exact ACris.presentation_symm_of p he _

/-- The Frobenius factorization is determined on Witt vectors. -/
theorem frobeniusToACris_unique (g : AMax p e →+* ACris p R)
    (hg : ∀ a : WittVector p (PreTilt R p),
      g (algebraMap _ (AMax p e) a) = algebraMap _ (ACris p R) (WittVector.frobenius a)) :
    g = frobeniusToACris p he := by
  have h := frobeniusToACrisPrincipal_unique p e ((ACris.presentation p he).toRingHom.comp g)
    (fun a ↦ by simp [hg])
  apply RingHom.ext
  intro x
  exact (ACris.presentation p he).eq_symm_apply.mpr (RingHom.congr_fun h x)

/-- When `xi p e` generates `ker θ`, localizing `frobeniusToACris` at p gives the map from
`BMaxPlus p e` to `BCrisPlus p R` factoring `BMaxPlus.frobenius`. -/
noncomputable def frobeniusToBCrisPlus : BMaxPlus p e →+* BCrisPlus p R :=
  Localization.awayNatCastMap p (frobeniusToACris p he)

/-- The factorization on plus carriers extends the integral factorization. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap (x : AMax p e) :
    frobeniusToBCrisPlus p he (algebraMap (AMax p e) (BMaxPlus p e) x) =
      algebraMap (ACris p R) (BCrisPlus p R) (frobeniusToACris p he x) :=
  Localization.awayNatCastMap_algebraMap p _ x

/-- The rational crystalline Frobenius factorization sends `1 / p` to `1 / p`. -/
@[simp]
theorem frobeniusToBCrisPlus_invSelf :
    frobeniusToBCrisPlus p he
        (IsLocalization.Away.invSelf (S := BMaxPlus p e) (p : AMax p e)) =
      IsLocalization.Away.invSelf (p : ACris p R) :=
  Localization.awayNatCastMap_invSelf p (frobeniusToACris p he)

@[simp]
theorem presentation_frobeniusToACris (x : AMax p e) :
    ACris.presentation p he (frobeniusToACris p he x) = frobeniusToACrisPrincipal p e x :=
  (ACris.presentation p he).apply_symm_apply _

/-- The comparison back to the maximal ring recovers its Frobenius. -/
@[simp]
theorem toAMax_frobeniusToACris (x : AMax p e) :
    ACris.toAMax p he (frobeniusToACris p he x) = AMax.frobenius p e x := by
  rw [ACris.toAMax_def, presentation_frobeniusToACris, toAMax_frobeniusToACrisPrincipal]

/-- Comparing to the maximal ring and factoring Frobenius recovers crystalline Frobenius. -/
@[simp]
theorem frobeniusToACris_toAMax (x : ACris p R) :
    frobeniusToACris p he (ACris.toAMax p he x) = ACris.wittFrobenius p x := by
  apply (ACris.presentation p he).injective
  rw [presentation_frobeniusToACris, ACris.toAMax_def, frobeniusToACrisPrincipal_toAMax]
  exact (ACris.presentation_wittFrobenius p he x).symm

@[simp]
theorem presentation_frobeniusToBCrisPlus (x : BMaxPlus p e) :
    BCrisPlus.presentation p he (frobeniusToBCrisPlus p he x) =
      frobeniusToBCrisPlusPrincipal p e x := by
  refine RingHom.congr_fun
    (f := (BCrisPlus.presentation p he).toRingHom.comp (frobeniusToBCrisPlus p he))
    (g := frobeniusToBCrisPlusPrincipal p e) ?_ x
  rw [BCrisPlus.presentation_toRingHom, frobeniusToBCrisPlus, ← Localization.awayNatCastMap_comp]
  exact congrArg (Localization.awayNatCastMap p) (RingHom.ext (presentation_frobeniusToACris p he))

/-- The rational comparison back to the maximal ring recovers its Frobenius. -/
@[simp]
theorem toBMaxPlus_frobeniusToBCrisPlus (x : BMaxPlus p e) :
    BCrisPlus.toBMaxPlus p he (frobeniusToBCrisPlus p he x) =
      BMaxPlus.frobenius p e x := by
  rw [BCrisPlus.toBMaxPlus_def, presentation_frobeniusToBCrisPlus,
    toBMaxPlus_frobeniusToBCrisPlusPrincipal]

/-- The round trip on the rational crystalline plus ring is Witt Frobenius. -/
@[simp]
theorem frobeniusToBCrisPlus_toBMaxPlus (x : BCrisPlus p R) :
    frobeniusToBCrisPlus p he (BCrisPlus.toBMaxPlus p he x) =
      BCrisPlus.wittFrobenius p x := by
  apply (BCrisPlus.presentation p he).injective
  rw [presentation_frobeniusToBCrisPlus, BCrisPlus.toBMaxPlus_def,
    frobeniusToBCrisPlusPrincipal_toBMaxPlus]
  exact (BCrisPlus.presentation_wittFrobenius p he x).symm

/-- The image of integral Frobenius lies in the image of the canonical comparison. -/
theorem ACris.range_frobenius_subset_range_toAMax :
    Set.range (AMax.frobenius p e) ⊆ Set.range (ACris.toAMax p he) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToACris p he y, toAMax_frobeniusToACris p he y⟩

/-- The image of rational Frobenius lies in the image of the canonical comparison. -/
theorem BCrisPlus.range_frobenius_subset_range_toBMaxPlus :
    Set.range (BMaxPlus.frobenius p e) ⊆ Set.range (BCrisPlus.toBMaxPlus p he) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToBCrisPlus p he y, toBMaxPlus_frobeniusToBCrisPlus p he y⟩

/-- The integral comparison intertwines the two Frobenius maps. -/
theorem ACris.frobenius_toAMax (x : ACris p R) :
    AMax.frobenius p e (ACris.toAMax p he x) = ACris.toAMax p he (ACris.wittFrobenius p x) := by
  rw [← frobeniusToACris_toAMax p he, toAMax_frobeniusToACris]

/-- The rational comparison intertwines the two Frobenius maps. -/
theorem BCrisPlus.frobenius_toBMaxPlus (x : BCrisPlus p R) :
    BMaxPlus.frobenius p e (BCrisPlus.toBMaxPlus p he x) =
      BCrisPlus.toBMaxPlus p he (BCrisPlus.wittFrobenius p x) := by
  rw [← frobeniusToBCrisPlus_toBMaxPlus p he, toBMaxPlus_frobeniusToBCrisPlus]

@[simp]
theorem frobeniusToACris_algebraMap_padicInt (a : ℤ_[p]) :
    frobeniusToACris p he (algebraMap ℤ_[p] (AMax p e) a) = algebraMap ℤ_[p] (ACris p R) a := by
  apply (ACris.presentation p he).injective
  rw [presentation_frobeniusToACris, frobeniusToACrisPrincipal_algebraMap_padicInt,
    ACris.presentation_algebraMap_padicInt]

@[simp]
theorem BCrisPlus.toBMaxPlus_algebraMap_padicInt (a : ℤ_[p]) :
    BCrisPlus.toBMaxPlus p he (algebraMap ℤ_[p] (BCrisPlus p R) a) =
      algebraMap ℤ_[p] (BMaxPlus p e) a := by
  rw [BCrisPlus.toBMaxPlus_def, IsScalarTower.algebraMap_apply ℤ_[p] (ACris p R) (BCrisPlus p R),
    BCrisPlus.presentation_algebraMap, ACris.presentation_algebraMap_padicInt,
    ← IsScalarTower.algebraMap_apply, Perfectoid.toBMaxPlus_algebraMap_padicInt]

@[simp]
theorem BCrisPlus.toBMaxPlus_algebraMap_padic (a : ℚ_[p]) :
    BCrisPlus.toBMaxPlus p he (algebraMap ℚ_[p] (BCrisPlus p R) a) =
      algebraMap ℚ_[p] (BMaxPlus p e) a := by
  rw [BCrisPlus.toBMaxPlus_def, BCrisPlus.presentation_algebraMap_padic,
    Perfectoid.toBMaxPlus_algebraMap_padic]

@[simp]
theorem frobeniusToBCrisPlus_algebraMap_padicInt (a : ℤ_[p]) :
    frobeniusToBCrisPlus p he (algebraMap ℤ_[p] (BMaxPlus p e) a) =
      algebraMap ℤ_[p] (BCrisPlus p R) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (AMax p e) (BMaxPlus p e),
    frobeniusToBCrisPlus_algebraMap, frobeniusToACris_algebraMap_padicInt,
    ← IsScalarTower.algebraMap_apply]

@[simp]
theorem frobeniusToBCrisPlus_algebraMap_padic (a : ℚ_[p]) :
    frobeniusToBCrisPlus p he (algebraMap ℚ_[p] (BMaxPlus p e) a) =
      algebraMap ℚ_[p] (BCrisPlus p R) a :=
  Localization.awayNatCastMap_algebraMap_of_isLocalization (R := ℤ_[p]) p
    (frobeniusToACris p he) (frobeniusToACris_algebraMap_padicInt p he) a

end CrystallineCarrier

section Naturality

variable {p ε} {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
  [Algebra ℤ_[p] (WittVector p S')] {ε' : S'} (σ : WittVector p S →+* WittVector p S')
  (h : xi p ε' ∣ σ (xi p ε))

/-- The inclusion of the divided power envelope of `ξ` into `W(S)[ξ/p]` is natural in `W(S)`. -/
@[simp]
theorem toAMaxPre_mapPeriodPDEnvelope (x : periodPDEnvelope p (WittVector p S) (xi p ε)) :
    toAMaxPre p ε' (σ.mapPeriodPDEnvelope h x) =
      AMaxPre.map σ (Ideal.span_mono (Set.subset_insert _ _) (Ideal.mem_span_singleton.mpr h))
        (toAMaxPre p ε x) :=
  Subtype.ext (by simp)

/-- The comparison map `A_cris → A_max` is natural in `W(S)`. -/
@[simp]
theorem toAMax_mapPeriodPDEnvelopeCompletion
    (x : periodPDEnvelopeCompletion p (WittVector p S) (xi p ε)) :
    toAMax p ε' ((σ.mapPeriodPDEnvelope h).mapPeriodPDEnvelopeCompletion x) =
      AMax.map σ (Ideal.span_mono (Set.subset_insert _ _) (Ideal.mem_span_singleton.mpr h))
        (toAMax p ε x) := by
  have hle (f : periodPDEnvelopeCompletion p (WittVector p S) (xi p ε) →+* AMax p ε') :=
    (Ideal.map_span_natCast (algebraMap (periodPDEnvelope p (WittVector p S) (xi p ε))
      (periodPDEnvelopeCompletion p (WittVector p S) (xi p ε))) p).le.trans
      (Ideal.span_natCast_le_comap (f := f))
  refine RingHom.congr_fun
    (f := (toAMax p ε').toRingHom.comp (σ.mapPeriodPDEnvelope h).mapPeriodPDEnvelopeCompletion)
    (g := (AMax.map σ (Ideal.span_mono (Set.subset_insert _ _)
      (Ideal.mem_span_singleton.mpr h))).comp (toAMax p ε).toRingHom) ?_ x
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (hle _) (hle _)
    (RingHom.ext fun y ↦ by simp)

end Naturality

section ChartNaturality

open scoped ACris

variable {R T : Type*} [CommRing R] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]
  {e : PreTilt R p} {e' : PreTilt T p}
  (he : RingHom.ker (fontaineTheta R p) = span {xi p e})
  (he' : RingHom.ker (fontaineTheta T p) = span {xi p e'}) (f : R →+* T)

/-- The integral comparison is natural in the untilt and the choice of chart. -/
theorem ACris.toAMax_map (x : ACris p R) :
    ACris.toAMax p he' (ACris.map p f x) =
      AMax.map (WittVector.map (PreTilt.map p f))
        (map_xi_mem_span_pair p (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) he' f)
        (ACris.toAMax p he x) := by
  rw [ACris.toAMax_def, ACris.presentation_map p he he', ACris.Principal.map_def,
    toAMax_mapPeriodPDEnvelopeCompletion, ACris.toAMax_def]

/-- The rational comparison is natural in the untilt and the choice of chart. -/
theorem BCrisPlus.toBMaxPlus_map (x : BCrisPlus p R) :
    BCrisPlus.toBMaxPlus p he' (BCrisPlus.map p f x) =
      BMaxPlus.map (WittVector.map (PreTilt.map p f))
        (map_xi_mem_span_pair p (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) he' f)
        (BCrisPlus.toBMaxPlus p he x) := by
  refine RingHom.congr_fun
    (f := (BCrisPlus.toBMaxPlus p he').comp (BCrisPlus.map p f))
    (g := (BMaxPlus.map (WittVector.map (PreTilt.map p f))
      (map_xi_mem_span_pair p (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) he' f)).comp
        (BCrisPlus.toBMaxPlus p he)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : ACris p R))
    (RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, BCrisPlus.map_algebraMap,
      BCrisPlus.toBMaxPlus_algebraMap, BMaxPlus.map_algebraMap, ACris.toAMax_map p he he'])

/-- The integral Frobenius factorization is natural in the untilt and chart. -/
theorem frobeniusToACris_map (x : AMax p e) :
    frobeniusToACris p he' (AMax.map (WittVector.map (PreTilt.map p f))
      (map_xi_mem_span_pair p (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) he' f) x) =
      ACris.map p f (frobeniusToACris p he x) := by
  refine RingHom.congr_fun
    (f := (frobeniusToACris p he').comp (AMax.map (WittVector.map (PreTilt.map p f))
      (map_xi_mem_span_pair p (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) he' f)))
    (g := (ACris.map p f).comp (frobeniusToACris p he)) ?_ x
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway (AMaxPre p e) p
    (periodPDEnvelopeOfIdeal.Completion.isSMulRegular_natCast p (RingHom.ker (fontaineTheta T p)))
  intro a
  rw [← (ACris.toAMax p he).commutes, RingHom.comp_apply, RingHom.comp_apply,
    ← ACris.toAMax_map p he he', frobeniusToACris_toAMax, frobeniusToACris_toAMax,
    ACris.map_wittFrobenius]

/-- The rational Frobenius factorization is natural in the untilt and chart. -/
theorem frobeniusToBCrisPlus_map (x : BMaxPlus p e) :
    frobeniusToBCrisPlus p he' (BMaxPlus.map (WittVector.map (PreTilt.map p f))
      (map_xi_mem_span_pair p (PreTilt.fontaineTheta_xi_eq_zero_of_ker he) he' f) x) =
      BCrisPlus.map p f (frobeniusToBCrisPlus p he x) := by
  rw [frobeniusToBCrisPlus, frobeniusToBCrisPlus, BMaxPlus.map_def, BCrisPlus.map_def]
  apply Localization.awayNatCastMap_apply_eq_of_comp_eq
  exact RingHom.ext (frobeniusToACris_map p he he' f)

end ChartNaturality

end TauCeti.Perfectoid
