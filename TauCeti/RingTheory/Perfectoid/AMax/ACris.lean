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

/-!
# Comparison between `A_cris` and `A_max`

For a perfect ring `S` of characteristic `p`, an element `ε : S`, and
`ξ = TauCeti.Perfectoid.xi p ε`, this file constructs the canonical comparison maps between the
principal Fontaine divided-power envelope `periodPDEnvelope p (WittVector p S) ξ` (and its
`p`-adic completion `periodPDEnvelopeCompletion`, i.e., `A_cris`) and Colmez's period rings
`AMaxPre p ε`, `AMax p ε`, and `BMaxPlus p ε`.

Because `(p ^ n / n!) ∈ ℤ_[p]` (`PadicInt.dividedPowers p`), every divided-power generator
`ξ ^ n / n! = (p ^ n / n!) * (ξ / p) ^ n` lies in `AMaxPre p ε = W(S)[ξ/p]`, yielding an injective
inclusion `toAMaxPre`, which extends to a `W(S)`-algebra map `toAMax : A_cris →ₐ[W(S)] A_max` on
`p`-adic completions (injectivity of `toAMax` is not proved here). Conversely, since
`φ(ξ) ∈ p · periodPDEnvelope` (`periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast`),
Frobenius on `AMaxPre`, `AMax`, and `BMaxPlus` factors through `toAMaxPre`, `toAMax`, and
`toBMaxPlus` via `frobeniusToACrisPre`, `frobeniusToACris`, and `frobeniusToBCrisPlus`, giving the
Frobenius-image inclusions `φ(A_max) ⊆ ι(A_cris)` and `φ(B⁺_max) ⊆ ι(B_cris⁺)`.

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
  `A_cris →ₐ[W(S)] A_max` and its uniqueness from the dense image of the uncompleted envelope.
* `TauCeti.Perfectoid.frobeniusToACris`, `TauCeti.Perfectoid.frobeniusToACris_of`,
  `TauCeti.Perfectoid.frobeniusToACris_unique`, `TauCeti.Perfectoid.toAMax_frobeniusToACris`,
  `TauCeti.Perfectoid.frobeniusToACris_toAMax`, `TauCeti.Perfectoid.frobenius_toAMax`,
  `TauCeti.Perfectoid.range_frobenius_subset_range_toAMax`: factorization of `AMax.frobenius`
  through `toAMax`, uniqueness, Frobenius compatibility, and `φ(A_max) ⊆ ι(A_cris)`.
* `TauCeti.Perfectoid.toBMaxPlus`, `TauCeti.Perfectoid.toBMaxPlus_algebraMap`,
  `TauCeti.Perfectoid.toBMaxPlus_invSelf`, `TauCeti.Perfectoid.frobeniusToBCrisPlus`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_algebraMap`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_invSelf`,
  `TauCeti.Perfectoid.toBMaxPlus_frobeniusToBCrisPlus`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_toBMaxPlus`,
  `TauCeti.Perfectoid.frobenius_toBMaxPlus`,
  `TauCeti.Perfectoid.range_frobenius_subset_range_toBMaxPlus`: rationalized comparison
  `B_cris⁺ →+* B⁺_max`, Frobenius compatibility, and `φ(B⁺_max) ⊆ ι(B_cris⁺)`.
* `TauCeti.Perfectoid.frobeniusToACris_algebraMap_padicInt`,
  `TauCeti.Perfectoid.toBMaxPlus_algebraMap_padicInt`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_algebraMap_padicInt`: the comparison maps and Frobenius
  factorizations fix `ℤ_p`.
* `TauCeti.Perfectoid.toBMaxPlus_algebraMap_padic`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_algebraMap_padic`: for an untilt `O`, the maps
  `B⁺_cris → B⁺_max` and `B⁺_max → B⁺_cris` fix `ℚ_p`.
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

/-- Uniqueness of `toAMax` among ring homomorphisms extending `toAMaxPre` from the dense image of
the uncompleted envelope. -/
theorem toAMax_unique (g : Dhat →+* AMax p ε)
    (hg : ∀ x : D,
      g (algebraMap D Dhat x) = algebraMap (AMaxPre p ε) (AMax p ε) (toAMaxPre p ε x)) :
    g = (toAMax p ε).toRingHom := by
  have hle (f : Dhat →+* AMax p ε) :
      (Ideal.span {(p : D)}).map (algebraMap D Dhat) ≤
        (Ideal.span {(p : AMax p ε)}).comap f :=
    (Ideal.map_span_natCast _ p).le.trans Ideal.span_natCast_le_comap
  exact AdicCompletion.ringHom_ext (J := Ideal.span {(p : AMax p ε)})
    (Submodule.fg_span_singleton _) (hle g) (hle (toAMax p ε).toRingHom)
    (RingHom.ext fun x ↦ by simp [hg])

/-- Completed factorization `frobeniusToACris : AMax p ε →+* A_cris` of `AMax.frobenius`. -/
noncomputable def frobeniusToACris : AMax p ε →+* Dhat :=
  AdicCompletion.liftOfComplete (J := Ideal.span {(p : Dhat)})
    ((algebraMap D Dhat).comp (frobeniusToACrisPre p ε))
    (Ideal.map_span_natCast _ p).le

/-- `frobeniusToACris` agrees with `frobeniusToACrisPre` on `AMaxPre p ε`. -/
@[simp]
theorem frobeniusToACris_of (y : AMaxPre p ε) :
    frobeniusToACris p ε (algebraMap (AMaxPre p ε) (AMax p ε) y) =
      algebraMap D Dhat (frobeniusToACrisPre p ε y) :=
  AdicCompletion.liftOfComplete_algebraMap _ _ y

/-- Uniqueness of `frobeniusToACris` among ring homomorphisms extending `frobeniusToACrisPre` from
`AMaxPre p ε`. -/
theorem frobeniusToACris_unique (g : AMax p ε →+* Dhat)
    (hg : ∀ y : AMaxPre p ε,
      g (algebraMap (AMaxPre p ε) (AMax p ε) y) =
        algebraMap D Dhat (frobeniusToACrisPre p ε y)) :
    g = frobeniusToACris p ε := by
  apply AMax.ringHom_ext
  · intro a
    rw [IsScalarTower.algebraMap_apply W (AMaxPre p ε) (AMax p ε), hg, frobeniusToACris_of]
  · rw [← AMax.algebraMap_xiDivP, hg, frobeniusToACris_of]

/-- `toAMax ∘ frobeniusToACris = AMax.frobenius`. -/
@[simp]
theorem toAMax_frobeniusToACris (y : AMax p ε) :
    toAMax p ε (frobeniusToACris p ε y) = AMax.frobenius p ε y := by
  have h : (toAMax p ε).toRingHom.comp (frobeniusToACris p ε) = AMax.frobenius p ε := by
    apply AMax.ringHom_ext
    · intro a
      simp [IsScalarTower.algebraMap_apply W (AMaxPre p ε) (AMax p ε)]
    · simp [← AMax.algebraMap_xiDivP]
  exact RingHom.congr_fun h y

/-- `frobeniusToACris ∘ toAMax = periodPDEnvelopeCompletion.wittFrobenius`. -/
@[simp]
theorem frobeniusToACris_toAMax (x : Dhat) :
    frobeniusToACris p ε (toAMax p ε x) =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) x := by
  have h : (frobeniusToACris p ε).comp (toAMax p ε).toRingHom =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) := by
    apply periodPDEnvelopeCompletion.wittFrobenius_unique
    intro y
    simp
  exact RingHom.congr_fun h x

/-- `toAMax` intertwines `periodPDEnvelopeCompletion.wittFrobenius` with `AMax.frobenius`. -/
theorem frobenius_toAMax (x : Dhat) :
    AMax.frobenius p ε (toAMax p ε x) =
      toAMax p ε (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) x) := by
  rw [← frobeniusToACris_toAMax, toAMax_frobeniusToACris]

/-- The Frobenius-image inclusion `φ(A_max) ⊆ ι(A_cris)`. -/
theorem range_frobenius_subset_range_toAMax :
    Set.range (AMax.frobenius p ε) ⊆ Set.range (toAMax p ε) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToACris p ε y, toAMax_frobeniusToACris p ε y⟩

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
noncomputable def frobeniusToBCrisPlus :
    BMaxPlus p ε →+* Localization.Away (p : Dhat) :=
  Localization.awayNatCastMap p (frobeniusToACris p ε)

/-- `frobeniusToBCrisPlus` extends `frobeniusToACris` along `algebraMap`. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap (x : AMax p ε) :
    frobeniusToBCrisPlus p ε (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap Dhat (Localization.Away (p : Dhat)) (frobeniusToACris p ε x) :=
  Localization.awayNatCastMap_algebraMap p (frobeniusToACris p ε) x

/-- `frobeniusToBCrisPlus` sends `1 / p` to `1 / p`. -/
@[simp]
theorem frobeniusToBCrisPlus_invSelf :
    frobeniusToBCrisPlus p ε (IsLocalization.Away.invSelf (S := BMaxPlus p ε) (p : AMax p ε)) =
      IsLocalization.Away.invSelf (p : Dhat) :=
  Localization.awayNatCastMap_invSelf p (frobeniusToACris p ε)

/-- `toBMaxPlus ∘ frobeniusToBCrisPlus = BMaxPlus.frobenius`. -/
@[simp]
theorem toBMaxPlus_frobeniusToBCrisPlus (y : BMaxPlus p ε) :
    toBMaxPlus p ε (frobeniusToBCrisPlus p ε y) = BMaxPlus.frobenius p ε y := by
  have h : (toBMaxPlus p ε).comp (frobeniusToBCrisPlus p ε) = BMaxPlus.frobenius p ε := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε))
    ext x
    simp
  exact RingHom.congr_fun h y

/-- `frobeniusToBCrisPlus ∘ toBMaxPlus` equals the localized
`periodPDEnvelopeCompletion.wittFrobenius`. -/
@[simp]
theorem frobeniusToBCrisPlus_toBMaxPlus (x : Localization.Away (p : Dhat)) :
    frobeniusToBCrisPlus p ε (toBMaxPlus p ε x) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) x := by
  have h : (frobeniusToBCrisPlus p ε).comp (toBMaxPlus p ε) =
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
  rw [← frobeniusToBCrisPlus_toBMaxPlus, toBMaxPlus_frobeniusToBCrisPlus]

/-- The rationalized Frobenius-image inclusion `φ(B⁺_max) ⊆ ι(B_cris⁺)`. -/
theorem range_frobenius_subset_range_toBMaxPlus :
    Set.range (BMaxPlus.frobenius p ε) ⊆ Set.range (toBMaxPlus p ε) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToBCrisPlus p ε y, toBMaxPlus_frobeniusToBCrisPlus p ε y⟩

/-- `frobeniusToACris` fixes the image of `ℤ_p`. -/
@[simp]
theorem frobeniusToACris_algebraMap_padicInt (a : ℤ_[p]) :
    frobeniusToACris p ε (algebraMap ℤ_[p] (AMax p ε) a) = algebraMap ℤ_[p] Dhat a :=
  RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
    ((frobeniusToACris p ε).comp (algebraMap ℤ_[p] (AMax p ε))) (algebraMap ℤ_[p] Dhat)) a

/-- `toBMaxPlus` fixes the image of `ℤ_p`. -/
@[simp]
theorem toBMaxPlus_algebraMap_padicInt (a : ℤ_[p]) :
    toBMaxPlus p ε (algebraMap ℤ_[p] (Localization.Away (p : Dhat)) a) =
      algebraMap ℤ_[p] (BMaxPlus p ε) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] Dhat (Localization.Away (p : Dhat)),
    toBMaxPlus_algebraMap, IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p S) Dhat,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- `frobeniusToBCrisPlus` fixes the image of `ℤ_p`. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap_padicInt (a : ℤ_[p]) :
    frobeniusToBCrisPlus p ε (algebraMap ℤ_[p] (BMaxPlus p ε) a) =
      algebraMap ℤ_[p] (Localization.Away (p : Dhat)) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (AMax p ε) (BMaxPlus p ε),
    frobeniusToBCrisPlus_algebraMap, frobeniusToACris_algebraMap_padicInt,
    ← IsScalarTower.algebraMap_apply]

section Untilt

open scoped ACris

variable {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]

/-- The comparison map `B⁺_cris → B⁺_max` fixes the image of `ℚ_p`. -/
@[simp]
theorem toBMaxPlus_algebraMap_padic (ε : PreTilt O p) (c : ℚ_[p]) :
    toBMaxPlus p ε (algebraMap ℚ_[p] (BCrisPlus p (xi p ε)) c) =
      algebraMap ℚ_[p] (BMaxPlus p ε) c :=
  -- A ring map fixing `ℤ_p` fixes its localization `ℚ_p`.
  (({ toRingHom := toBMaxPlus p ε, commutes' := toBMaxPlus_algebraMap_padicInt p ε } :
      BCrisPlus p (xi p ε) →ₐ[ℤ_[p]] BMaxPlus p ε).extendScalarsOfIsLocalization ℚ_[p]
    (Submonoid.powers (p : ℤ_[p]))).commutes c

/-- The Frobenius factorization `B⁺_max → B⁺_cris` fixes the image of `ℚ_p`. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap_padic (ε : PreTilt O p) (c : ℚ_[p]) :
    frobeniusToBCrisPlus p ε (algebraMap ℚ_[p] (BMaxPlus p ε) c) =
      algebraMap ℚ_[p] (BCrisPlus p (xi p ε)) c :=
  -- A ring map fixing `ℤ_p` fixes its localization `ℚ_p`.
  (({ toRingHom := frobeniusToBCrisPlus p ε,
      commutes' := frobeniusToBCrisPlus_algebraMap_padicInt p ε } :
      BMaxPlus p ε →ₐ[ℤ_[p]] BCrisPlus p (xi p ε)).extendScalarsOfIsLocalization ℚ_[p]
    (Submonoid.powers (p : ℤ_[p]))).commutes c

end Untilt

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

end TauCeti.Perfectoid
