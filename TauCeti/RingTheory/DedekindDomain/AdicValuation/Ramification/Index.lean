/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Unramified.LocalRing

/-!
# The local ramification index of a completion is the global one

Let `R ⊆ B` be Dedekind domains with fraction fields `K ⊆ L`, and let `w` be a height-one prime
of `B` lying over the height-one prime `v` of `R`, both with finite residue fields. The
completions `K_v` and `L_w` are nonarchimedean local fields, and the canonical continuous map
`K_v → L_w` makes `L_w` a valuative extension of `K_v` in the `AdicCompletionExtension` scope.
This file proves that the ramification index of that extension of local fields is the
ramification index of `w` over `R`:

`IsDedekindDomain.HeightOneSpectrum.ramificationIndex_adicCompletion v w` identifies
`TauCeti.ramificationIndex K_v L_w` with `w.asIdeal.ramificationIdx R`.

So the local invariant, defined through the normalized valuations of `K_v` and `L_w` alone, is the
global one, defined as a length of a localization of `B`. In particular, a place unramified over
the base completes to an unramified extension of local fields.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.ramificationIndex_adicCompletion`: the ramification index
  of `L_w / K_v` is `w.asIdeal.ramificationIdx R`.
* `IsDedekindDomain.HeightOneSpectrum.isTamelyRamified_adicCompletion_iff` and
  `IsDedekindDomain.HeightOneSpectrum.isWildlyRamified_adicCompletion_iff`: `L_w / K_v` is tamely
  (wildly) ramified exactly when `w.asIdeal.ramificationIdx R` is nonzero (zero) in `R ⧸ v`.
* `IsDedekindDomain.HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt`: if `w` is
  unramified over `R`, then `L_w / K_v` is unramified.
* `IsDedekindDomain.HeightOneSpectrum.asIdeal_eq_map_of_isPrime_map` and
  `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_eq_one_of_isPrime_map`: if `v` stays prime
  in a Dedekind extension `S`, the only place of `S` above `v` is `v S`, with ramification index
  one.
* `IsDedekindDomain.HeightOneSpectrum.isUnramified_adicCompletion_of_isPrime_map`: if `v` stays
  prime in `B`, the completed extension at the place above `v` is unramified.
* `IsDedekindDomain.HeightOneSpectrum.normalizedValuation_adicCompletionExtension`: `e(w | v)`-th
  power relation for `normalizedValuation` under `adicCompletionExtension`.
* `IsDedekindDomain.HeightOneSpectrum.normalizedValuation_adicCompletionExtension_of_isUnramifiedAt`
  and `IsDedekindDomain.HeightOneSpectrum.isUniformizer_adicCompletionExtension`: preservation of
  `normalizedValuation` and `IsUniformizer` under `adicCompletionExtension` at an unramified prime.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §8.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

section IsPrimeMap

/-- **The place above an inert prime.** If a height-one prime `v` of `R` stays prime in the
Dedekind extension `S`, every height-one prime `w` of `S` above `v` is `v S`: the extended ideal
is a nonzero prime, hence maximal, and lies in `w`. -/
theorem asIdeal_eq_map_of_isPrime_map {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [FaithfulSMul R S]
    (v : HeightOneSpectrum R) [(v.asIdeal.map (algebraMap R S)).IsPrime]
    (w : HeightOneSpectrum S) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal = v.asIdeal.map (algebraMap R S) := by
  have hne : v.asIdeal.map (algebraMap R S) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)).not.2 v.ne_bot
  exact ((Ideal.IsPrime.isMaximal inferInstance hne).eq_of_le w.isPrime.ne_top
    (Ideal.map_le_iff_le_comap.2 (Ideal.LiesOver.over (P := w.asIdeal)).le)).symm

/-- **An inert prime is unramified.** If a height-one prime `v` of `R` stays prime in the
Dedekind extension `S`, the place `w` of `S` above `v` has ramification index one over `v`. -/
theorem ramificationIdx_eq_one_of_isPrime_map {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [FaithfulSMul R S]
    (v : HeightOneSpectrum R) [(v.asIdeal.map (algebraMap R S)).IsPrime]
    (w : HeightOneSpectrum S) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx R = 1 := by
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal
    (v.asIdeal_eq_map_of_isPrime_map w ▸ w.ne_bot), ← v.asIdeal_eq_map_of_isPrime_map w]
  exact multiplicity_self (FiniteMultiplicity.of_prime_left
    (Ideal.prime_of_isPrime w.ne_bot w.isPrime) w.ne_bot)

end IsPrimeMap

section Extension

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
  [Finite (B ⧸ w.asIdeal)]

variable [Finite (R ⧸ v.asIdeal)] in
private theorem normalizedValuationWithZero_adicCompletion_algebraMap
    (x : v.adicCompletion K) :
    TauCeti.normalizedValuationWithZero (w.adicCompletion L)
        (algebraMap (v.adicCompletion K) (w.adicCompletion L) x) =
      TauCeti.normalizedValuationWithZero (v.adicCompletion K) x ^
        w.asIdeal.ramificationIdx R := by
  rw [normalizedValuationWithZero_adicCompletion,
    normalizedValuationWithZero_adicCompletion, algebraMap_adicCompletionExtensionAlgebra,
    valued_adicCompletionExtension, inv_pow]

/-- **The local ramification index is the global one.** For `w` a height-one prime of `B` over the
height-one prime `v` of `R`, with finite residue fields, the ramification index of the extension
of local fields `L_w / K_v`, for the canonical algebra structure of `adicCompletionExtension`, is
the ramification index of `w` over `R`. -/
@[simp]
theorem ramificationIndex_adicCompletion :
    TauCeti.ramificationIndex (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx R := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  have : Finite (R ⧸ v.asIdeal) :=
    .of_injective _ (FaithfulSMul.algebraMap_injective (R ⧸ v.asIdeal) (B ⧸ w.asIdeal))
  refine TauCeti.ramificationIndex_eq_iff.2 fun x ↦ WithZero.coe_injective ?_
  simpa only [WithZero.coe_pow, ← TauCeti.normalizedValuationWithZero_coe,
    Units.coe_map, MonoidHom.coe_ofClass] using
      normalizedValuationWithZero_adicCompletion_algebraMap v w (x : v.adicCompletion K)

/-- **Unramifiedness of the completed extension.** The extension of local fields `L_w / K_v` is
unramified if and only if the ramification index of `w` over `R` equals `1`. -/
@[simp]
theorem isUnramified_adicCompletion_iff :
    TauCeti.IsUnramified (v.adicCompletion K) (w.adicCompletion L) ↔
      w.asIdeal.ramificationIdx R = 1 := by
  rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one, ramificationIndex_adicCompletion v w]

/-- **An unramified place gives an unramified completed extension.** If `w` is unramified
over `R`, the extension of local fields `L_w / K_v` is unramified. -/
theorem isUnramified_adicCompletion_of_isUnramifiedAt
    [Algebra.IsUnramifiedAt R w.asIdeal] :
    TauCeti.IsUnramified (v.adicCompletion K) (w.adicCompletion L) := by
  have : Finite (R ⧸ v.asIdeal) :=
    .of_injective _ (FaithfulSMul.algebraMap_injective (R ⧸ v.asIdeal) (B ⧸ w.asIdeal))
  exact (isUnramified_adicCompletion_iff v w).2
    (Ideal.ramificationIdx_eq_one_of_isUnramifiedAt_of_formallySmooth v.asIdeal w.asIdeal
      (IsNoetherian.noetherian _))

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt

/-- **An inert prime is locally unramified.** If the height-one prime `v` of `R` stays prime in
`B` and the place `w` above it has finite residue field, the extension of local fields `L_w / K_v`
is unramified. -/
theorem isUnramified_adicCompletion_of_isPrime_map [(v.asIdeal.map (algebraMap R B)).IsPrime] :
    TauCeti.IsUnramified (v.adicCompletion K) (w.adicCompletion L) := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  exact (isUnramified_adicCompletion_iff v w).2 (v.ramificationIdx_eq_one_of_isPrime_map w)

variable [Finite (R ⧸ v.asIdeal)]

/-- **Tameness of the completed extension.** The extension of local fields `L_w / K_v` is tamely
ramified exactly when the ramification index of `w` over `R` is nonzero in the residue field
`R ⧸ v`. -/
@[simp]
theorem isTamelyRamified_adicCompletion_iff :
    TauCeti.IsTamelyRamified (v.adicCompletion K) (w.adicCompletion L) ↔
      ((w.asIdeal.ramificationIdx R : ℕ) : R ⧸ v.asIdeal) ≠ 0 := by
  rw [TauCeti.isTamelyRamified_iff_natCast_ne_zero, ramificationIndex_adicCompletion v w]
  simpa only [map_natCast] using
    ((v.residueFieldEquivAdicCompletion (K := K)).map_ne_zero_iff
      (x := (w.asIdeal.ramificationIdx R : R ⧸ v.asIdeal)))

/-- **Wildness of the completed extension.** The extension of local fields `L_w / K_v` is wildly
ramified exactly when the ramification index of `w` over `R` vanishes in the residue field
`R ⧸ v`. -/
@[simp]
theorem isWildlyRamified_adicCompletion_iff :
    TauCeti.IsWildlyRamified (v.adicCompletion K) (w.adicCompletion L) ↔
      ((w.asIdeal.ramificationIdx R : ℕ) : R ⧸ v.asIdeal) = 0 := by
  rw [← TauCeti.not_isTamelyRamified_iff, isTamelyRamified_adicCompletion_iff v w, not_ne_iff]

/-- The normalized valuation of the image of `x ∈ K_vˣ` under `adicCompletionExtension` is the
`e(w | v)`-th power of its normalized valuation in `K_v`. -/
theorem normalizedValuation_adicCompletionExtension (x : (v.adicCompletion K)ˣ) :
    TauCeti.normalizedValuation (w.adicCompletion L)
        (Units.map (adicCompletionExtension K L v w).toMonoidHom x) =
      TauCeti.normalizedValuation (v.adicCompletion K) x ^ w.asIdeal.ramificationIdx R := by
  have halg : (adicCompletionExtension K L v w).toMonoidHom =
      (algebraMap (v.adicCompletion K) (w.adicCompletion L) :
        v.adicCompletion K →* w.adicCompletion L) :=
    congrArg RingHom.toMonoidHom (algebraMap_adicCompletionExtensionAlgebra K L v w).symm
  rw [halg, TauCeti.normalizedValuation_algebraMap, ramificationIndex_adicCompletion v w]

/-- Under an unramified extension of height-one primes `w | v`, `adicCompletionExtension` preserves
the normalized valuation on units. -/
theorem normalizedValuation_adicCompletionExtension_of_isUnramifiedAt
    [Algebra.IsUnramifiedAt R w.asIdeal] (x : (v.adicCompletion K)ˣ) :
    TauCeti.normalizedValuation (w.adicCompletion L)
        (Units.map (adicCompletionExtension K L v w).toMonoidHom x) =
      TauCeti.normalizedValuation (v.adicCompletion K) x := by
  rw [normalizedValuation_adicCompletionExtension,
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt_of_formallySmooth v.asIdeal w.asIdeal
      (IsNoetherian.noetherian _), pow_one]

/-- Under an unramified extension of height-one primes `w | v`, `adicCompletionExtension` maps a
uniformizer of `K_v` to a uniformizer of `L_w`. -/
theorem isUniformizer_adicCompletionExtension
    [Algebra.IsUnramifiedAt R w.asIdeal] {π : (v.adicCompletion K)ˣ}
    (hπ : TauCeti.IsUniformizer (v.adicCompletion K) π) :
    TauCeti.IsUniformizer (w.adicCompletion L)
      (Units.map (adicCompletionExtension K L v w).toMonoidHom π) := by
  rw [TauCeti.isUniformizer_def,
    normalizedValuation_adicCompletionExtension_of_isUnramifiedAt v w,
    (TauCeti.isUniformizer_def π).1 hπ]

end Extension

end IsDedekindDomain.HeightOneSpectrum
