/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Localizing a prime that survives in a localization

Let `S` be a localization of `R` at a submonoid `M`, and let `q` be a prime of `R` disjoint from
`M`. Then `q S` is a prime of `S` lying over `q`, and the localization of `R` at `q` is the
localization of `S` at `q S`. Mathlib records the converse direction, starting from a prime of
`S`, as `IsLocalization.isLocalization_isLocalization_atPrime_isLocalization` and
`IsLocalization.localizationLocalizationAtPrimeIsoLocalization`.

## Main results

* `IsLocalization.exists_ringEquiv_localization_atPrime`: for a prime `q` of `R` disjoint from
  `M`, there is a prime `P` of `S` lying over `q` with `R_q ≃+* S_P`.
* `AlgEquiv.exists_algEquiv_localization_atPrime` compares local rings of two algebras
  whose localizations are isomorphic.
-/

public section

namespace IsLocalization

variable {R : Type*} [CommSemiring R] (M : Submonoid R) (S : Type*) [CommSemiring S]
  [Algebra R S] [IsLocalization M S]

/-- If `S` is a localization of `R` at `M` and `q` is a prime of `R` disjoint from `M`, then
there is a prime `P` of `S` lying over `q` (namely `q S`) such that `R_q` is isomorphic to
`S_P`. -/
theorem exists_ringEquiv_localization_atPrime (q : Ideal R) [q.IsPrime]
    (hq : Disjoint (M : Set R) q) :
    ∃ (P : Ideal S) (_ : P.IsPrime), P.under R = q ∧
      Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime P) := by
  let P := q.map (algebraMap R S)
  have : P.IsPrime := isPrime_of_isPrime_disjoint M S q ‹_› hq
  have hP : P.under R = q := under_map_of_isPrime_disjoint M S ‹_› hq
  -- `convert` is needed because the prime `P.under R` carries its own `IsPrime` instance.
  have : IsLocalization.AtPrime (Localization.AtPrime P) q := by
    convert isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime P) P
    exact hP.symm
  exact ⟨P, inferInstance, hP, ⟨(algEquiv q.primeCompl _ _).toRingEquiv⟩⟩

end IsLocalization

/-- If two `R`-algebras become isomorphic after inverting `M` and `M'` respectively, every
local ring of the first at a prime avoiding `M` is isomorphic over `R` to a local ring of
the second. -/
theorem AlgEquiv.exists_algEquiv_localization_atPrime
    {R A A' B B' : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring A']
    [CommSemiring B] [CommSemiring B'] [Algebra R A] [Algebra R A']
    [Algebra R B] [Algebra R B'] [Algebra A B] [Algebra A' B']
    [IsScalarTower R A B] [IsScalarTower R A' B']
    (e : B' ≃ₐ[R] B) (M : Submonoid A) (M' : Submonoid A')
    [IsLocalization M B] [IsLocalization M' B']
    (x : PrimeSpectrum A) (hx : Disjoint (M : Set A) x.asIdeal) :
    ∃ y : PrimeSpectrum A',
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[R] Localization.AtPrime y.asIdeal) := by
  obtain ⟨P, hP⟩ := (IsLocalization.primeSpectrumOrderIso M B).surjective ⟨x, hx⟩
  have h : IsLocalization.AtPrime (Localization.AtPrime P.asIdeal) x.asIdeal := by
    have hPx : ((IsLocalization.primeSpectrumOrderIso M B) P).val = x :=
      congrArg Subtype.val hP
    rw [← hPx]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ P.asIdeal
  let Q := P.asIdeal.comap e.toRingHom
  let y : PrimeSpectrum A' := ⟨Q.under A', inferInstance⟩
  have : IsLocalization.AtPrime (Localization.AtPrime Q) y.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M' _ Q
  let f := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
    (Localization.AtPrime P.asIdeal)
  let g := IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime Q)
    (Localization.AtPrime y.asIdeal)
  exact ⟨y, ⟨(f.restrictScalars R).trans <|
    (Localization.localAlgEquiv Q P.asIdeal e rfl).symm.trans (g.restrictScalars R)⟩⟩
