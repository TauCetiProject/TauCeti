/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Field

import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Submodule

/-!
# Integrally closed local domains of dimension one

A Noetherian integrally closed local domain of Krull dimension one is a discrete valuation ring
(Stacks, Lemma 10.119.7 (00PD)). Mathlib proves the equivalence of the conditions in
`tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`, one of which asks for integral closedness
together with "every nonzero prime is the maximal ideal"; this file supplies that condition from
the dimension.

## Main results

* `IsPrincipalIdealRing.of_krullDimLE_one`: a Noetherian integrally closed local domain of Krull
  dimension at most one is a principal ideal ring.
* `IsDiscreteValuationRing.of_krullDimLE_one`: a Noetherian integrally closed local domain of
  Krull dimension at most one that is not a field is a discrete valuation ring.
* `IsDiscreteValuationRing.of_ringKrullDim_eq_one`: the dimension-one specialization.
* `IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one`: the localization of a
  Noetherian integrally closed domain at a prime of height one is a discrete valuation ring.
* `IsDiscreteValuationRing.localization_of_height_eq_one`: the same, as an instance.
* `IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one`: the localization of a
  Noetherian integrally closed domain at a prime of height at most one is a principal ideal ring.

## References

* [Stacks Project, Lemma 10.119.7](https://stacks.math.columbia.edu/tag/00PD).
* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0): the ring-level step of
  `Pcf.isDiscreteValuationRing_localizationAtPrime_of_heightOne` in
  `lean/Pcf/Bounding/Divisors.lean`, stated there for the localization of a Noetherian
  integrally closed domain at a prime of height one.
-/

public section

open IsLocalRing

/-- A Noetherian integrally closed local domain of Krull dimension at most one is a principal
ideal ring: it is a field or a discrete valuation ring. -/
theorem IsPrincipalIdealRing.of_krullDimLE_one {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R] :
    IsPrincipalIdealRing R := by
  have hnormal : IsIntegrallyClosed R ∧
      ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = maximalIdeal R :=
    ⟨inferInstance, fun P hP _ ↦ eq_maximalIdeal (Ideal.isMaximal_of_isPrime_of_ne_bot P hP)⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 4 1).mp hnormal

/-- A Noetherian integrally closed local domain of Krull dimension at most one that is not a
field is a discrete valuation ring. -/
theorem IsDiscreteValuationRing.of_krullDimLE_one {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R]
    (hnot : ¬ IsField R) : IsDiscreteValuationRing R := by
  have : IsPrincipalIdealRing R := .of_krullDimLE_one
  exact { not_a_field' := isField_iff_maximalIdeal_eq.not.mp hnot }

/-- A Noetherian integrally closed local domain of Krull dimension one is a discrete valuation
ring. Stacks, Lemma 10.119.7 (00PD). -/
@[stacks 00PD]
theorem IsDiscreteValuationRing.of_ringKrullDim_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] (h : ringKrullDim R = 1) :
    IsDiscreteValuationRing R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr h.le
  -- A field has Krull dimension zero.
  exact of_krullDimLE_one fun hR ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField hR).symm.trans h)

/-- The localization of a Noetherian integrally closed domain at a prime of height one is a
discrete valuation ring. Stacks, Lemma 10.119.7 (00PD). -/
@[stacks 00PD "the localization at a height-one prime"]
theorem IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] {P : Ideal A} [P.IsPrime]
    (hP : P.height = 1) (Aₚ : Type*) [CommRing Aₚ] [IsDomain Aₚ] [Algebra A Aₚ]
    [IsLocalization.AtPrime Aₚ P] : IsDiscreteValuationRing Aₚ := by
  have := IsLocalization.AtPrime.isLocalRing Aₚ P
  have := IsLocalization.isNoetherianRing P.primeCompl Aₚ inferInstance
  have := isIntegrallyClosed_of_isLocalization Aₚ P.primeCompl P.primeCompl_le_nonZeroDivisors
  refine IsDiscreteValuationRing.of_ringKrullDim_eq_one ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P Aₚ, hP, WithBot.coe_one]

/-- The localization of a Noetherian integrally closed domain at a prime of height one, as a point
of the prime spectrum, is a discrete valuation ring. -/
instance IsDiscreteValuationRing.localization_of_height_eq_one {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (q : {q : PrimeSpectrum A // q.asIdeal.height = 1}) :
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one q.property _

/-- The localization of a Noetherian integrally closed domain at a prime of height at most one is
a principal ideal ring: a field at the zero ideal, and a discrete valuation ring at a prime of
height one. -/
theorem IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] {P : Ideal A} [P.IsPrime]
    (hP : P.height ≤ 1) (Aₚ : Type*) [CommRing Aₚ] [Algebra A Aₚ]
    [IsLocalization.AtPrime Aₚ P] : IsPrincipalIdealRing Aₚ := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors Aₚ P.primeCompl_le_nonZeroDivisors
  have := IsLocalization.AtPrime.isLocalRing Aₚ P
  have := IsLocalization.isNoetherianRing P.primeCompl Aₚ inferInstance
  have := isIntegrallyClosed_of_isLocalization Aₚ P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 1 Aₚ := Ring.krullDimLE_iff.mpr <|
    (IsLocalization.AtPrime.ringKrullDim_eq_height P Aₚ).trans_le (by exact_mod_cast hP)
  exact .of_krullDimLE_one
