/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.DedekindDomain.IntegralClosure

/-!
# Discrete valuation rings dominating one-dimensional local domains

* `TauCeti.exists_isDiscreteValuationRing_isFractionRing_of_not_isField`: a Noetherian local
  domain of dimension at most one that is not a field is dominated by a discrete valuation ring
  inside its chosen fraction field.

## References

* [Stacks Project, Lemma 10.119.13 (00PH)](https://stacks.math.columbia.edu/tag/00PH).
  This is the one-dimensional case with no extension of fraction fields. The normalization and
  localization argument follows the proof formalized in AxiomMath's Stacks development
  (`StacksFrontier/RingTheory/DiscreteValuationRing/Existence.lean`).
-/

public section

namespace TauCeti

open IsLocalRing

/-- A nonfield Noetherian local domain of dimension at most one is dominated by a discrete
valuation ring in any chosen fraction field. The local inclusion is the algebra map to the
resulting subalgebra. -/
@[stacks 00PH "the one-dimensional case with the original fraction field"]
theorem exists_isDiscreteValuationRing_isFractionRing_of_not_isField
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (hR : ¬ IsField R) :
    ∃ V : Subalgebra R K, IsDiscreteValuationRing V ∧ IsFractionRing V K ∧
      IsLocalHom (algebraMap R V) := by
  let C := integralClosure R K
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  have : IsDedekindDomain C := integralClosure.isDedekindDomain R K K
  have : IsFractionRing C K := _root_.integralClosure.isFractionRing_of_finite_extension K K
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).2 <| by
    intro x y h
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R C K] using
      congrArg (algebraMap C K) h
  obtain ⟨q, hq, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := C) (maximalIdeal R)
  have hqUnder : q.comap (algebraMap R C) = maximalIdeal R :=
    ((Ideal.liesOver_iff q (maximalIdeal R)).1 hOver).symm
  have hqNonzero : q ≠ ⊥ := by
    intro hqZero
    apply hR
    rw [isField_iff_maximalIdeal_eq, ← hqUnder, hqZero]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R C)
  let V := Localization.subalgebra.ofField K q.primeCompl q.primeCompl_le_nonZeroDivisors
  have hDvr : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hqNonzero V
  have : IsLocalRing V := hDvr.toIsLocalRing
  refine ⟨V.restrictScalars R, hDvr, inferInstanceAs (IsFractionRing V K), ⟨?_⟩⟩
  intro r hr
  by_contra hru
  have hmem : algebraMap R C r ∈ q :=
    hqUnder.ge ((mem_maximalIdeal r).2 hru)
  have hunit : IsUnit (algebraMap C V (algebraMap R C r)) := by
    have heq : algebraMap R (V.restrictScalars R) r = algebraMap C V (algebraMap R C r) := rfl
    rwa [← heq]
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff V q _).1 hunit) hmem

end TauCeti
