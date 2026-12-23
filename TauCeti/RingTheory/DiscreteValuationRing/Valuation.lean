/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# The normalized valuation of a discrete valuation ring

The fraction field `K` of a discrete valuation ring `R` carries the normalized discrete valuation
`(IsDiscreteValuationRing.maximalIdeal R).valuation K`. An irreducible element of `R` is a
uniformizer of it. A homomorphism of discrete valuation rings which has an irreducible element in
its image preserves it; an endomorphism which lifts Frobenius and fixes a uniformizer is an example.

## Main results

* `TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible`: the valuation of an
  irreducible element is `exp (-1)`.
* `TauCeti.IsDiscreteValuationRing.valuation_algebraMap_zpow_of_irreducible`: the valuation of an
  integer power of an irreducible element.
* `TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible`: an irreducible element
  is a uniformizer.
* `TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible`: a homomorphism of discrete
  valuation rings with an irreducible element in its image preserves the valuations of the fraction
  fields.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open _root_.IsDiscreteValuationRing IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The normalized discrete valuation of an irreducible element is `exp (-1)`. -/
theorem valuation_algebraMap_of_irreducible {π : R} (hπ : Irreducible π) :
    (maximalIdeal R).valuation K (algebraMap R K π) = WithZero.exp (-1) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_singleton _
    hπ.ne_zero ((asIdeal_maximalIdeal R).trans hπ.maximalIdeal_eq)]

/-- The normalized discrete valuation of the `m`-th power of an irreducible element is `exp (-m)`,
for every integer `m`. -/
theorem valuation_algebraMap_zpow_of_irreducible {π : R} (hπ : Irreducible π) (m : ℤ) :
    (maximalIdeal R).valuation K (algebraMap R K π ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, valuation_algebraMap_of_irreducible K hπ, ← WithZero.exp_zsmul, smul_neg,
    smul_eq_mul, mul_one]

/-- An irreducible element of a discrete valuation ring is a uniformizer of the normalized discrete
valuation of the fraction field. -/
theorem isUniformizer_algebraMap_of_irreducible {π : R} (hπ : Irreducible π) :
    ((maximalIdeal R).valuation K).IsUniformizer (algebraMap R K π) := by
  have hv := valuation_algebraMap_of_irreducible K hπ
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨_, hv⟩, Units.val_mk0, hv]

variable {K} in
/-- Let `φ : R → S` be a homomorphism of discrete valuation rings which maps some `π` to an
irreducible element, for instance an endomorphism which fixes a uniformizer. Its extension `σ` to
the fraction fields preserves the normalized discrete valuations. -/
theorem valuation_map_eq_of_irreducible {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] {E : Type*} [Field E] [Algebra S E] [IsFractionRing S E]
    {φ : R →+* S} {σ : K →+* E} (hσ : ∀ x, σ (algebraMap R K x) = algebraMap S E (φ x)) {π : R}
    (hφπ : Irreducible (φ π)) (x : K) :
    (maximalIdeal S).valuation E (σ x) = (maximalIdeal R).valuation K x := by
  -- `φ` is local: otherwise it would map `π`, a unit times a power of a uniformizer, to a unit
  have hπ : Irreducible π := by
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
    obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible (x := π)
      (fun h => hφπ.ne_zero (by rw [h, map_zero])) hϖ
    have := isLocalHom_of_not_isUnit_map φ hϖ fun h => hφπ.not_isUnit <| by
      rw [hu, map_mul, map_pow]
      exact (u.isUnit.map φ).mul (h.pow n)
    exact hφπ.of_map
  have hunit (u : Rˣ) : (maximalIdeal R).valuation K (algebraMap R K u) = 1 := by
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem, asIdeal_maximalIdeal]
    simp
  have hunit' (u : Rˣ) : (maximalIdeal S).valuation E (algebraMap S E (φ u)) = 1 := by
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem, asIdeal_maximalIdeal]
    simpa using u.isUnit.map φ
  have key (a : R) : (maximalIdeal S).valuation E (σ (algebraMap R K a)) =
      (maximalIdeal R).valuation K (algebraMap R K a) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible ha hπ
    simp [hσ, hunit, hunit', valuation_algebraMap_of_irreducible K hπ,
      valuation_algebraMap_of_irreducible E hφπ]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, map_div₀, key, key]

end TauCeti.IsDiscreteValuationRing
