/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Action.MulDistribMulAction

/-!
# Fraction fields of discrete valuation rings

This file relates the two natural descriptions of the fraction field of a discrete valuation
ring. Besides being the localization at all non-zero elements, it is the localization away from
any uniformizer. This is what makes the induced map of spectra a principal open immersion.

A group acting on a discrete valuation ring preserves its uniformizers up to units, so it moves
each element of the fraction field by a unit of the ring
(`IsDiscreteValuationRing.exists_smul_eq_units_smul`).
-/

public section

/-- The fraction field of a discrete valuation ring is the localization away from any
uniformizer. Here uniformizers are expressed using Mathlib's equivalent `Irreducible` predicate.
-/
lemma Irreducible.isLocalizationAway_fractionRing {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommSemiring K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K :=
  (IsLocalization.iff_of_le_of_exists_dvd _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hϖ.ne_zero) fun _ hx ↦
      have ⟨n, hn⟩ :=
        IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hx) hϖ
      ⟨ϖ ^ n, pow_mem (Submonoid.mem_powers ϖ) n, hn.dvd⟩).mpr inferInstance

/-- A discrete valuation ring has an irreducible element (uniformizer) whose image in its
fraction ring is a unit. -/
theorem IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommSemiring K] [Algebra R K] [IsFractionRing R K] :
    ∃ (ϖ : R) (π : Kˣ), Irreducible ϖ ∧ algebraMap R K ϖ = π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ := IsLocalization.map_units K ⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩
  exact ⟨ϖ, hπ.unit, hϖ, hπ.unit_spec.symm⟩

/-- A group acting compatibly on a discrete valuation ring `R` and on its fraction field `K` moves
every element of `K` by a unit of `R`. -/
theorem IsDiscreteValuationRing.exists_smul_eq_units_smul {G R K : Type*} [Group G] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [MulSemiringAction G R] [MulSemiringAction G K] [SMulDistribClass G R K] (g : G) (x : K) :
    ∃ u : Rˣ, g • x = u • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by simp⟩
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  -- Write `x = u ϖⁿ` and `g • ϖ = ϖ w`.
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ hx
  obtain ⟨w, hw⟩ := associated_of_irreducible R hϖ (hϖ.smul g)
  refine ⟨Units.map (MulDistribMulAction.toMonoidHom R g) u * u⁻¹ * w ^ n, ?_⟩
  have hwn : algebraMap R K ((w ^ n : Rˣ) : R) = algebraMap R K w ^ n := by
    rw [← MonoidHom.coe_ofClass, ← Units.coe_map, map_zpow, Units.val_zpow_eq_zpow_val,
      Units.coe_map]
  simp only [Units.smul_def, Algebra.smul_def, Units.val_mul, map_mul, hwn, smul_mul',
    smul_zpow₀', ← algebraMap.smul', ← hw, mul_zpow, Units.coe_map,
    MulDistribMulAction.toMonoidHom_apply]
  have hu : algebraMap R K ↑u⁻¹ * algebraMap R K u = 1 := by rw [← map_mul]; simp
  linear_combination
    (-(algebraMap R K (g • (u : R)) * algebraMap R K w ^ n * algebraMap R K ϖ ^ n)) * hu
