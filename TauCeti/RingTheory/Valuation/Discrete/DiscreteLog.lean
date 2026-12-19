/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RingTheory.Valuation.Discrete.UnitPart
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Discrete logarithms at a discrete valuation

Let `F` have a valuation `v : F → ℤᵐ⁰` attaining `exp (-1)`, with residue field `κ` of order
`1 + q * k`, and let the residue of a unit `u` generate `κˣ`. Then a continuous character
`χ : Fˣ → ℤ/q` has `χ u = 1` and is trivial on every `t` with `t ^ k ∈ 1 + 𝓂`. The openness of
`1 + 𝓂` has a `ValuativeRel` analogue in `TauCeti.isOpen_unitFiltration` and
`TauCeti.unitFiltration_one`.

## Main results

* `Valued.isOpen_principalUnitGroup`: the principal units are an open subgroup of `Fˣ`.
* `Valued.exists_continuous_discreteLog`: the discrete logarithm `χ`.

## Implementation notes

`χ` is the reduced unit part `Fˣ → κˣ` (`Valuation.unitPartResidue`) followed by the character
of the cyclic group `κˣ` of order `q * k` sending the residue of `u` to `1`.

## References

* J.-P. Serre, *Local Fields*, GTM 67 (1979), Chapter IV.

## Provenance

`Valued.exists_continuous_discreteLog` is adapted from `New.Selmer.exists_discreteLog` in
`grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated for a valued field through
`Valuation.unitPartResidue`, with continuity added.
-/

public section

open scoped WithZero
open Subgroup Multiplicative

namespace Valued

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]

/-- The principal units `1 + 𝓂` of a valued field form an open subgroup of its units. -/
theorem isOpen_principalUnitGroup :
    IsOpen ((Valued.v : Valuation F ℤᵐ⁰).valuationSubring.principalUnitGroup : Set Fˣ) := by
  have h : IsOpen {x : F | Valued.v x < 1} := by
    convert Valued.isOpen_ball F 1 using 2
    simp
  convert h.preimage (show Continuous fun t : Fˣ ↦ (t : F) - 1 by fun_prop)
  ext t
  simp [ValuationSubring.mem_principalUnitGroup_iff,
    (Valued.v.isEquiv_valuation_valuationSubring).lt_one_iff_lt_one]

/-- **Discrete logarithm.** If the valuation attains `exp (-1)`, the residue field has `1 + q * k`
elements and the residue of the unit `u` generates its units, then some continuous character
`χ : Fˣ → ℤ/q` has `χ u = 1` and is trivial on every `t` with `t ^ k` a principal unit. -/
theorem exists_continuous_discreteLog {q k : ℕ}
    (hcard : Nat.card (IsLocalRing.ResidueField
      (Valued.v : Valuation F ℤᵐ⁰).valuationSubring) = 1 + q * k)
    (hϖ : ∃ ϖ : F, Valued.v ϖ = WithZero.exp (-1)) {u : Fˣ}
    (hu : u ∈ (Valued.v : Valuation F ℤᵐ⁰).valuationSubring.unitGroup)
    (hgen : ∀ z, z ∈ zpowers
      ((Valued.v : Valuation F ℤᵐ⁰).valuationSubring.unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    ∃ χ : Fˣ →* Multiplicative (ZMod q), Continuous χ ∧ χ u = ofAdd 1 ∧
      ∀ t : Fˣ, t ^ k ∈ (Valued.v : Valuation F ℤᵐ⁰).valuationSubring.principalUnitGroup →
        χ t = 1 := by
  set v : Valuation F ℤᵐ⁰ := Valued.v
  obtain ⟨ϖ, hϖ⟩ := hϖ
  have hϖ0 : ϖ ≠ 0 := fun h ↦ by simpa [h] using hϖ.symm
  have ht : v.ord ((Units.mk0 ϖ hϖ0 : Fˣ) : F) = 1 :=
    (v.ord_eq_iff_valuation_eq_exp_neg (by simp [v, hϖ])).mpr hϖ
  set g := v.valuationSubring.unitGroupToResidueFieldUnits ⟨u, hu⟩
  have hfin : Finite (IsLocalRing.ResidueField v.valuationSubring) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hk : k ≠ 0 := fun h ↦
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' (by simpa [h] using hcard)
  have hord : orderOf g = q * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_units, hcard]
    omega
  have hdvd : orderOf (ofAdd (1 : ZMod q)) ∣ orderOf g := by simp [hord]
  set χ := (monoidHomOfForallMemZpowers hgen hdvd).comp (v.unitPartResidue _ ht)
  have hprin (t : Fˣ) (h : t ∈ v.valuationSubring.principalUnitGroup) :
      v.unitPartResidue _ ht t = 1 :=
    (v.unitPartResidue_eq_one_iff_of_ord_eq_zero _ ht ((v.mem_unitGroup_iff_ord_eq_zero t).mp
      (ValuationSubring.principal_units_le_units _ h))).mpr h
  have hχ (t : Fˣ) (h : t ∈ v.valuationSubring.principalUnitGroup) : χ t = 1 := by
    simp [χ, hprin t h]
  refine ⟨χ, χ.continuous_of_isOpen_ker
      (Subgroup.isOpen_mono (fun t h ↦ hχ t h) isOpen_principalUnitGroup), ?_, ?_⟩
  · simp [χ, v.unitPartResidue_coe _ ht ⟨u, hu⟩, g, monoidHomOfForallMemZpowers_apply_gen]
  · intro t h
    -- the reduced unit part of `t` is `g ^ e` with `(g ^ e) ^ k = 1`, so `q * k ∣ e * k`
    obtain ⟨e, he⟩ := mem_zpowers_iff.mp (hgen (v.unitPartResidue _ ht t))
    have hpow : g ^ (e * k) = 1 := by
      rw [zpow_mul, he, zpow_natCast, ← map_pow, hprin _ h]
    have hqe : (q : ℤ) ∣ e := by
      rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hpow
      exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hk) (by exact_mod_cast hpow)
    simp only [χ, MonoidHom.comp_apply, ← he, map_zpow, monoidHomOfForallMemZpowers_apply_gen]
    rwa [← orderOf_dvd_iff_zpow_eq_one, show orderOf (ofAdd (1 : ZMod q)) = q by simp]

end Valued
