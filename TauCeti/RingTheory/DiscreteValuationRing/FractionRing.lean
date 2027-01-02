/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Group.Action.MulDistribMulAction

/-!
# Fraction fields of discrete valuation rings

This file relates the two natural descriptions of the fraction field of a discrete valuation
ring. Besides being the localization at all non-zero elements, it is the localization away from
any uniformizer. This is what makes the induced map of spectra a principal open immersion.

If `R'` is an algebra over a discrete valuation ring `R` that is not a field, but becomes one after
inverting the image of a submonoid of `R`, then a uniformizer of `R` is not a unit of `R'`
(`Irreducible.not_isUnit_algebraMap_of_isLocalization`).

Every unit of the fraction field is the product of a power of a uniformizer and a unit of the ring
(`IsDiscreteValuationRing.exists_eq_zpow_mul_unitsMap_algebraMap`).

If a function with values in the fraction field has a nonzero common denominator in the ring, then
all its values are multiples of one of them by elements of the ring
(`IsDiscreteValuationRing.exists_mem_forall_eq_mul_algebraMap`).

A group acting on a discrete valuation ring preserves its uniformizers up to units, so it moves
each element of the fraction field by a unit of the ring
(`IsDiscreteValuationRing.exists_smul_eq_units_smul`). In a vector space over the fraction field
with a semilinear action, a scalar and a group element can therefore be exchanged when testing
membership in a submodule over the ring (`IsDiscreteValuationRing.smul_smul_mem_iff`).
-/

public section

/-- A ring over a discrete valuation ring is a localization at the powers of a uniformizer exactly
when it is a fraction field. Here uniformizers are expressed using Mathlib's equivalent
`Irreducible` predicate. -/
theorem Irreducible.isLocalizationAway_iff_isFractionRing {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommSemiring K] [Algebra R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ K ↔ IsFractionRing R K :=
  IsLocalization.iff_of_le_of_exists_dvd _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hϖ.ne_zero) fun _ hx ↦
      have ⟨n, hn⟩ :=
        IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hx) hϖ
      ⟨ϖ ^ n, pow_mem (Submonoid.mem_powers ϖ) n, hn.dvd⟩

/-- The fraction field of a discrete valuation ring is the localization away from any
uniformizer. Here uniformizers are expressed using Mathlib's equivalent `Irreducible` predicate.
-/
lemma Irreducible.isLocalizationAway_fractionRing {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommSemiring K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K :=
  hϖ.isLocalizationAway_iff_isFractionRing.mpr inferInstance

/-- Let `R'` be an algebra over a discrete valuation ring `R`. If `R'` is not a field, but its
localization at the image of a submonoid of `R` is one, then a uniformizer of `R` is not a unit of
`R'`. -/
theorem Irreducible.not_isUnit_algebraMap_of_isLocalization {R R' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [Algebra R R'] {ϖ : R} (hϖ : Irreducible ϖ)
    (hR' : ¬ IsField R') (S : Submonoid R) (K' : Type*) [Field K'] [Algebra R' K']
    [IsLocalization (Algebra.algebraMapSubmonoid R' S) K'] : ¬ IsUnit (algebraMap R R' ϖ) := by
  -- Otherwise the localization `K'` of `R'` at the image of `S` would be `R'` itself.
  refine fun h ↦ hR' <|
    (IsLocalization.atUnits R' (Algebra.algebraMapSubmonoid R' S) (S := K') ?_).toMulEquiv.isField
      (Field.toIsField K')
  rintro _ ⟨s, hs, rfl⟩
  have hs₀ : s ≠ 0 := by
    rintro rfl
    simpa using IsLocalization.map_units K'
      (⟨_, Algebra.mem_algebraMapSubmonoid_of_mem ⟨0, hs⟩⟩ : Algebra.algebraMapSubmonoid R' S)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hs₀ hϖ
  exact (hm.map (algebraMap R R')).isUnit_iff.mpr (by simpa using h.pow m)

/-- Let `F` be a function on a nonempty set `S` with values in a torsion-free algebra `K` over a
discrete valuation ring `R`, for example its fraction field, that has a nonzero common denominator
`d` in `R`. Then `F` has a value on `S` such that all its values on `S` are multiples of this one by
elements of `R`. -/
theorem IsDiscreteValuationRing.exists_mem_forall_eq_mul_algebraMap {R K α : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Ring K] [Algebra R K] [Module.IsTorsionFree R K]
    {S : Set α} (hS : S.Nonempty) {F : α → K} {d : R} (hd : d ≠ 0)
    (h : ∀ a ∈ S, d • F a ∈ (algebraMap R K).range) :
    ∃ a ∈ S, ∀ b ∈ S, ∃ c, F b = F a * algebraMap R K c := by
  choose! r hr using h
  obtain ⟨a, ha, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ S) (fun a ↦ addVal R (r a)) hS
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  obtain ⟨c, hc⟩ := addVal_le_iff_dvd.mp ((le_total _ _).elim id (hmin hb))
  refine ⟨c, smul_right_injective K hd ?_⟩
  simp only [← smul_mul_assoc, ← hr _ ha, ← hr _ hb, hc, map_mul]

/-- A discrete valuation ring has an irreducible element (uniformizer) whose image in its
fraction ring is a unit. -/
theorem IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommSemiring K] [Algebra R K] [IsFractionRing R K] :
    ∃ (ϖ : R) (π : Kˣ), Irreducible ϖ ∧ algebraMap R K ϖ = π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ := IsLocalization.map_units K ⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩
  exact ⟨ϖ, hπ.unit, hϖ, hπ.unit_spec.symm⟩

/-- Let `π` be the image in the fraction field `K` of a uniformizer of a discrete valuation ring
`R`. Every unit of `K` is the product of a power of `π` and the image of a unit of `R`. -/
theorem IsDiscreteValuationRing.exists_eq_zpow_mul_unitsMap_algebraMap {R K : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
    (hϖ : Irreducible ϖ) {π : Kˣ} (hπ : (π : K) = algebraMap R K ϖ) (a : Kˣ) :
    ∃ (n : ℤ) (u : Rˣ), a = π ^ n * Units.map (algebraMap R K) u := by
  obtain ⟨n, u, hu⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ a.ne_zero
  exact ⟨n, u, Units.ext (by simp [hu, hπ, Units.smul_def, Algebra.smul_def, mul_comm])⟩

/-- A group acting compatibly on a discrete valuation ring `R` and on its fraction field `K` moves
every element of `K` by a unit of `R`. -/
theorem IsDiscreteValuationRing.exists_smul_eq_units_smul {G R K : Type*} [Group G] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [MulSemiringAction G R] [MulSemiringAction G K] [SMulDistribClass G R K] (g : G) (x : K) :
    ∃ u : Rˣ, g • x = u • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by simp⟩
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  -- Write `x = u ϖⁿ` and `g • ϖ = w ϖ`. Then `g • x = (g • u) wⁿ ϖⁿ`.
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ hx
  obtain ⟨w, hw⟩ := associated_of_irreducible R hϖ (hϖ.smul g)
  have h0 : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  have hgϖ : g • algebraMap R K ϖ = algebraMap R K w * algebraMap R K ϖ := by
    rw [← algebraMap.smul', ← hw, map_mul, mul_comm]
  have hϖn : g • algebraMap R K ϖ ^ n = w ^ n • algebraMap R K ϖ ^ n := by
    simpa [Units.smul_def, Algebra.smul_def] using TauCeti.smul_val_zpow_eq_map_zpow_mul
      (algebraMap R K : R →* K) (t := Units.mk0 _ h0) hgϖ n
  let v : Rˣ := Units.map (MulDistribMulAction.toMonoidHom R g) u
  have hu (y : K) : g • u • y = v • g • y := by simp [v, Units.smul_def, smul_distrib_smul]
  exact ⟨v * w ^ n * u⁻¹, by simp only [hu, hϖn, mul_smul, inv_smul_smul]⟩

/-- Let `V` be a vector space over the fraction field `K` of a discrete valuation ring `R`, with a
semilinear action of a group `G`. An `R`-submodule `N` of `V` contains `x • g • v` exactly when it
contains `g • x • v`, although `g` need not fix the scalar `x` of `K`. -/
theorem IsDiscreteValuationRing.smul_smul_mem_iff {G R K V : Type*} [Group G] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [MulSemiringAction G R] [MulSemiringAction G K] [SMulDistribClass G R K] [AddCommGroup V]
    [Module R V] [Module K V] [IsScalarTower R K V] [DistribMulAction G V] [SMulDistribClass G K V]
    {N : Submodule R V} {g : G} {x : K} {v : V} : x • g • v ∈ N ↔ g • x • v ∈ N := by
  obtain ⟨u, hu⟩ := exists_smul_eq_units_smul (R := R) g x
  rw [smul_distrib_smul g x v, hu, Units.smul_def, smul_assoc, N.smul_mem_iff_of_isUnit u.isUnit]
