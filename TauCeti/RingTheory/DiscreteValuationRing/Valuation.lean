/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

import TauCeti.Algebra.Group.Submonoid.Finiteness
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.Valuation.ZPow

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
* `TauCeti.IsDiscreteValuationRing.valuation_algebraMap_le_exp_neg_iff`: the powers of the maximal
  ideal of `R` in terms of the valuation.
* `TauCeti.IsDiscreteValuationRing.valuation_le_exp_neg_iff_exists_eq_algebraMap`: divisibility by a
  power of an irreducible element in terms of the valuation, for elements of `K`.
* `TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible`: an irreducible element
  is a uniformizer.
* `TauCeti.IsDiscreteValuationRing.integers_valuation_maximalIdeal`: `R` is the ring of integers of
  the valuation of `K`, and
  `TauCeti.IsDiscreteValuationRing.mem_range_algebraMap_iff_valuation_le_one` says that the
  elements of `K` of valuation at most `1` are those of `R`.
* `TauCeti.IsDiscreteValuationRing.valuationOfNeZero_eq_one_iff_exists_units_map`: the elements of
  `Kˣ` of valuation one are the units of `R`.
* `TauCeti.IsDiscreteValuationRing.toAdd_valuationOfNeZero_nonpos_iff`: the elements of `Kˣ` whose
  valuation has a nonpositive logarithm are those of `R`.
* `TauCeti.IsDiscreteValuationRing.exists_fg_forall_mem_range_algebraMap`: **Gordan's lemma** for
  the elements of a group on which finitely many homomorphisms to `Kˣ` have values in `R`.
* `TauCeti.IsDiscreteValuationRing.quotientUnitsAddEquivInt`: the isomorphism `Kˣ / Rˣ ≃ ℤ` given by
  the logarithm of the normalized valuation, which is `-1` on uniformizers.
* `TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible`: a homomorphism of discrete
  valuation rings with an irreducible element in its image preserves the valuations of the fraction
  fields.
* `Valuation.Integers.isDiscreteValuationRing_of_map_eq_one`: the ring of integers of a `ℤ`-valued
  additive valuation which takes the value `1` on it is a discrete valuation ring, in which the
  elements of valuation `1` are irreducible (`Valuation.Integers.irreducible_of_map_eq_one`).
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
    (maximalIdeal R).valuation K (algebraMap R K π ^ m) = WithZero.exp (-m) :=
  Valuation.map_zpow_of_eq_exp_neg_one _ (valuation_algebraMap_of_irreducible K hπ) m

/-- An element of a discrete valuation ring has normalized valuation at most `exp (-n)` exactly when
it lies in the `n`-th power of the maximal ideal. -/
theorem valuation_algebraMap_le_exp_neg_iff {x : R} {n : ℕ} :
    (maximalIdeal R).valuation K (algebraMap R K x) ≤ WithZero.exp (-(n : ℤ)) ↔
      x ∈ IsLocalRing.maximalIdeal R ^ n := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    asIdeal_maximalIdeal]

/-- An element of the fraction field of a discrete valuation ring with uniformizer `π` has
normalized valuation at most `exp (-n)` exactly when it belongs to the ring and is divisible by
`π ^ n`. -/
theorem valuation_le_exp_neg_iff_exists_eq_algebraMap {π : R} (hπ : Irreducible π) {x : K} {n : ℕ} :
    (maximalIdeal R).valuation K x ≤ WithZero.exp (-(n : ℤ)) ↔
      ∃ c, x = algebraMap R K (π ^ n * c) := by
  have key {y : R} : (maximalIdeal R).valuation K (algebraMap R K y) ≤ WithZero.exp (-(n : ℤ)) ↔
      π ^ n ∣ y := by
    rw [valuation_algebraMap_le_exp_neg_iff, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := exists_lift_of_le_one
      (hx.trans <| WithZero.exp_zero (M := ℤ) ▸ WithZero.exp_le_exp.2 (by omega))
    exact (key.1 hx).imp fun c hc ↦ congrArg _ hc
  · rintro ⟨c, rfl⟩
    exact key.2 (dvd_mul_right _ _)

/-- An irreducible element of a discrete valuation ring is a uniformizer of the normalized discrete
valuation of the fraction field. -/
theorem isUniformizer_algebraMap_of_irreducible {π : R} (hπ : Irreducible π) :
    ((maximalIdeal R).valuation K).IsUniformizer (algebraMap R K π) := by
  have hv := valuation_algebraMap_of_irreducible K hπ
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨_, hv⟩, Units.val_mk0, hv]

/-- A discrete valuation ring is the ring of integers of the normalized valuation of its fraction
field. -/
theorem integers_valuation_maximalIdeal : ((maximalIdeal R).valuation K).Integers R where
  hom_inj := IsFractionRing.injective R K
  map_le_one := (maximalIdeal R).valuation_le_one
  exists_of_le_one _ := exists_lift_of_le_one

/-- An element of the fraction field of a discrete valuation ring lies in the ring exactly when its
normalized valuation is at most `1`. -/
theorem mem_range_algebraMap_iff_valuation_le_one {x : K} :
    x ∈ (algebraMap R K).range ↔ (maximalIdeal R).valuation K x ≤ 1 :=
  ⟨fun ⟨r, hr⟩ ↦ hr ▸ (maximalIdeal R).valuation_le_one r, exists_lift_of_le_one⟩

variable {K} in
/-- An element of `Kˣ` has normalized valuation one exactly when it is the image of a unit of the
discrete valuation ring `R`. -/
theorem valuationOfNeZero_eq_one_iff_exists_units_map {x : Kˣ} :
    (maximalIdeal R).valuationOfNeZero x = 1 ↔
      ∃ r : Rˣ, Units.map (algebraMap R K : R →* K) r = x := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ HeightOneSpectrum.valuation_of_unit_eq _ r⟩
  have hv := integers_valuation_maximalIdeal (R := R) K
  rw [HeightOneSpectrum.valuationOfNeZero_eq_one_iff] at h
  obtain ⟨r, hr⟩ := hv.exists_of_le_one h.le
  have hu : IsUnit r := hv.isUnit_of_one (hr ▸ x.isUnit) (hr ▸ h)
  exact ⟨hu.unit, Units.ext (by rw [Units.coe_map, MonoidHom.coe_ofClass, hu.unit_spec, hr])⟩

variable {K} in
/-- An element of `Kˣ` is in the discrete valuation ring `R` exactly when the logarithm of its
normalized multiplicative valuation is at most `0`. -/
theorem toAdd_valuationOfNeZero_nonpos_iff {x : Kˣ} :
    ((maximalIdeal R).valuationOfNeZero x).toAdd ≤ 0 ↔ (x : K) ∈ (algebraMap R K).range := by
  rw [mem_range_algebraMap_iff_valuation_le_one, ← HeightOneSpectrum.valuationOfNeZero_eq,
    ← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one]

variable {K} in
/-- **Gordan's lemma for homomorphisms to `Kˣ`.** Let `K` be the fraction field of a discrete
valuation ring `R`, and let `χ i` and `ψ j` be finitely many homomorphisms from a group `Z` to `Kˣ`.
The monoid of the elements `z` with `χ i z ∈ R` for all `i` is finitely generated modulo the
subgroup of the elements on which every `ψ j` has values in `Rˣ`. -/
theorem exists_fg_forall_mem_range_algebraMap {Z ι κ : Type*} [Group Z] [Finite ι] [Finite κ]
    (χ : ι → Z →* Kˣ) (ψ : κ → Z →* Kˣ) :
    ∃ T : Submonoid Z, T.FG ∧ (∀ t ∈ T, ∀ i, (χ i t : K) ∈ (algebraMap R K).range) ∧
      ∀ z, (∀ i, (χ i z : K) ∈ (algebraMap R K).range) → ∃ t ∈ T, ∀ j, ∃ r : Rˣ,
        Units.map (algebraMap R K : R →* K) r = ψ j (t⁻¹ * z) := by
  let v := (maximalIdeal R).valuationOfNeZero (K := K)
  -- The logarithms of the valuations of all `χ i z` and `ψ j z`.
  let V : Z →* Multiplicative (ι ⊕ κ → ℤ) := (MulEquiv.piMultiplicative _).symm.toMonoidHom.comp
    (MonoidHom.pi (Sum.elim (fun i ↦ v.comp (χ i)) fun j ↦ v.comp (ψ j)))
  have hχ (i z) : (V z).toAdd (.inl i) = (v (χ i z)).toAdd := rfl
  have hψ (j z) : (V z).toAdd (.inr j) = (v (ψ j z)).toAdd := rfl
  obtain ⟨T, hT, hTχ, hχT⟩ := V.exists_fg_forall_nonneg
    fun i : ι ↦ -Pi.evalAddMonoidHom (fun _ ↦ ℤ) (Sum.inl i)
  simp only [neg_apply, Pi.evalAddMonoidHom_apply, hχ, neg_nonneg, v,
    toAdd_valuationOfNeZero_nonpos_iff] at hTχ hχT
  refine ⟨T, hT, hTχ, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, htz⟩ := hχT z hz
  refine ⟨t, ht, fun j ↦ valuationOfNeZero_eq_one_iff_exists_units_map.1 ?_⟩
  rw [← toAdd_eq_zero, ← hψ, map_mul, map_inv, htz, inv_mul_cancel, toAdd_one, Pi.zero_apply]

variable (R) in
/-- The units of a discrete valuation ring `R` are the kernel of the logarithm of the normalized
valuation on `Kˣ`. -/
private lemma range_units_map_eq_ker_valuationOfNeZero :
    (Units.map (algebraMap R K : R →* K)).toAdditive.range =
      ((maximalIdeal R).valuationOfNeZero (K := K)).toAdditiveLeft.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, MonoidHom.toAdditiveLeft_apply_apply, toAdd_eq_zero,
    valuationOfNeZero_eq_one_iff_exists_units_map, MonoidHom.coe_toAdditive_range,
    Additive.mem_toAddSubgroup, MonoidHom.mem_range]

variable (R) in
/-- **`Kˣ / Rˣ ≃ ℤ`** for a discrete valuation ring `R` with fraction field `K`, sending the class
of `x` to the logarithm of its normalized multiplicative valuation. The class of a uniformizer goes
to `-1`, so this is the negative of the normalized additive valuation. -/
noncomputable def quotientUnitsAddEquivInt :
    Additive Kˣ ⧸ (Units.map (algebraMap R K : R →* K)).toAdditive.range ≃+ ℤ :=
  QuotientAddGroup.liftEquiv _
    ((maximalIdeal R).toAdditiveLeft_valuationOfNeZero_surjective K)
    (range_units_map_eq_ker_valuationOfNeZero R K)

/-- `quotientUnitsAddEquivInt` sends the class of `x` to the logarithm of its valuation. -/
-- Not `@[simp]`: `simp` rewrites the subgroup in the type of the class by
-- `MonoidHom.coe_toAdditive_range`, so the left-hand side is not in simp normal form.
theorem quotientUnitsAddEquivInt_mk (x : Additive Kˣ) :
    quotientUnitsAddEquivInt R K (QuotientAddGroup.mk x) =
      ((maximalIdeal R).valuationOfNeZero x.toMul).toAdd := by
  rw [quotientUnitsAddEquivInt, QuotientAddGroup.liftEquiv_mk,
    MonoidHom.toAdditiveLeft_apply_apply]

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
  let := φ.toAlgebra
  have hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S := by
    rw [hπ.maximalIdeal_eq, hφπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      RingHom.algebraMap_toAlgebra]
  have key (a : R) : (maximalIdeal S).valuation E (σ (algebraMap R K a)) =
      (maximalIdeal R).valuation K (algebraMap R K a) := by
    rw [hσ, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      intValuation_maximalIdeal, intValuation_maximalIdeal,
      ← addVal_algebraMap_of_map_maximalIdeal_eq hm a, RingHom.algebraMap_toAlgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, map_div₀, key, key]

end TauCeti.IsDiscreteValuationRing

namespace Valuation.Integers

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)} {ϖ : R}

/-- If `R` is the ring of integers of an additive valuation with values in `ℤ`, every element of
valuation `1` is irreducible. -/
theorem irreducible_of_map_eq_one
    (hR : (AddValuation.toValuation v).Integers R) (hϖ : v (algebraMap R K ϖ) = 1) :
    Irreducible ϖ := by
  have hunit {x : R} : IsUnit x ↔ v (algebraMap R K x) = 0 := by
    rw [hR.isUnit_iff_valuation_eq_one, ← (AddValuation.toValuation v).map_one,
      AddValuation.toValuation_eq_toValuation_iff, v.map_one]
  refine ⟨fun h ↦ by simp [hunit, hϖ] at h, fun a b hab ↦ ?_⟩
  have ha := hR.zero_le_map_algebraMap a
  have hb := hR.zero_le_map_algebraMap b
  rw [hab, _root_.map_mul, v.map_mul] at hϖ
  rw [hunit, hunit]
  generalize v (algebraMap R K a) = x at *
  generalize v (algebraMap R K b) = y at *
  induction x using WithTop.recTopCoe with
  | top => simp at hϖ
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => simp at hϖ
    | coe y => norm_cast at *; omega

/-- If the additive valuation `v` with values in `ℤ` takes the value `1` on its ring of integers
`R`, then `R` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_map_eq_one [IsDomain R]
    (hR : (AddValuation.toValuation v).Integers R) (hϖ : v (algebraMap R K ϖ) = 1) :
    IsDiscreteValuationRing R := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖ, hR.irreducible_of_map_eq_one hϖ, fun {x} hx ↦ ?_⟩
  have hx0 : algebraMap R K x ≠ 0 := (map_ne_zero_iff _ hR.hom_inj).mpr hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx0)
  have hnn := hR.zero_le_map_algebraMap x
  rw [← hn] at hnn
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (WithTop.coe_nonneg.mp hnn)
  have hpow : v (algebraMap R K (ϖ ^ n)) = v (algebraMap R K x) := by
    rw [_root_.map_pow, AddValuation.map_pow_of_map_eq_one hϖ, ← hn]
  have hpow := (AddValuation.toValuation_eq_toValuation_iff v).mpr hpow
  exact ⟨n, associated_of_dvd_dvd (hR.dvd_of_le hpow.ge) (hR.dvd_of_le hpow.le)⟩

end Valuation.Integers
