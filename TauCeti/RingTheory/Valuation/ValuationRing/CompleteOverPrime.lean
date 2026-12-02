/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Order.Filter.Germ
import TauCeti.Order.Filter.Germ.RingTheory
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Complete absolutely integrally closed valuation rings over primes

Constructs an `a`-adically complete, absolutely integrally closed valuation domain `W` and a ring
homomorphism `y : B →+* W` with `y a ≠ 0` sending a prime ideal `q ∋ a` into non-units whenever
`a` is not nilpotent in `B_q` (in particular, for any regular `a` in a proper ideal `q`).

## References

* Adapted from `New.Variety.exists_cell_over` in
  `src/Lib/PadicComparison/Descent/TestCovers.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
open Filter Ideal
universe u
namespace TauCeti

/-- Given a prime ideal `q` containing `a` such that `a` is not nilpotent in `B_q`, there exist an
`a`-adically complete, absolutely integrally closed valuation domain `W` in the same universe as
`B` and a ring homomorphism `y : B →+* W` with `y a ≠ 0` sending `q` into non-units. -/
theorem exists_isAdicComplete_valuationRing_of_not_isNilpotent {B : Type u} [CommRing B] {a : B}
    {q : Ideal B} [q.IsPrime] (ha : a ∈ q)
    (ha_nil : ¬IsNilpotent (algebraMap B (Localization.AtPrime q) a)) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (y : B →+* W),
      IsAdicComplete (span {y a}) W ∧ y a ≠ 0 ∧ ∀ z ∈ q, ¬IsUnit (y z) := by
  let L : Type u := Localization.AtPrime q
  let aL : L := algebraMap B L a
  let A : Type u := Localization.Away aL
  have : Nontrivial A := nontrivial_of_ne 1 0 fun h ↦ by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers aL) A).mp
      (by rw [map_one, map_zero, h] : algebraMap L A 1 = algebraMap L A 0)
    exact ha_nil ⟨n, by simpa only [mul_one, mul_zero] using hn⟩
  obtain ⟨P, _⟩ := Ideal.exists_maximal A
  let fLK : L →+* AlgebraicClosure P.ResidueField :=
    (algebraMap P.ResidueField _).comp ((algebraMap A P.ResidueField).comp (algebraMap L A))
  obtain ⟨U, hU, hU_loc⟩ := IsLocalRing.exists_factor_valuationRing fLK
  let φ₀ : B →+* U := (fLK.codRestrict U.toSubring hU).comp (algebraMap B L)
  have hφ₀_ne : φ₀ a ≠ 0 := fun h0 ↦
    (((IsLocalization.Away.algebraMap_isUnit (S := A) aL).map (algebraMap A P.ResidueField)).map
      (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField))).ne_zero <| by
      simpa only [φ₀, fLK, aL, RingHom.comp_apply, RingHom.codRestrict_apply,
        ZeroMemClass.coe_zero] using congrArg Subtype.val h0
  have hφ₀_nu (z : B) (hz : z ∈ q) : ¬IsUnit (φ₀ z) := fun hu ↦
    (IsLocalization.AtPrime.isUnit_to_map_iff L q z).mp (hU_loc.map_nonunit _ hu) hz
  let G : Type u := (hyperfilter ℕ).Germ U
  let ι : U →+* G := algebraMap U G
  let t : G := ι (φ₀ a)
  have hG_reg : IsRegular t := (isRegular_iff_ne_zero.mpr hφ₀_ne).germ_const
  have : IsLocalHom ι := Germ.isLocalHom_algebraMap
  have ht_nu : ¬IsUnit t := fun h ↦ hφ₀_nu a ha (isUnit_of_map_unit ι _ h)
  let W : Type u := AdicCompletion (span {t}) G
  let π : G →+* W := algebraMap G W
  have hπ : Function.Surjective π := AdicCompletion.of_surjective_iff.mpr <|
    Germ.isPrecomplete_span_singleton_of_le_atTop Nat.hyperfilter_le_atTop t
  have : Nontrivial G := nontrivial_of_ne t 1 fun h ↦ ht_nu (h ▸ isUnit_one)
  have : IsLocalHom π := AdicCompletion.isLocalHom_algebraMap_of_le_jacobson <|
    (span_singleton_le_iff_mem _).mpr <|
    (IsLocalRing.ringJacobson_eq_maximalIdeal G).symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr ht_nu
  have hmap : (span {t}).map π = span {π t} := by rw [Ideal.map_span, Set.image_singleton]
  have : IsAdicComplete (span {π t}) W := hmap ▸
    (IsAdicComplete.map_algebraMap_iff (span {t}) W).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  have : Nontrivial W :=
    nontrivial_of_ne (π t) 1 fun h ↦ ht_nu (isUnit_of_map_unit π t (h ▸ isUnit_one))
  have : PreValuationRing W := hπ.preValuationRing π.toMulHom
  have : NoZeroDivisors W := hG_reg.adicCompletion.noZeroDivisors_of_isHausdorff
  have : IsDomain W := NoZeroDivisors.to_isDomain W
  exact ⟨W, inferInstance, inferInstance, hπ.valuationRing π, .of_surjective π hπ,
    (π.comp ι).comp φ₀, inferInstance, hG_reg.adicCompletion.ne_zero,
    fun z hz hu ↦ hφ₀_nu z hz (isUnit_of_map_unit (π.comp ι) (φ₀ z) hu)⟩

/-- Given a regular element `a ∈ B` in a proper ideal `q`, there exist an `a`-adically complete,
absolutely integrally closed valuation domain `W` in the same universe as `B` and a ring
homomorphism `y : B →+* W` with `y a ≠ 0` sending `q` into non-units. -/
theorem exists_isAdicComplete_valuationRing_of_isRegular {B : Type u} [CommRing B] {a : B}
    {q : Ideal B} (hq : q ≠ ⊤) (ha_reg : IsRegular a) (ha : a ∈ q) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (y : B →+* W),
      IsAdicComplete (span {y a}) W ∧ y a ≠ 0 ∧ ∀ z ∈ q, ¬IsUnit (y z) := by
  obtain ⟨m, _, hqm⟩ := Ideal.exists_le_maximal q hq
  have ha_nil : ¬IsNilpotent (algebraMap B (Localization.AtPrime m) a) := fun ⟨n, hn⟩ ↦ by
    obtain ⟨⟨s, hs⟩, hmul⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp
      (map_pow (algebraMap B (Localization.AtPrime m)) a n ▸ hn)
    exact hs (((ha_reg.pow n).right (hmul.trans (zero_mul _).symm) : s = 0) ▸ m.zero_mem)
  obtain ⟨W, h1, h2, h3, h4, y, hcomp, hne, hnu⟩ :=
    exists_isAdicComplete_valuationRing_of_not_isNilpotent (hqm ha) ha_nil
  exact ⟨W, h1, h2, h3, h4, y, hcomp, hne, fun z hz ↦ hnu z (hqm hz)⟩

/-- Any `PreValuationRing` `U` with a regular non-unit `u` admits a local ring homomorphism
`φ : U →+* W` into a `(φ u)`-adically complete, absolutely integrally closed valuation domain `W`
in the same universe with `φ u ≠ 0`. -/
theorem exists_isAdicComplete_of_preValuationRing {U : Type u} [CommRing U] [PreValuationRing U]
    {u : U} (hu_reg : IsRegular u) (hu : ¬IsUnit u) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (φ : U →+* W),
      IsAdicComplete (span {φ u}) W ∧ φ u ≠ 0 ∧ IsLocalHom φ := by
  have : Nontrivial U := nontrivial_of_ne u 1 fun h ↦ hu (h ▸ isUnit_one)
  obtain ⟨W, h1, h2, h3, h4, φ, hcomp, hne, hnu⟩ :=
    exists_isAdicComplete_valuationRing_of_isRegular
      (IsLocalRing.maximalIdeal.isMaximal U).ne_top hu_reg ((IsLocalRing.mem_maximalIdeal _).mpr hu)
  exact ⟨W, h1, h2, h3, h4, φ, hcomp, hne,
    ⟨fun z hz ↦ by_contra fun hzu ↦ hnu z ((IsLocalRing.mem_maximalIdeal _).mpr hzu) hz⟩⟩

end TauCeti
