/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PowerSeries.Quotient.Adic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.AdicCompletion.Localization.RegularPair
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.PowerSeries.Quotient.DiscreteValuationRing
import TauCeti.RingTheory.Regular.Pair

/-!
# Power series in a fraction

Write `S = A⟦X⟧ / (ξ - pX)`. When `[ξ, p]` is weakly regular, `S[1/p]` is separated for
the image of `X`, and the inclusion of constants identifies its finite quotients with
`A[1/p] / (ξⁿ)`. In particular one can evaluate these series in the `ξ`-adic completion of
`A[1/p]` without imposing a uniqueness condition on their coefficients.

The motivating example is the auxiliary series ring in Fontaine–Ouyang, *Theory of p-adic
Galois representations*, Lemma 6.12, pp. 119–121.
-/

public section

open Ideal RingTheory.Sequence

namespace PowerSeries

variable {A : Type*} [CommRing A]

/-- The formal power series quotient imposing the relation `pX = ξ`. -/
abbrev LinearQuotient (p ξ : A) := A⟦X⟧ ⧸ span {C ξ - C p * X}

namespace LinearQuotient

variable (p ξ : A)

local notation "J" => span {C ξ - C p * X}
local notation "S" => LinearQuotient p ξ
local notation "T" => Ideal.Quotient.mk J X
local notation "B" => Localization.Away (algebraMap A S p)
local notation "ι" => algebraMap S B

/-- The defining relation in the quotient, in terms of the coefficient map. -/
theorem algebraMap_eq_mul_mk_X : algebraMap A S ξ = algebraMap A S p * T := by
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
    Ideal.Quotient.eq]
  exact mem_span_singleton_self _

/-- The coefficient map after inverting `p`. -/
noncomputable def ofAway : Localization.Away p →ₐ[A] B :=
  IsLocalization.Away.liftAlgHom p (f := Algebra.ofId A B) (by
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A S B]
    exact IsLocalization.Away.algebraMap_isUnit _)

/-- After inverting `p`, the images of `ξ` and the variable generate the same ideal. -/
theorem span_ofAway_eq_span_mk_X :
    span {ofAway p ξ (algebraMap A _ ξ)} = span {ι T} := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A S B, algebraMap_eq_mul_mk_X,
    map_mul, span_singleton_mul_left_unit (IsLocalization.Away.algebraMap_isUnit _)]

/-- Every element of the localized quotient agrees with a constant modulo `ξ`. -/
theorem exists_dvd_sub_ofAway (y : B) :
    ∃ x, ofAway p ξ (algebraMap A _ ξ) ∣ y - ofAway p ξ x := by
  obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj (algebraMap A S p) y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g', hg⟩ := exists_mk_eq_algebraMap_add_mk_X_mul J g
  have hu₀ : IsUnit (algebraMap A (Localization.Away p) p ^ k) :=
    IsLocalization.Away.algebraMap_pow_isUnit p k
  obtain ⟨u, hu⟩ := hu₀
  refine ⟨algebraMap A _ (constantCoeff g) * ↑u⁻¹, ?_⟩
  have hclear : ofAway p ξ ↑u = ι (algebraMap A S p) ^ k := by
    rw [hu, map_pow, AlgHom.commutes, IsScalarTower.algebraMap_apply A S B]
  rw [← mem_span_singleton, span_ofAway_eq_span_mk_X, mem_span_singleton,
    ← (u.isUnit.map (ofAway p ξ)).dvd_mul_right, sub_mul, ← map_mul]
  rw [mul_assoc, u.inv_mul, mul_one, hclear, hz, hg]
  simp only [AlgHom.commutes, IsScalarTower.algebraMap_apply A S B, map_add, map_mul,
    add_sub_cancel_left, dvd_mul_right]

variable {p ξ}

/-- Separation of the localized quotient for the image of `ξ`. -/
theorem isHausdorff_ofAway (h : IsWeaklyRegular A [ξ, p]) :
    IsHausdorff (span {ofAway p ξ (algebraMap A _ ξ)}) B := by
  rw [span_ofAway_eq_span_mk_X]
  have hf : constantCoeff (C ξ - C p * X) = ξ := by simp
  have hξ := (isWeaklyRegular_cons_iff A ξ [p]).mp h |>.1
  have := isAdicComplete_quotient_mk_X (f := C ξ - C p * X) (hf.symm ▸ hξ)
  exact (isWeaklyRegular_mk_X_algebraMap hf h).isHausdorff_localizationAway B

/-- The coefficient map reflects divisibility by every power of `ξ` after inverting `p`. -/
theorem pow_dvd_ofAway_iff (h : IsWeaklyRegular A [ξ, p]) {n : ℕ} {x : Localization.Away p} :
    ofAway p ξ (algebraMap A _ ξ) ^ n ∣ ofAway p ξ x ↔ algebraMap A _ ξ ^ n ∣ x := by
  have hf : constantCoeff (C ξ - C p * X) = ξ := by simp
  have ht := isWeaklyRegular_mk_X_algebraMap hf h
  refine ⟨TauCeti.pow_dvd_of_map_pow_dvd (ofAway p ξ) ?_ fun a ha ↦ ?_,
    fun hx ↦ by simpa only [map_pow] using map_dvd (ofAway p ξ) hx⟩
  · have hT := (isWeaklyRegular_cons_iff S T [algebraMap A S p]).mp ht |>.1
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A S B, algebraMap_eq_mul_mk_X, map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit _).isRegular.mul
      (isLeftRegular_iff_isRegular.mp
        (hT.of_isLocalization B (Submonoid.powers (algebraMap A S p))))
  · obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj p a
    rw [← (IsLocalization.Away.algebraMap_pow_isUnit p k).dvd_mul_right, hb]
    have hd := ha.mul_right (ofAway p ξ (algebraMap A _ p ^ k))
    rw [← map_mul, hb, ← mem_span_singleton, span_ofAway_eq_span_mk_X,
      mem_span_singleton, AlgHom.commutes, IsScalarTower.algebraMap_apply A S B] at hd
    have hb' := ht.algebraMap_pow_dvd_algebraMap_iff B (n := 1) (x := algebraMap A S b)
    rw [pow_one, pow_one] at hb'
    replace hb' := hb'.mp hd
    rw [← Ideal.Quotient.mk_algebraMap, mk_X_dvd_mk_iff hf, ← C_eq_algebraMap,
      constantCoeff_C, mem_span_singleton] at hb'
    exact map_dvd _ hb'

/-- The finite quotients of `S[1/p]` by powers of the variable are the corresponding
`ξ`-power quotients of the coefficient ring with `p` inverted. -/
noncomputable def quotientEquiv (h : IsWeaklyRegular A [ξ, p]) (n : ℕ) :
    (Localization.Away p ⧸ span {algebraMap A (Localization.Away p) ξ} ^ n) ≃+*
      (B ⧸ span {ι T} ^ n) :=
  (RingEquiv.ofBijective _ (Ideal.quotientMap_pow_bijective (ofAway p ξ).toRingHom
    (ξ := algebraMap A _ ξ) rfl (exists_dvd_sub_ofAway p ξ) n
    fun _ hx ↦ (pow_dvd_ofAway_iff h).mp hx)).trans
    (Ideal.quotEquivOfEq (congrArg (· ^ n) (span_ofAway_eq_span_mk_X p ξ)))

/-- The finite quotient comparison acts on representatives by the coefficient map. -/
@[simp]
theorem quotientEquiv_mk (h : IsWeaklyRegular A [ξ, p]) (n : ℕ) (a : Localization.Away p) :
    quotientEquiv h n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ofAway p ξ a) := by
  simp [quotientEquiv, Ideal.quotientMap_mk]

/-- At every finite level the inverse comparison sends the variable to `ξ / p`. -/
@[simp]
theorem quotientEquiv_symm_mk_X (h : IsWeaklyRegular A [ξ, p]) (n : ℕ) :
    (quotientEquiv h n).symm (algebraMap S (B ⧸ span {ι T} ^ n) T) =
      Ideal.Quotient.mk _
        (algebraMap A (Localization.Away p) ξ * IsLocalization.Away.invSelf p) := by
  apply (quotientEquiv h n).injective
  rw [RingEquiv.apply_symm_apply, quotientEquiv_mk,
    IsScalarTower.algebraMap_apply S B (B ⧸ span {ι T} ^ n) T, Ideal.Quotient.algebraMap_eq]
  congr 1
  have hu : IsUnit (ι (algebraMap A S p)) := IsLocalization.Away.algebraMap_isUnit _
  apply hu.mul_left_cancel
  rw [← map_mul, ← algebraMap_eq_mul_mk_X, ← IsScalarTower.algebraMap_apply A S B,
    ← IsScalarTower.algebraMap_apply A S B, ← (ofAway p ξ).commutes p, ← map_mul]
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, AlgHom.commutes]

end LinearQuotient

end PowerSeries
