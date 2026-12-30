/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.PowerSeries.Quotient.Adic
public import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Localization.RegularPair
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.RingTheory.PowerSeries.Quotient.DiscreteValuationRing
import TauCeti.RingTheory.Regular.Localization.Basic

/-!
# Power series in a fraction

Write `S = A⟦X⟧ / (ξ - pX)`. The inclusion of constants identifies the finite
`X`-power quotients of `S[1/p]` with
`A[1/p] / (ξⁿ)`. In particular one can evaluate these series in the `ξ`-adic completion of
`A[1/p]` without imposing a uniqueness condition on their coefficients. When `[ξ, p]`
is weakly regular, `S[1/p]` is also separated for the image of `X`.

The motivating example is the auxiliary series ring in Fontaine–Ouyang, *Theory of p-adic
Galois representations*, Lemma 6.12, pp. 119–121.
-/

public section

open Ideal PowerSeries RingTheory.Sequence

namespace TauCeti.PowerSeries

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
  Localization.awayMapₐ (Algebra.ofId A S) p

/-- The localized coefficient map sends the fraction `ξ / p` to the series variable. -/
@[simp]
theorem ofAway_divBy : ofAway p ξ (Localization.divBy ξ p) = ι T := by
  rw [ofAway, Localization.awayMapₐ]
  erw [IsLocalization.Away.mapₐ_apply, RingHom.awayMap_divBy]
  -- The denominator also indexes the localization, so rewriting just the numerator
  -- requires first reading the underlying ring map of Algebra.ofId as the algebra map.
  change Localization.divBy (algebraMap A S ξ) (algebraMap A S p) = ι T
  rw [algebraMap_eq_mul_mk_X, Localization.divBy_mul_cancel_left]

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

/-- If `[ξ, p]` is weakly regular, the localized quotient is separated for the image of `ξ`. -/
theorem isHausdorff_ofAway (h : IsWeaklyRegular A [ξ, p]) :
    IsHausdorff (span {ofAway p ξ (algebraMap A _ ξ)}) B := by
  rw [span_ofAway_eq_span_mk_X]
  have hf : constantCoeff (C ξ - C p * X) = ξ := by simp
  have hξ := (isWeaklyRegular_cons_iff A ξ [p]).mp h |>.1
  have := isAdicComplete_quotient_mk_X (f := C ξ - C p * X) (hf.symm ▸ hξ)
  exact (isWeaklyRegular_mk_X_algebraMap hf h).isHausdorff_localizationAway B

/-- The coefficient map reflects divisibility by every power of `ξ` after inverting `p`. -/
theorem pow_dvd_ofAway_iff {n : ℕ} {x : Localization.Away p} :
    ofAway p ξ (algebraMap A _ ξ) ^ n ∣ ofAway p ξ x ↔ algebraMap A _ ξ ^ n ∣ x := by
  refine ⟨fun hd ↦ ?_, fun hx ↦ by simpa only [map_pow] using map_dvd (ofAway p ξ) hx⟩
  -- Evaluate the variable at the nilpotent class of ξ/p modulo ξⁿ.
  let L := Localization.Away p
  let I := span {algebraMap A L ξ ^ n}
  let q := Ideal.Quotient.mk I
  let t := q (Localization.divBy ξ p)
  have ht : t ^ n = 0 := by
    dsimp only [t, q]
    rw [← Localization.algebraMap_mul_invSelf, ← map_pow, mul_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)
  let f : S →ₐ[A] L ⧸ I := Ideal.Quotient.liftₐ J (aevalOfPowEqZero t ht) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp ha
    simp only [map_mul, map_sub, aevalOfPowEqZero_X, C_eq_algebraMap, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply A L (L ⧸ I) ξ,
      IsScalarTower.algebraMap_apply A L (L ⧸ I) p, Ideal.Quotient.algebraMap_eq]
    dsimp only [t, q]
    rw [← map_mul, Localization.algebraMap_mul_divBy, sub_self, zero_mul]
  have hp : IsUnit (f (algebraMap A S p)) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A L (L ⧸ I)]
    exact (IsLocalization.Away.algebraMap_isUnit p).map _
  let g : B →ₐ[A] L ⧸ I := IsLocalization.Away.liftAlgHom _ hp
  have hg : g.comp (ofAway p ξ) = Ideal.Quotient.mkₐ A I :=
    (IsLocalization.algHom_subsingleton (Submonoid.powers p)).elim _ _
  have hg' (a : L) : g (ofAway p ξ a) = q a := AlgHom.congr_fun hg a
  obtain ⟨b, hb⟩ := hd
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hg', hb, map_mul,
    ← map_pow (ofAway p ξ), hg', show q (algebraMap A L ξ ^ n) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _), zero_mul]

variable (p ξ)

/-- The finite quotients of `S[1/p]` by powers of the variable are the corresponding
`ξ`-power quotients of the coefficient ring with `p` inverted. -/
noncomputable def quotientEquiv (n : ℕ) :
    (Localization.Away p ⧸ span {algebraMap A (Localization.Away p) ξ} ^ n) ≃+*
      (B ⧸ span {ι T} ^ n) :=
  (RingEquiv.ofBijective _ (Ideal.quotientMap_pow_bijective (ofAway p ξ).toRingHom
    (ξ := algebraMap A _ ξ) rfl (exists_dvd_sub_ofAway p ξ) n
    fun _ hx ↦ pow_dvd_ofAway_iff.mp hx)).trans
    (Ideal.quotEquivOfEq (congrArg (· ^ n) (span_ofAway_eq_span_mk_X p ξ)))

/-- The finite quotient comparison acts on representatives by the coefficient map. -/
@[simp]
theorem quotientEquiv_mk (n : ℕ) (a : Localization.Away p) :
    quotientEquiv p ξ n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ofAway p ξ a) := by
  simp [quotientEquiv, Ideal.quotientMap_mk]

/-- At every finite level the inverse comparison sends the variable to `ξ / p`. -/
@[simp]
theorem quotientEquiv_symm_mk_X (n : ℕ) :
    (quotientEquiv p ξ n).symm (algebraMap S (B ⧸ span {ι T} ^ n) T) =
      Ideal.Quotient.mk _
        (algebraMap A (Localization.Away p) ξ * IsLocalization.Away.invSelf p) := by
  apply (quotientEquiv p ξ n).injective
  rw [RingEquiv.apply_symm_apply, quotientEquiv_mk,
    IsScalarTower.algebraMap_apply S B (B ⧸ span {ι T} ^ n) T, Ideal.Quotient.algebraMap_eq,
    Localization.algebraMap_mul_invSelf, ofAway_divBy]

variable {p ξ} {I : Ideal (Localization.Away p)} (hI : I = span {algebraMap A _ ξ})

include hI in
/-- Evaluation at `ξ / p` in the completion of `A[1/p]` at the ideal generated by `ξ`. -/
noncomputable def toAdicCompletion : S →+* AdicCompletion I (Localization.Away p) :=
  let e := AdicCompletion.mapEquivOfSpanSingleton (ofAway p ξ) hI (exists_dvd_sub_ofAway _ _)
    (fun _ _ hd ↦ pow_dvd_ofAway_iff.mp hd)
  e.symm.toAlgHom.toRingHom.comp ((algebraMap B _).comp ι)

/-- Under the comparison of completions, evaluation is the canonical image of the series. -/
@[simp]
theorem mapEquivOfSpanSingleton_toAdicCompletion (x : S) :
    AdicCompletion.mapEquivOfSpanSingleton (ofAway p ξ) hI (exists_dvd_sub_ofAway _ _)
      (fun _ _ hd ↦ pow_dvd_ofAway_iff.mp hd) (toAdicCompletion hI x) =
      AdicCompletion.of _ B (ι x) := by
  simp only [toAdicCompletion, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- Evaluation sends a constant to its image in the completion. -/
@[simp]
theorem toAdicCompletion_algebraMap (a : A) :
    toAdicCompletion hI (algebraMap A S a) =
      AdicCompletion.of I _ (algebraMap A (Localization.Away p) a) := by
  apply (AdicCompletion.mapEquivOfSpanSingleton (ofAway p ξ) hI (exists_dvd_sub_ofAway _ _)
    (fun _ _ hd ↦ pow_dvd_ofAway_iff.mp hd)).injective
  rw [mapEquivOfSpanSingleton_toAdicCompletion, AdicCompletion.mapEquivOfSpanSingleton_of,
    (ofAway p ξ).commutes a, IsScalarTower.algebraMap_apply A S B a]

/-- Evaluation sends the variable to the image of `ξ / p` in the completion. -/
@[simp]
theorem toAdicCompletion_mk_X :
    toAdicCompletion hI T = AdicCompletion.of I _ (Localization.divBy ξ p) := by
  apply (AdicCompletion.mapEquivOfSpanSingleton (ofAway p ξ) hI (exists_dvd_sub_ofAway _ _)
    (fun _ _ hd ↦ pow_dvd_ofAway_iff.mp hd)).injective
  rw [mapEquivOfSpanSingleton_toAdicCompletion, AdicCompletion.mapEquivOfSpanSingleton_of,
    ofAway_divBy]

/-- For a weakly regular pair `[ξ, p]`, the kernel of evaluation at level `n` is `(Xⁿ)`. -/
theorem evalₐ_toAdicCompletion_eq_zero_iff (h : IsWeaklyRegular A [ξ, p]) (n : ℕ) (x : S) :
    AdicCompletion.evalₐ I n (toAdicCompletion hI x) = 0 ↔ T ^ n ∣ x := by
  have he := AdicCompletion.evalₐ_mapEquivOfSpanSingleton (ofAway p ξ) hI
    (exists_dvd_sub_ofAway _ _) (fun _ _ hd ↦ pow_dvd_ofAway_iff.mp hd) n (toAdicCompletion hI x)
  rw [mapEquivOfSpanSingleton_toAdicCompletion, AdicCompletion.evalₐ_of] at he
  rw [← map_eq_zero_iff _ (Ideal.quotientMap_pow_bijective (ofAway p ξ).toRingHom hI
    (exists_dvd_sub_ofAway _ _) n (fun _ hd ↦ pow_dvd_ofAway_iff.mp hd)).injective]
  erw [← he, Ideal.Quotient.eq_zero_iff_mem, span_ofAway_eq_span_mk_X, span_singleton_pow,
    mem_span_singleton]
  exact (isWeaklyRegular_mk_X_algebraMap (f := C ξ - C p * X)
    (by simp) h).algebraMap_pow_dvd_algebraMap_iff B

/-- For a weakly regular pair `[ξ, p]`, evaluation at `ξ / p` embeds the series quotient
in the `ξ`-adic completion of `A[1/p]`. -/
theorem toAdicCompletion_injective (h : IsWeaklyRegular A [ξ, p]) :
    Function.Injective (toAdicCompletion hI) := by
  have hf : constantCoeff (C ξ - C p * X) = ξ := by simp
  have hξ := (isWeaklyRegular_cons_iff A ξ [p]).mp h |>.1
  have := isAdicComplete_quotient_mk_X (f := C ξ - C p * X) (hf.symm ▸ hξ)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    IsHausdorff.eq_zero_of_forall_pow_dvd T fun n ↦ ?_
  rw [← evalₐ_toAdicCompletion_eq_zero_iff hI h, hx, map_zero]

end LinearQuotient

end TauCeti.PowerSeries
