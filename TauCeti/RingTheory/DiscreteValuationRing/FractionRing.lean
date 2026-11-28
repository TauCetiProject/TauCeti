/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.Algebra.Module.Torsion.Snake

/-!
# Fraction fields of discrete valuation rings

This file relates the two natural descriptions of the fraction field of a discrete valuation
ring. Besides being the localization at all non-zero elements, it is the localization away from
any uniformizer. This is what makes the induced map of spectra a principal open immersion.

For any uniformizer `ϖ` of `A` and fraction field `K`,
`TauCeti.quotientMaximalIdealPowEquivTorsionBySet` identifies `A ⧸ 𝔪 ^ n` with the
`𝔪 ^ n`-torsion of `K ⧸ A` via `[a] ↦ [a / ϖ ^ n]`, and `TauCeti.mk_inv_uniformizer_ne_zero`
shows that `[ϖ⁻¹]` is nonzero in `K ⧸ A`.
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

namespace TauCeti

noncomputable section QuotientTorsion

open IsLocalRing

variable {A : Type*} (K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
private theorem exact_algebraMap_mkQ_one :
    Function.Exact (Algebra.linearMap A K) (1 : Submodule A K).mkQ := by
  rw [Submodule.one_eq_range]
  exact LinearMap.exact_map_mkQ_range (Algebra.linearMap A K)

private theorem bijective_smul_pow_uniformizer {ϖ : A} (hϖ : Irreducible ϖ) (n : ℕ) :
    Function.Bijective fun x : K ↦ (ϖ ^ n : A) • x := by
  have hne : algebraMap A K (ϖ ^ n) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero n (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero))
  simpa [Algebra.smul_def] using mulLeft_bijective₀ (algebraMap A K (ϖ ^ n)) hne

section
open scoped Pointwise

/-- Given a uniformizer `ϖ` of a discrete valuation ring `A` with fraction field `K`, the
`𝔪 ^ n`-torsion submodule of `K ⧸ A` is `A`-linearly isomorphic to `A ⧸ 𝔪 ^ n`, via
`[a] ↦ [a / ϖ ^ n]`. -/
def quotientMaximalIdealPowEquivTorsionBySet {ϖ : A} (hϖ : Irreducible ϖ) (n : ℕ) :
    (A ⧸ (maximalIdeal A ^ n : Ideal A)) ≃ₗ[A]
      Submodule.torsionBySet A (K ⧸ (1 : Submodule A K))
        ((maximalIdeal A ^ n : Ideal A) : Set A) :=
  have hmn : (maximalIdeal A ^ n : Ideal A) = Ideal.span {ϖ ^ n} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hq : (maximalIdeal A ^ n : Ideal A) = (ϖ ^ n) • (⊤ : Submodule A A) := by
    rw [hmn]
    simp [← Submodule.ideal_span_singleton_smul]
  have ht : Submodule.torsionBy A (K ⧸ (1 : Submodule A K)) (ϖ ^ n) =
      Submodule.torsionBySet A (K ⧸ (1 : Submodule A K))
        ((maximalIdeal A ^ n : Ideal A) : Set A) := by
    rw [hmn, Submodule.torsionBySet_ideal_span_singleton_eq]
  (Submodule.quotEquivOfEq _ _ hq).trans
    ((torsionByδEquiv (ϖ ^ n) (exact_algebraMap_mkQ_one K)
      (IsFractionRing.injective A K)
      (Submodule.mkQ_surjective _) (bijective_smul_pow_uniformizer K hϖ n)).symm.trans
      (LinearEquiv.ofEq _ _ ht))

end

/-- Evaluating `quotientMaximalIdealPowEquivTorsionBySet K hϖ n` on `[a]` gives `[a / ϖ ^ n]`. -/
@[simp]
theorem quotientMaximalIdealPowEquivTorsionBySet_mk {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] {ϖ : A} (hϖ : Irreducible ϖ) (n : ℕ) (a : A) :
    (quotientMaximalIdealPowEquivTorsionBySet K hϖ n
        (Ideal.Quotient.mk (maximalIdeal A ^ n : Ideal A) a) : K ⧸ (1 : Submodule A K)) =
      Submodule.Quotient.mk (algebraMap A K a / algebraMap A K ϖ ^ n) := by
  have hne : algebraMap A K ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  have hsmul : (ϖ ^ n : A) • (algebraMap A K a / algebraMap A K ϖ ^ n) = algebraMap A K a := by
    simp only [Algebra.smul_def, map_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero n hne)
  have hmem : Submodule.Quotient.mk (p := (1 : Submodule A K))
        (algebraMap A K a / algebraMap A K ϖ ^ n) ∈
      Submodule.torsionBy A (K ⧸ (1 : Submodule A K)) (ϖ ^ n) := by
    rw [Submodule.mem_torsionBy_iff, ← Submodule.Quotient.mk_smul, hsmul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    exact ⟨a, rfl⟩
  let x : Submodule.torsionBy A (K ⧸ (1 : Submodule A K)) (ϖ ^ n) :=
    ⟨Submodule.Quotient.mk (algebraMap A K a / algebraMap A K ϖ ^ n), hmem⟩
  have hinj : Function.Injective (Algebra.linearMap A K) := IsFractionRing.injective A K
  have hx : torsionByδEquiv (ϖ ^ n) (exact_algebraMap_mkQ_one K) hinj
      (Submodule.mkQ_surjective _) (bijective_smul_pow_uniformizer K hϖ n) x =
      Submodule.Quotient.mk a := by
    rw [torsionByδEquiv_apply]
    exact torsionByδ_eq (exact_algebraMap_mkQ_one K) hinj (Submodule.mkQ_surjective _) x rfl
      (by simpa [Algebra.linearMap_apply] using hsmul.symm)
  have hsymm := (torsionByδEquiv (ϖ ^ n) (exact_algebraMap_mkQ_one K) hinj
    (Submodule.mkQ_surjective _) (bijective_smul_pow_uniformizer K hϖ n)).symm_apply_eq.mpr
    hx.symm
  rw [← Ideal.Quotient.mk_eq_mk]
  simp only [quotientMaximalIdealPowEquivTorsionBySet, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearEquiv.coe_ofEq_apply, hsymm, x]

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
/-- The class `[ϖ⁻¹] ∈ K ⧸ A` of the inverse of any irreducible element `ϖ` is nonzero whenever
`algebraMap A K` is injective. -/
theorem mk_inv_uniformizer_ne_zero [FaithfulSMul A K] {ϖ : A} (hϖ : Irreducible ϖ) :
    Submodule.Quotient.mk (p := (1 : Submodule A K)) ((algebraMap A K ϖ)⁻¹) ≠ 0 := by
  rw [ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  rintro ⟨b, hb⟩
  have hne : algebraMap A K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (FaithfulSMul.algebraMap_injective A K)).mpr hϖ.ne_zero
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one b <| FaithfulSMul.algebraMap_injective A K <| by
    rw [map_mul, map_one, hb, mul_inv_cancel₀ hne])

end QuotientTorsion

end TauCeti
