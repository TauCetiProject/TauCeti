/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Center
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.Unramified.Diagonal
import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# Inertia fixes the subextensions unramified at the centre

Let `S` be an `R`-algebra essentially of finite type, `Ω` a field over `S` and `A` a valuation
subring of `Ω` centred at a prime `w` of `S` at which `S/R` is unramified. Then the inertia group of
`A` over a field `F` containing `R` fixes the image of `S` in `Ω`
(`ValuationSubring.IsCenteredAt.apply_algebraMap_of_mem_map_inertiaSubgroup`). So for the fraction
field `K` of `S`, an extension of `F`, it lies in the image of `Gal(Ω/K)` in `Gal(Ω/F)`
(`ValuationSubring.IsCenteredAt.map_inertiaSubgroup_le_range_restrictScalarsHom`). For an extension
`K/F` of number fields, `R` and `S` are the rings of integers. The extension `K/F` need not be
normal.

An element `σ` of the inertia group gives two `R`-algebra maps from the localization `S_w` to `A`,
the inclusion and its composite with `σ`, which agree modulo the maximal ideal of `A`. As `S_w/R` is
unramified and `A` is local, they are equal
(`TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq`).

## Provenance

`ValuationSubring.IsCenteredAt.map_inertiaSubgroup_le_range_restrictScalarsHom` generalizes
`New.Selmer.inertiaGroup_le_range_toGalPlus` in `src/New/Congruences/FirstOrder/KummerMaps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), with a different proof. There `Ω` is the
algebraic closure of `ℚ`, `K` a CM field with a primitive `5040`-th root of unity and `F` its
maximal real subfield, so that `K/F` is unramified at every prime.
-/

public section

namespace ValuationSubring.IsCenteredAt

variable {R S F Ω : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
  [Field F] [Field Ω] [Algebra R F] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
  [Algebra S Ω] {A : ValuationSubring Ω} {w : Ideal S} [w.IsPrime]

/-- **Inertia fixes an algebra that is unramified at the centre.** If `A` is centred at a prime `w`
of `S` at which `S/R` is unramified, every element of the inertia group of `A` over `F` fixes the
image of `S`. -/
theorem apply_algebraMap_of_mem_map_inertiaSubgroup [IsScalarTower R S Ω]
    (hA : A.IsCenteredAt w) (hw : Algebra.IsUnramifiedAt R w) {σ : Gal(Ω/F)}
    (hσ : σ ∈ (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype) (s : S) :
    σ (algebraMap S Ω s) = algebraMap S Ω s := by
  obtain ⟨g, hg, rfl⟩ := hσ
  let _ : Algebra S A := ((algebraMap S Ω).codRestrict A.toSubring hA.algebraMap_mem).toAlgebra
  let _ : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  -- by definition, the structure map of `A` over `S` is that of `Ω`, with values in `A`
  have hSA (t : S) : (algebraMap S A t : Ω) = algebraMap S Ω t := rfl
  have hR (r : R) : (algebraMap R A r : Ω) = algebraMap F Ω (algebraMap R F r) := by
    rw [IsScalarTower.algebraMap_apply R S A, hSA, ← IsScalarTower.algebraMap_apply R S Ω,
      IsScalarTower.algebraMap_apply R F Ω]
  have hu (m : w.primeCompl) : IsUnit (Algebra.ofId S A m) := by
    rw [Algebra.ofId_apply, A.valuation_eq_one_iff, hSA, hA.valuation_algebraMap_eq_one_iff]
    exact m.property
  -- `f` is the inclusion of the localization at `w` in `A`, and `γ` is the action of `g` on `A`
  let f : Localization.AtPrime w →ₐ[R] A :=
    (IsLocalization.liftAlgHom (M := w.primeCompl) (f := Algebra.ofId S A) hu).restrictScalars R
  let γ : A →ₐ[R] A :=
    { MulSemiringAction.toRingHom (A.decompositionSubgroup F) A g with
      commutes' := fun r ↦ Subtype.ext <| by
        simp [coe_decompositionSubgroup_smul, hR] }
  -- by definition, `γ` is the action of `g`
  have hγ (a : A) : γ a = g • a := rfl
  have h : γ.comp f = f := by
    refine TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R (Localization.AtPrime w)
      (IsLocalRing.maximalIdeal A) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
      (AlgHom.ext fun x ↦ ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hγ, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq]
    exact (mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A g).1 hg (f x)
  have hs : f (algebraMap S _ s) = algebraMap S A s := by
    rw [AlgHom.restrictScalars_apply, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply]
  rw [Subgroup.subtype_apply, ← hSA, ← coe_decompositionSubgroup_smul, ← hγ, ← hs,
    ← AlgHom.comp_apply, h]

/-- **`Gal(Ω/K)` contains the inertia where `K/F` is unramified.** Let `K` be the fraction field of
`S` and `A` a valuation subring of `Ω` centred at a prime `w` of `S` at which `S/R` is unramified.
Then the inertia group of `A` over `F` lies in the image of `Gal(Ω/K)`. -/
theorem map_inertiaSubgroup_le_range_restrictScalarsHom {K : Type*} [Field K] [Algebra S K]
    [IsFractionRing S K] [Algebra R K] [IsScalarTower R S K] [Algebra F K] [IsScalarTower R F K]
    [Algebra K Ω] [IsScalarTower F K Ω] [IsScalarTower S K Ω]
    (hA : A.IsCenteredAt w) (hw : Algebra.IsUnramifiedAt R w) :
    (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype ≤
      (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range := by
  have : IsScalarTower R S Ω := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R F Ω, IsScalarTower.algebraMap_apply F K Ω,
      IsScalarTower.algebraMap_apply S K Ω, ← IsScalarTower.algebraMap_apply R F K,
      ← IsScalarTower.algebraMap_apply R S K]
  intro σ hσ
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff]
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective S x
  simp only [map_div₀, ← IsScalarTower.algebraMap_apply S K Ω,
    hA.apply_algebraMap_of_mem_map_inertiaSubgroup hw hσ]

end ValuationSubring.IsCenteredAt
