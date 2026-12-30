/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Center.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.Unramified.Diagonal
import TauCeti.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# Valuation subrings centred at an unramified prime

Let `S` be an `R`-algebra essentially of finite type, `Ω` a field over `S` and `A` a valuation
subring of `Ω` centred at a prime `w` of `S` at which `S/R` is unramified. Then the inertia group of
`A` over a field `F` containing `R` fixes the image of `S` in `Ω`
(`ValuationSubring.IsCenteredAt.apply_algebraMap_of_mem_map_inertiaSubgroup`). So for the fraction
field `K` of `S`, an extension of `F`, it lies in the image of `Gal(Ω/K)` in `Gal(Ω/F)`
(`ValuationSubring.IsCenteredAt.map_inertiaSubgroup_le_range_restrictScalarsHom`). For an extension
`K/F` of number fields, `R` and `S` are the rings of integers. The extension `K/F` need not be
normal.

If moreover `S` is a Noetherian domain and `w` lies over a principal prime `(t)` of `R`, the value
at `A` of a nonzero element of `S` is a power of the value of `t`
(`ValuationSubring.IsCenteredAt.exists_valuation_algebraMap_eq_pow`).

An element `σ` of the inertia group gives two `R`-algebra maps from `S` to `A`, the structure map
and its composite with `σ`, which agree modulo the maximal ideal of `A`. As `S/R` is unramified at
the prime `w` below this maximal ideal and `A` is a domain, they are equal
(`TauCeti.Algebra.FormallyUnramified.ext_of_isUnramifiedAt_of_forall_sub_mem`).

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
  -- `f` is the structure map of `A` over `S`, and `γ` is the action of `g` on `A`
  let f : S →ₐ[R] A := IsScalarTower.toAlgHom R S A
  let γ : A →ₐ[R] A :=
    { MulSemiringAction.toRingHom (A.decompositionSubgroup F) A g with
      commutes' := fun r ↦ Subtype.ext <| by
        simp [coe_decompositionSubgroup_smul, hR] }
  -- by definition, `γ` is the action of `g`
  have hγ (a : A) : γ a = g • a := rfl
  have h : f = γ.comp f := by
    refine TauCeti.Algebra.FormallyUnramified.ext_of_isUnramifiedAt_of_forall_sub_mem w
      (IsLocalRing.maximalIdeal A) (fun t ht ↦ ?_) fun t ↦ ?_
    · by_contra htw
      refine (IsLocalRing.mem_maximalIdeal _).mp (Ideal.mem_comap.mp ht) ?_
      rwa [A.valuation_eq_one_iff, RingHom.coe_coe, IsScalarTower.coe_toAlgHom', hSA,
        hA.valuation_algebraMap_eq_one_iff]
    · rw [← neg_sub, neg_mem_iff, AlgHom.comp_apply, hγ]
      exact (mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A g).1 hg (f t)
  have := congr(($h s : Ω))
  rw [AlgHom.comp_apply, hγ, coe_decompositionSubgroup_smul, IsScalarTower.coe_toAlgHom', hSA]
    at this
  exact this.symm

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

/-- **Values at an unramified centre.** Let `S` be a Noetherian domain and let `A` be centred at a
prime `w` of `S` that lies over the principal ideal `(t)` of `R` and is unramified over `R`. Then
the value at `A` of a nonzero element of `S` is a power of the value of `t`. -/
theorem exists_valuation_algebraMap_eq_pow [IsScalarTower R S Ω] [IsDomain S] [IsNoetherianRing S]
    (hA : A.IsCenteredAt w) (hw : Algebra.IsUnramifiedAt R w) (t : R)
    [w.LiesOver (Ideal.span {t})] {s : S} (hs : s ≠ 0) :
    ∃ k : ℕ, A.valuation (algebraMap S Ω s) = A.valuation (algebraMap R Ω t) ^ k := by
  let Sw := Localization.AtPrime w
  have hle : w.primeCompl ≤ nonZeroDivisors S := w.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap S Sw) := IsLocalization.injective Sw hle
  have : IsDomain Sw := IsLocalization.isDomain_localization hle
  have : IsNoetherianRing Sw := IsLocalization.isNoetherianRing w.primeCompl Sw inferInstance
  have hmax : IsLocalRing.maximalIdeal Sw = Ideal.span {algebraMap R Sw t} :=
    Algebra.IsUnramifiedAt.maximalIdeal_eq_span_singleton t w
  have hnu : ¬ IsUnit (algebraMap R Sw t) := by
    rw [← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hmax]
    exact Ideal.mem_span_singleton_self _
  -- in the local ring at `w`, `s` is a power of `t` times a unit `a / b`
  obtain ⟨u, hsu, hu⟩ := (FiniteMultiplicity.of_not_isUnit hnu
    ((map_ne_zero_iff _ hinj).2 hs)).exists_eq_pow_mul_and_not_dvd
  set m := multiplicity (algebraMap R Sw t) (algebraMap S Sw s)
  rw [← Ideal.mem_span_singleton, ← hmax] at hu
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq w.primeCompl u
  have ha : a ∉ w := fun h ↦ hu <| (IsLocalization.AtPrime.mk'_mem_maximal_iff Sw w a b).2 h
  have h : s * b = algebraMap R S t ^ m * a := hinj <| by
    rw [map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hsu, mul_assoc,
      IsLocalization.mk'_spec]
  refine ⟨m, ?_⟩
  have h := congrArg (fun x ↦ A.valuation (algebraMap S Ω x)) h
  simpa only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, mul_one,
    (hA.valuation_algebraMap_eq_one_iff _).2 ha,
    (hA.valuation_algebraMap_eq_one_iff _).2 b.property] using h

end ValuationSubring.IsCenteredAt
