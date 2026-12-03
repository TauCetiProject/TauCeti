/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import TauCeti.RingTheory.Localization.FinitePresentation

/-!
# Lifting integral morphisms near a prime of an absolutely integrally closed ring

Let `A` be an absolutely integrally closed commutative ring and `p` a prime ideal of `A` such that
`Localization.AtPrime p` is an integral domain (in particular any `TauCeti.IsTestRing A`, or any
absolutely integrally closed domain). Given an integral, finitely presented ring homomorphism
`f : R →+* B` and `g : R →+* A` with `ker f ≤ ker g`, we lift `g` along `f` to `Localization.Away a`
for some `a ∉ p`.

## Main results

* `Localization.Away.exists_algHom_isUnit_of_residueField_ne_zero`: finitely many elements of
  `Localization.Away a` that are nonzero in `p.ResidueField` simultaneously become units in
  `Localization.Away a'` for some `a' ∉ p` admitting an `A`-algebra map from `Localization.Away a`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_ringHom_lift_away`: lifts `g : R →+* A` along an
  integral, finitely presented `f : R →+* B` with `ker f ≤ ker g` to `Localization.Away a`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away`: the `k`-algebra version.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away_isUnit_coord`: refines `a ∉ p` so
  that each of finitely many tuples `b σ : ι → B` mapped by linear forms `Λ` to `f ∘ x` (with
  `g ∘ x` unimodular in `A`) acquires a unit coordinate in `Localization.Away a`.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), §3.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`exists_geometric_point_near_prime`, `exists_lift_near_prime`, `exists_coord_ne_zero_and_notMem`,
and the algebraic lifting step of `exists_cover_point_near_prime`).
-/

public section

namespace Localization.Away

/-- Given a prime ideal `p` of `A`, an `A`-algebra map
`φ : Localization.Away a →ₐ[A] p.ResidueField`, and finitely many elements
`y σ : Localization.Away a` whose images under `φ` are nonzero, there exist `a' ∉ p` and an
`A`-algebra map `ψ : Localization.Away a →ₐ[A] Localization.Away a'` under which every `y σ`
becomes a unit. -/
theorem exists_algHom_isUnit_of_residueField_ne_zero {A G : Type*} [CommRing A] [Finite G]
    (p : Ideal A) [p.IsPrime] {a : A} (φ : Localization.Away a →ₐ[A] p.ResidueField)
    (y : G → Localization.Away a) (hy : ∀ σ : G, φ (y σ) ≠ 0) :
    ∃ a' ∉ p, ∃ ψ : Localization.Away a →ₐ[A] Localization.Away a',
      ∀ σ : G, IsUnit (ψ (y σ)) := by
  have := Fintype.ofFinite G
  have ha : a ∉ p := fun h ↦
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map φ).ne_zero
      (by rw [φ.commutes]; exact Ideal.algebraMap_residueField_eq_zero.mpr h)
  have h_num (σ : G) : ∃ r ∉ p, ∃ s : Submonoid.powers a,
      y σ * algebraMap A (Localization.Away a) s = algebraMap A _ r := by
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (.powers a) (y σ)
    refine ⟨r, fun hr ↦ ?_, s, hrs⟩
    have h_zero : φ (y σ) * φ (algebraMap A _ s) = 0 := by
      rw [← map_mul, hrs, φ.commutes]
      exact Ideal.algebraMap_residueField_eq_zero.mpr hr
    exact hy σ ((mul_eq_zero.mp h_zero).resolve_right
      ((IsLocalization.map_units (Localization.Away a) s).map φ).ne_zero)
  choose r hr s hs using h_num
  let a' : A := a * ∏ σ : G, r σ
  have h_unit_a' := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a') a'
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_univ_iff] at h_unit_a'
  let ψ : Localization.Away a →ₐ[A] Localization.Away a' :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A (Localization.Away a')) a h_unit_a'.1
  refine ⟨a', p.primeCompl.mul_mem ha (p.primeCompl.prod_mem fun σ _ ↦ hr σ), ψ, fun σ ↦ ?_⟩
  have h_eq : ψ (y σ) * algebraMap A (Localization.Away a') (s σ) = algebraMap A _ (r σ) := by
    simpa [map_mul, ψ.commutes] using congrArg ψ (hs σ)
  exact isUnit_of_mul_isUnit_left (h_eq.symm ▸ h_unit_a'.2 σ)

end Localization.Away

namespace TauCeti.IsAbsolutelyIntegrallyClosed

open Ideal

universe u

/-- **Lifting a ring homomorphism along an integral, finitely presented map near a prime.**
Let `A` be an absolutely integrally closed commutative ring and `p` a prime ideal of `A` such that
`Localization.AtPrime p` is an integral domain. For any integral, finitely presented ring
homomorphism `f : R →+* B` and any `g : R →+* A` with `ker f ≤ ker g`, there exist `a ∉ p` and a
ring homomorphism `v : B →+* Localization.Away a` such that
`v.comp f = (algebraMap A (Localization.Away a)).comp g`. -/
theorem exists_ringHom_lift_away {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [IsAbsolutelyIntegrallyClosed A] (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →+* B) (g : R →+* A) (hf_int : f.IsIntegral) (hf_fp : f.FinitePresentation)
    (hker : RingHom.ker f ≤ RingHom.ker g) :
    ∃ a ∉ p, ∃ v : B →+* Localization.Away a,
      v.comp f = (algebraMap A (Localization.Away a)).comp g := by
  let K := FractionRing (Localization.AtPrime p)
  let κ : A →+* K := algebraMap A K
  let ι : Localization.AtPrime p →+* K := algebraMap (Localization.AtPrime p) K
  obtain ⟨φ, hφ⟩ := f.exists_ringHom_comp_eq_of_isIntegral (κ.comp g) hf_int
    (hker.trans fun _ hx ↦ by simp [RingHom.mem_ker.mp hx])
  have h_mem (b : B) : φ b ∈ ι.range := by
    obtain ⟨q, hq_monic, hq_eval⟩ := (hφ ▸ (hf_int b).map φ).of_comp
    obtain ⟨r, -, hr⟩ := exists_isRoot_of_eval₂_eq_zero κ hq_monic hq_eval
    exact ⟨algebraMap A _ r, by rwa [← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) K]⟩
  let e : Localization.AtPrime p ≃+* ι.range :=
    RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ IsFractionRing.injective _ K (congrArg Subtype.val h),
        ι.rangeRestrict_surjective⟩
  let ψ : B →+* Localization.AtPrime p := e.symm.toRingHom.comp (φ.codRestrict ι.range h_mem)
  have hψ_apply (b : B) : ι (ψ b) = φ b :=
    congrArg Subtype.val (e.apply_symm_apply (φ.codRestrict ι.range h_mem b))
  have hψ : ψ.comp f = (algebraMap A (Localization.AtPrime p)).comp g := RingHom.ext fun x ↦
    IsFractionRing.injective _ K <| by
      simpa [ι, κ, hψ_apply, IsScalarTower.algebraMap_apply A (Localization.AtPrime p) K] using
        RingHom.congr_fun hφ x
  obtain ⟨⟨a, ha⟩, v, hv, -⟩ := f.exists_factorization_localizationAway hf_fp p.primeCompl g ψ hψ
  exact ⟨a, ha, v, hv⟩

/-- **Lifting a `k`-algebra homomorphism along an integral, finitely presented map near a prime.**
The `k`-algebra version of `exists_ringHom_lift_away`. -/
theorem exists_algHom_lift_away {k : Type*} {R B A : Type u} [CommSemiring k] [CommRing R]
    [Algebra k R] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    [IsAbsolutelyIntegrallyClosed A] (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →ₐ[k] B) (g : R →ₐ[k] A) (hf_int : f.toRingHom.IsIntegral)
    (hf_fp : f.toRingHom.FinitePresentation) (hker : RingHom.ker f ≤ RingHom.ker g) :
    ∃ a ∉ p, ∃ v : B →ₐ[k] Localization.Away a,
      v.comp f = (IsScalarTower.toAlgHom k A (Localization.Away a)).comp g := by
  obtain ⟨a, ha, v, hv⟩ := exists_ringHom_lift_away p f.toRingHom g.toRingHom hf_int hf_fp hker
  refine ⟨a, ha, { v with commutes' := fun c ↦ ?_ }, AlgHom.ext (RingHom.congr_fun hv)⟩
  calc v (algebraMap k B c) = v (f (algebraMap k R c)) := congrArg v (f.commutes c).symm
    _ = algebraMap A (Localization.Away a) (g (algebraMap k R c)) :=
      RingHom.congr_fun hv (algebraMap k R c)
    _ = algebraMap k (Localization.Away a) c := by rw [g.commutes, ← IsScalarTower.algebraMap_apply]

/-- **Lifting near a prime with unit coordinates for a finite family of tuples.**
Suppose `b : G → ι → B` is a finite family of tuples whose images under linear forms `Λ : κ → ι → k`
equal `f ∘ x` with `g ∘ x` generating the unit ideal of `A`. Under the hypotheses of
`exists_algHom_lift_away`, there exist `a ∉ p`, indices `i : G → ι`, and a `k`-algebra homomorphism
`v : B →ₐ[k] Localization.Away a` lifting `g` along `f` with `v (b σ (i σ))` a unit for all `σ`. -/
theorem exists_algHom_lift_away_isUnit_coord {k G ι κ : Type*} {R B A : Type u} [CommSemiring k]
    [CommRing R] [Algebra k R] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    [IsAbsolutelyIntegrallyClosed A] [Finite G] [Fintype ι]
    (p : Ideal A) [hp : p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →ₐ[k] B) (g : R →ₐ[k] A) (hf_int : f.toRingHom.IsIntegral)
    (hf_fp : f.toRingHom.FinitePresentation) (hker : RingHom.ker f ≤ RingHom.ker g)
    (Λ : κ → ι → k) (x : κ → R) (b : G → ι → B)
    (hb : ∀ σ j, ∑ i, Λ j i • b σ i = f (x j)) (hg_top : span (Set.range (g ∘ x)) = ⊤) :
    ∃ a ∉ p, ∃ i : G → ι, ∃ v : B →ₐ[k] Localization.Away a,
      v.comp f = (IsScalarTower.toAlgHom k A (Localization.Away a)).comp g ∧
        ∀ σ : G, IsUnit (v (b σ (i σ))) := by
  obtain ⟨a, ha, v₀, hv₀⟩ := exists_algHom_lift_away p f g hf_int hf_fp hker
  have ha_res : IsUnit (algebraMap A p.ResidueField a) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp ha)
  let φ_res : Localization.Away a →ₐ[A] p.ResidueField :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A p.ResidueField) a ha_res
  have h_ne (σ : G) : ∃ i : ι, φ_res (v₀ (b σ i)) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    refine hp.ne_top (eq_top_mono (span_le.mpr (Set.range_subset_iff.mpr fun j ↦
      Ideal.algebraMap_residueField_eq_zero.mp ?_)) hg_top)
    have h_eq : φ_res (v₀ (f (x j))) = algebraMap A p.ResidueField (g (x j)) := by
      simpa using congrArg φ_res (AlgHom.congr_fun hv₀ (x j))
    rw [Function.comp_apply, ← h_eq, ← hb σ j, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, Algebra.smul_def, map_mul, h_all i, mul_zero]
  choose i hi using h_ne
  obtain ⟨a', ha', ψ, hψ⟩ := Localization.Away.exists_algHom_isUnit_of_residueField_ne_zero
    p φ_res (fun σ ↦ v₀ (b σ (i σ))) hi
  exact ⟨a', ha', i, (ψ.restrictScalars k).comp v₀,
    AlgHom.ext fun c ↦ by simpa using congrArg ψ (AlgHom.congr_fun hv₀ c), hψ⟩

end TauCeti.IsAbsolutelyIntegrallyClosed
