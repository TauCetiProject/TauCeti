/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-!
# Lifting integral morphisms near a prime of an absolutely integrally closed ring

Let `A` be an absolutely integrally closed commutative ring and `p` a prime ideal of `A` such that
`Localization.AtPrime p` is an integral domain (in particular any `TauCeti.IsTestRing A`, or any
absolutely integrally closed domain). Given an integral, finitely presented ring homomorphism
`f : R →+* B` and `g : R →+* A` with `ker f ≤ ker g`, we lift `g` along `f` to `Localization.Away a`
for some `a ∉ p`.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_ringHom_lift_away`: lifts `g : R →+* A` along an
  integral, finitely presented `f : R →+* B` with `ker f ≤ ker g` to `Localization.Away a`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away`: the `k`-algebra version.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away_isUnit_coord`: refines `a ∉ p` so
  that each of finitely many tuples `b σ : ι → B` mapped by linear forms `Λ` to `f ∘ x` (with
  `g ∘ x` unimodular in `A`) acquires a unit coordinate in `Localization.Away a`.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), §2.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`exists_geometric_point_near_prime`, `exists_lift_near_prime`, `exists_coord_ne_zero_and_notMem`,
and the algebraic lifting step of `exists_cover_point_near_prime`).
-/

public section

namespace TauCeti.IsAbsolutelyIntegrallyClosed

open Function Ideal MvPolynomial

/-- **Lifting a ring homomorphism along an integral, finitely presented map near a prime.**
Let `A` be an absolutely integrally closed commutative ring and `p` a prime ideal of `A` such that
`Localization.AtPrime p` is an integral domain. For any integral, finitely presented ring
homomorphism `f : R →+* B` and any `g : R →+* A` with `ker f ≤ ker g`, there exist `a ∉ p` and a
ring homomorphism `v : B →+* Localization.Away a` such that
`v.comp f = (algebraMap A (Localization.Away a)).comp g`. -/
theorem exists_ringHom_lift_away {R B A : Type*} [CommRing R] [CommRing B] [CommRing A]
    [IsAbsolutelyIntegrallyClosed A] (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →+* B) (g : R →+* A) (hf_int : f.IsIntegral) (hf_fp : f.FinitePresentation)
    (hker : RingHom.ker f ≤ RingHom.ker g) :
    ∃ a ∉ p, ∃ v : B →+* Localization.Away a,
      v.comp f = (algebraMap A (Localization.Away a)).comp g := by
  let K := FractionRing (Localization.AtPrime p)
  let κ : A →+* K := algebraMap A K
  obtain ⟨φ, hφ⟩ := f.exists_ringHom_comp_eq_of_isIntegral (κ.comp g) hf_int
    (hker.trans fun _ hx ↦ by simp [RingHom.mem_ker.mp hx])
  algebraize [f]
  obtain ⟨N, π, h_surj, rel, h_ker⟩ := hf_fp.out
  have h_range (i : Fin N) : ∃ r : A, κ r = φ (π (X i)) := by
    obtain ⟨q, hq_monic, hq_eval⟩ := (hφ ▸ (hf_int (π (X i))).map φ).of_comp
    exact (exists_isRoot_of_eval₂_eq_zero κ hq_monic hq_eval).imp fun _ ↦ And.right
  choose r hr using h_range
  let θ : MvPolynomial (Fin N) R →+* A := eval₂Hom g r
  have h_comm : κ.comp θ = φ.comp π.toRingHom := MvPolynomial.ringHom_ext
    (fun c ↦ by simpa [θ, RingHom.algebraMap_toAlgebra] using (RingHom.congr_fun hφ c).symm)
    (fun i ↦ by simpa [θ] using hr i)
  have h_loc (x : rel) : algebraMap A (Localization.AtPrime p) (θ x.val) = 0 :=
    IsFractionRing.injective (Localization.AtPrime p) K <| by
      have hx : π x.val = 0 := RingHom.mem_ker.mp (h_ker.le (subset_span x.property))
      rw [map_zero, ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) K]
      exact (RingHom.congr_fun h_comm x.val).trans (by simp [hx])
  obtain ⟨⟨a, ha⟩, h_mul⟩ := (IsLocalizedModule.pi p.primeCompl (fun _ : rel ↦
      Algebra.linearMap A (Localization.AtPrime p))).exists_of_eq (x₁ := fun x : rel ↦ θ x.val)
    (x₂ := 0) (funext fun x ↦ by simpa using h_loc x)
  let ψ : A →+* Localization.Away a := algebraMap A (Localization.Away a)
  have h_kill : ∀ x, π x = 0 → ψ (θ x) = 0 := fun x hx ↦ by
    have h_le : span (rel : Set _) ≤ RingHom.ker (ψ.comp θ) := span_le.mpr fun y hy ↦ by
      have h_ay : a * θ y = 0 := by simpa [Pi.zero_apply] using congrFun h_mul ⟨y, hy⟩
      exact (IsLocalization.Away.algebraMap_isUnit a).mul_right_eq_zero.mp
        (by rw [RingHom.comp_apply, ← map_mul, h_ay, map_zero])
    exact RingHom.mem_ker.mp (h_le (h_ker.ge (RingHom.mem_ker.mpr hx)))
  let v : B →+* Localization.Away a := RingHom.liftOfRightInverse π.toRingHom (surjInv h_surj)
    (rightInverse_surjInv h_surj) ⟨ψ.comp θ, h_kill⟩
  refine ⟨a, ha, v, RingHom.ext fun c ↦ ?_⟩
  simpa [v, θ, RingHom.algebraMap_toAlgebra] using RingHom.liftOfRightInverse_comp_apply
    π.toRingHom (surjInv h_surj) (rightInverse_surjInv h_surj) ⟨ψ.comp θ, h_kill⟩ (C c)

/-- **Lifting a `k`-algebra homomorphism along an integral, finitely presented map near a prime.**
The `k`-algebra version of `exists_ringHom_lift_away`. -/
theorem exists_algHom_lift_away {k R B A : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] [IsAbsolutelyIntegrallyClosed A]
    (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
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
theorem exists_algHom_lift_away_isUnit_coord {k R B A G ι κ : Type*} [CommSemiring k]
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
  have := Fintype.ofFinite G
  obtain ⟨a, ha, v₀, hv₀⟩ := exists_algHom_lift_away p f g hf_int hf_fp hker
  have ha_res : IsUnit (algebraMap A p.ResidueField a) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp ha)
  let φ_res : Localization.Away a →+* p.ResidueField := IsLocalization.Away.lift a ha_res
  have h_ne (σ : G) : ∃ i : ι, φ_res (v₀ (b σ i)) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    refine hp.ne_top (eq_top_mono (span_le.mpr (Set.range_subset_iff.mpr fun j ↦
      Ideal.algebraMap_residueField_eq_zero.mp ?_)) hg_top)
    have h_eq : φ_res (v₀ (f (x j))) = algebraMap A p.ResidueField (g (x j)) := by
      simpa [φ_res] using congrArg φ_res (AlgHom.congr_fun hv₀ (x j))
    rw [Function.comp_apply, ← h_eq, ← hb σ j, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, Algebra.smul_def, map_mul, h_all i, mul_zero]
  choose i hi using h_ne
  have h_num (σ : G) : ∃ r ∉ p, ∃ s : Submonoid.powers a,
      algebraMap A (Localization.Away a) s * v₀ (b σ (i σ)) = algebraMap A _ r := by
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (.powers a) (v₀ (b σ (i σ)))
    refine ⟨r, fun hr ↦ ?_, s, by rw [mul_comm]; exact hrs⟩
    have h_zero : φ_res (v₀ (b σ (i σ))) * φ_res (algebraMap A _ s) = 0 := by
      rw [← map_mul, hrs]
      simpa [φ_res] using Ideal.algebraMap_residueField_eq_zero.mpr hr
    obtain ⟨n, hn⟩ := s.property
    exact hi σ ((mul_eq_zero.mp h_zero).resolve_right
      (by simpa [φ_res, ← hn] using (ha_res.pow n).ne_zero))
  choose r hr s hs using h_num
  let a' : A := a * ∏ σ : G, r σ
  have h_unit_a' := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a') a'
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_univ_iff] at h_unit_a'
  let ψ : Localization.Away a →ₐ[k] Localization.Away a' :=
    { IsLocalization.Away.lift a h_unit_a'.1 with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k A, IsScalarTower.algebraMap_apply k A]
        exact IsLocalization.Away.lift_eq a h_unit_a'.1 (algebraMap k A c) }
  refine ⟨a', p.primeCompl.mul_mem ha (p.primeCompl.prod_mem fun σ _ ↦ hr σ), i, ψ.comp v₀,
    AlgHom.ext fun c ↦ by simpa [ψ] using congrArg ψ (AlgHom.congr_fun hv₀ c), fun σ ↦ ?_⟩
  have h_eq : ψ (algebraMap A _ (s σ)) * ψ (v₀ (b σ (i σ))) = algebraMap A _ (r σ) := by
    simpa [ψ, map_mul] using congrArg ψ (hs σ)
  exact isUnit_of_mul_isUnit_right (h_eq.symm ▸ h_unit_a'.2 σ)

end TauCeti.IsAbsolutelyIntegrallyClosed
