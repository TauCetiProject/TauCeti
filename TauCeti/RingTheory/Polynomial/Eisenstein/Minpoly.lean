/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Minimal polynomials of Eisenstein roots

An Eisenstein polynomial with unit leading coefficient over an integrally closed domain is
associated to the minimal polynomial of any of its roots in a torsion-free domain algebra.

Hence such a polynomial divides exactly the polynomials vanishing at a root of it, in any nontrivial
torsion-free algebra.

## Main results

* `Polynomial.IsEisensteinAt.dvd_iff_aeval_eq_zero`: an Eisenstein polynomial with unit leading
  coefficient divides exactly the polynomials that vanish at a given root of it.
* `Polynomial.IsEisensteinAt.associated_minpoly` and
  `Polynomial.IsEisensteinAt.associated_map_minpoly_of_isFractionRing` identify the minimal
  polynomial up to a unit, over the domain and over its fraction field, respectively.
-/

public section

namespace Polynomial.IsEisensteinAt

variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing S] [IsDomain S] [Algebra R S] [Module.IsTorsionFree R S]

/-- The minimal polynomial of a root of an Eisenstein polynomial `f` with unit leading coefficient
over an integrally closed domain is associated to `f`. -/
theorem associated_minpoly {𝓟 : Ideal R} [𝓟.IsPrime] {f : R[X]} {ξ : S}
    (hf : f.IsEisensteinAt 𝓟) (hlc : IsUnit f.leadingCoeff)
    (hroot : (f.map (algebraMap R S)).IsRoot ξ) : Associated (minpoly R ξ) f := by
  have haeval : aeval ξ f = 0 := by simpa [aeval_def] using hroot
  have hdeg : 0 < f.natDegree :=
    natDegree_pos_of_aeval_root (leadingCoeff_ne_zero.1 hlc.ne_zero) haeval
      fun _ ↦ (FaithfulSMul.algebraMap_eq_zero_iff R S).1
  have hfirr : Irreducible f := hf.irreducible inferInstance
    (isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr ↦
      isUnit_of_dvd_unit (by simpa using (C_dvd_iff_dvd_coeff r f).1 hr f.natDegree) hlc) hdeg
  have hξ : IsIntegral R ξ :=
    (minpoly.IsIntegrallyClosed.isIntegral_iff_isUnit_leadingCoeff hfirr haeval).2 hlc
  exact (minpoly.irreducible hξ).associated_of_dvd hfirr (minpoly.isIntegrallyClosed_dvd hξ haeval)

/-- Over the fraction field of an integrally closed domain, the image of an Eisenstein polynomial
with unit leading coefficient is associated to the minimal polynomial of its integral root. -/
theorem associated_map_minpoly_of_isFractionRing {K L : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing L] [Nontrivial L] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] {𝓟 : Ideal R} [𝓟.IsPrime] {f : R[X]} {ξ : S}
    (hf : f.IsEisensteinAt 𝓟) (hlc : IsUnit f.leadingCoeff)
    (hroot : (f.map (algebraMap R S)).IsRoot ξ) :
    Associated (minpoly K (algebraMap S L ξ)) (f.map (algebraMap R K)) := by
  have hassoc := hf.associated_minpoly hlc hroot
  have hξ := minpoly.ne_zero_iff.mp
    (hassoc.ne_zero_iff.mpr (leadingCoeff_ne_zero.mp hlc.ne_zero))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hξ]
  exact associated_map_map (algebraMap R K) hassoc

/-- An Eisenstein polynomial `f` with unit leading coefficient over an integrally closed domain
divides a polynomial `r` if and only if `r` vanishes at a given root of `f`, in any nontrivial
torsion-free algebra. -/
theorem dvd_iff_aeval_eq_zero {A : Type*} [CommRing A] [Nontrivial A] [Algebra R A]
    [Module.IsTorsionFree R A] {𝓟 : Ideal R} [𝓟.IsPrime] {f : R[X]} {ξ : A}
    (hf : f.IsEisensteinAt 𝓟) (hlc : IsUnit f.leadingCoeff) (hroot : aeval ξ f = 0) {r : R[X]} :
    f ∣ r ↔ aeval ξ r = 0 := by
  refine ⟨fun h ↦ aeval_eq_zero_of_dvd_aeval_eq_zero h hroot, fun hr ↦ ?_⟩
  -- Pass to the domain `A ⧸ Q`, for a prime `Q` of `A` lying over the zero ideal of `R`.
  obtain ⟨Q, hQ, hQR⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (FaithfulSMul.algebraMap_injective R A) ⊥ (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  have : FaithfulSMul R (A ⧸ Q) := (faithfulSMul_iff_algebraMap_injective R (A ⧸ Q)).2 <| by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ Q), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hQR] at ha
    exact ha
  have haeval {g : R[X]} (hg : aeval ξ g = 0) : aeval (algebraMap A (A ⧸ Q) ξ) g = 0 := by
    rw [aeval_algebraMap_apply, hg, map_zero]
  have hassoc := hf.associated_minpoly hlc (by simpa [aeval_def] using haeval hroot)
  have hξ : IsIntegral R (algebraMap A (A ⧸ Q) ξ) := minpoly.ne_zero_iff.mp
    (hassoc.ne_zero_iff.mpr (leadingCoeff_ne_zero.mp hlc.ne_zero))
  exact hassoc.dvd_iff_dvd_left.1 (minpoly.isIntegrallyClosed_dvd hξ (haeval hr))

end Polynomial.IsEisensteinAt
