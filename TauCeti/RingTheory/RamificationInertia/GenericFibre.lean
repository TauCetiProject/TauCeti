/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.TamelyRamified
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
public import TauCeti.RingTheory.RamificationInertia.TamelyRamifiedAlong

import TauCeti.RingTheory.DiscreteValuationRing.MinimalPrime
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.RamificationInertia.ResidueFieldIntegralClosure
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Tame ramification along a divisor on the generic fibre

Let `A` be a Noetherian integrally closed domain with fraction field `K`, `f ∈ A` a nonzero element
generating a prime ideal, `S_f` a finite étale algebra over a localization `A_f` of `A` away from
`f`, and `C` the integral closure of `A` in `S_f`. The generic fibre `K ⊗[A_f] S_f` is a finite
product of fields `L`, and `C` is integrally closed in it. So the primes of `C` that are minimal
over `f` are the primes of the integral closures of `A_(f)` in the fields `L`, and tame ramification
of `C` along `f` (`TauCeti.Algebra.IsTamelyRamifiedAlong`) says that every `L` is tamely ramified
with respect to the discrete valuation ring `A_(f)` (`TauCeti.Algebra.IsTamelyRamifiedWRT`).

## Main results

* `TauCeti.Algebra.isTamelyRamifiedWRT_of_isTamelyRamifiedAlong`: if `C` is tamely ramified along
  `f`, every field factor of the generic fibre is tamely ramified with respect to `A_(f)`.

## References

* [Stacks Project, Lemma 58.31.5](https://stacks.math.columbia.edu/tag/0EYG), first step of the
  proof.
-/

public section

open TensorProduct

namespace TauCeti.Algebra

variable {A : Type*} [CommRing A] [IsDomain A] {f : A} [(Ideal.span {f}).IsPrime]
  {Af Sf : Type*} [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af] [CommRing Sf]
  [Algebra A Sf] [Algebra Af Sf] [IsScalarTower A Af Sf] [Algebra.Etale Af Sf]
  [Module.Finite Af Sf]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Af K] [IsScalarTower A Af K]
  {C : Type*} [CommRing C] [Algebra A C] [Algebra C Sf] [IsScalarTower A C Sf]
  [IsIntegralClosure C A Sf] {L : Type*} [Field L] [Algebra K L]

/-- **Tameness along `f` on the generic fibre.** Let `A` be a Noetherian integrally closed domain in
which `(f)` is prime, `S_f` a finite étale `A_f`-algebra, and `C` the integral closure of `A` in
`S_f`. If `C` is tamely ramified along `f`, every field factor `L` of the generic fibre
`K ⊗[A_f] S_f` is tamely ramified with respect to the discrete valuation ring `A_(f)`. -/
theorem isTamelyRamifiedWRT_of_isTamelyRamifiedAlong [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hf₀ : f ∈ nonZeroDivisors A) (h : Algebra.IsTamelyRamifiedAlong A C f)
    (χ : K ⊗[Af] Sf →ₐ[K] L) (hχ : Function.Surjective χ)
    [Algebra (Localization.AtPrime (Ideal.span {f})) L]
    [IsScalarTower (Localization.AtPrime (Ideal.span {f})) K L] :
    Algebra.IsTamelyRamifiedWRT (Localization.AtPrime (Ideal.span {f})) L := by
  let T := K ⊗[Af] Sf
  let ρ : Sf →+* L := χ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let _ : Algebra C L := (ρ.comp (algebraMap C Sf)).toAlgebra
  let _ : Algebra C T :=
    (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap C Sf)).toAlgebra
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq' rfl
  have : IsScalarTower A (Localization.AtPrime (Ideal.span {f})) L := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply (Localization.AtPrime (Ideal.span {f})) K L,
      ← IsScalarTower.algebraMap_apply A (Localization.AtPrime (Ideal.span {f})) K]
    -- The structure map `A → L` was defined as `A → K → L`.
    rfl
  have hCL (a : A) : algebraMap C L (algebraMap A C a) = algebraMap K L (algebraMap A K a) := by
    -- The structure map `C → L` is `c ↦ χ (1 ⊗ₜ algebraMap C Sf c)` by definition.
    change χ (1 ⊗ₜ algebraMap C Sf (algebraMap A C a)) = _
    rw [← IsScalarTower.algebraMap_apply, χ.apply_one_tmul_algebraMap]
  have : IsScalarTower A C L := .of_algebraMap_eq fun a ↦ (hCL a).symm
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A Sf
  -- `A_f` is integrally closed in `K`, so `C` is normal.
  have hsub : Submonoid.powers f ≤ nonZeroDivisors A := Submonoid.powers_le.mpr hf₀
  have : IsDomain Af := IsLocalization.isDomain_of_le_nonZeroDivisors Af hsub
  have : IsIntegrallyClosed Af := isIntegrallyClosed_of_isLocalization Af (.powers f) hsub
  have : IsFractionRing Af K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers f) Af K
  have : IsIntegrallyClosedIn Af K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹_›
  have : IsIntegrallyClosedIn C T :=
    IsIntegralClosure.isIntegrallyClosedIn_tensorProduct A Af K Sf C
  have : IsArtinianRing T := IsArtinianRing.of_finite K T
  have : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  have hP : Ideal.span {f} ∈ (Ideal.span {f}).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have hQ (Q : Ideal C) [Q.IsPrime] (hQP : Q.under A = Ideal.span {f})
      (hkQ : RingHom.ker (algebraMap C L) ≤ Q) :
      IsIntegrallyClosed (Localization.AtPrime Q) ∧
        RingHom.ker (algebraMap C (Localization.AtPrime Q)) = RingHom.ker (algebraMap C L) := by
    have := IsIntegrallyClosedIn.isDomain_localization_atPrime T Q
    have : (RingHom.ker (algebraMap C L)).IsPrime := RingHom.ker_isPrime _
    refine ⟨IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime T Q,
      (eq_ker_algebraMap_of_isIntegral_of_mem_minimalPrimes _ hf₀ (by rw [hQP]; exact hP) hkQ
        ?_).symm⟩
    rw [RingHom.mem_ker, hCL, map_eq_zero_iff _ (algebraMap K L).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A K)]
    exact nonZeroDivisors.ne_zero hf₀
  rw [Algebra.isTamelyRamifiedWRT_iff_forall_liesOver
    (IsIntegralClosure.closure_range_eq_top_of_surjective (A := A) (M := .powers f) (C := C) χ hχ)
    hQ]
  intro Q _ hQP _
  have : Q.LiesOver (Ideal.span {f}) := ⟨hQP.symm⟩
  refine Algebra.isTamelyRamifiedAlong_def.mp h Q ?_ (hQP ▸ hP)
  simpa [Ideal.map_span] using Ideal.mem_minimalPrimes_map_of_liesOver hP Q

end TauCeti.Algebra
