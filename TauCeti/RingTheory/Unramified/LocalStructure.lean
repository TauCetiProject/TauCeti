/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.EssentialFiniteness
import TauCeti.RingTheory.LocalRing.Localization

/-!
# Local structure of unramified local algebras

Mathlib's `Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn` describes a finite type
`R`-algebra near a prime at which it is unramified: after inverting one element outside the prime
it becomes a quotient of a standard étale `R`-algebra. This file gives the version for a local
`R`-algebra essentially of finite type, in which the element no longer appears.

## Main results

* `Algebra.FormallyUnramified.exists_standardEtale_localization_surjective`: a local algebra
  essentially of finite type and formally unramified over `R` is a quotient of a localization of a
  standard étale `R`-algebra at a prime ideal.
-/

public section

namespace Algebra.FormallyUnramified

/-- **Local structure of an unramified local algebra.** Every local `R`-algebra that is
essentially of finite type and formally unramified over `R` is a quotient of the localization of a
standard étale `R`-algebra at a prime ideal. This is the local form of Mathlib's
`Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn`, from which it is deduced. -/
theorem exists_standardEtale_localization_surjective (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] [EssFiniteType R S] [FormallyUnramified R S] :
    ∃ (P : StandardEtalePair R) (Q : Ideal P.Ring) (_ : Q.IsPrime)
      (θ : Localization.AtPrime Q →ₐ[R] S), Function.Surjective θ := by
  let A := EssFiniteType.subalgebra R S
  let q : Ideal A := (IsLocalRing.maximalIdeal S).under A
  have : IsLocalization.AtPrime S q := EssFiniteType.isLocalization_atPrime_subalgebra R S
  have : IsUnramifiedAt R q :=
    FormallyUnramified.of_equiv ((IsLocalization.algEquiv q.primeCompl S _).restrictScalars R)
  obtain ⟨f, hfq, P, φ, hφ⟩ := IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) q
  -- `S` is a localization of `A_f`, so `ψ : P.Ring → A_f → S` is surjective on stalks.
  have hf (y : Submonoid.powers f) : IsUnit (IsScalarTower.toAlgHom R A S y) :=
    IsLocalization.map_units S (⟨y, Submonoid.powers_le.mpr hfq y.property⟩ : q.primeCompl)
  let g : Localization.Away f →ₐ[R] S := IsLocalization.liftAlgHom hf
  let ψ : P.Ring →ₐ[R] S := g.comp φ
  have hg : (g : Localization.Away f →+* S).SurjectiveOnStalks := by
    refine .of_comp (f := algebraMap A (Localization.Away f)) ?_
    unfold g
    rw [← AlgHom.toRingHom_eq_coe, IsLocalization.liftAlgHom_toRingHom, IsLocalization.lift_comp,
      AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom]
    exact RingHom.surjectiveOnStalks_of_isLocalization (M := q.primeCompl) S
  have hψ : ψ.toRingHom.SurjectiveOnStalks := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
    exact hg.comp (RingHom.surjectiveOnStalks_of_surjective (by rwa [AlgHom.coe_toRingHom]))
  -- Hence `ψ` induces a surjection from a localization of `P.Ring` onto `S`, which is local.
  let Q := (IsLocalRing.maximalIdeal S).comap ψ.toRingHom
  let e := IsLocalRing.algEquivLocalizationAtMaximalIdeal R S
  let θ := Localization.localAlgHom Q (IsLocalRing.maximalIdeal S) ψ rfl
  have hθ : Function.Surjective θ := by
    rw [funext (Localization.localAlgHom_apply Q _ ψ rfl)]
    exact hψ.localRingHom_surjective Q _ rfl
  refine ⟨P, Q, inferInstance, e.symm.toAlgHom.comp θ, ?_⟩
  rw [AlgHom.coe_comp]
  exact e.symm.surjective.comp hθ

end Algebra.FormallyUnramified
