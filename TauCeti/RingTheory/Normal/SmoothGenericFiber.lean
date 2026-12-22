/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Normal.Flat

import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.Smooth.Regular

/-!
# Normality of base changes with smooth generic fibre

Let `R` be a ring, `s ∈ R`, and `A` an `R`-algebra whose generic fibre `A[1/s] = R[1/s] ⊗[R] A`
is smooth over `R[1/s]`. Let `R → R'` be flat with `R ⧸ s → R' ⧸ s R'` surjective and `R'[1/s]`
a regular ring. If `A` is normal at the primes containing `s` and `A ⊗[R] R'` is Noetherian, then
`A ⊗[R] R'` is normal: every localization at a prime is an integrally closed domain.

Away from `s`, the base change `A ⊗[R] R'` becomes `A ⊗[R] R'[1/s] = R'[1/s] ⊗[R[1/s]] A[1/s]`,
which is smooth over the regular ring `R'[1/s]` and therefore regular. Above `s`, the local rings
of `A ⊗[R] R'` are flat over those of `A` with the same closed fibre, and Serre's criterion
transports normality (`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_quotientMap_surjective`).
No separability of `R'[1/s]` over `R[1/s]` is needed: smoothness of the generic fibre survives
every base change.

The main example is a discrete valuation ring `R` with uniformizer `s` and its completion
`R' = R̂`. The fraction field of `R̂` need not be separable over that of `R` when `R` is not
excellent, so the base change map `R → R̂` need not be regular; the smoothness of the generic
fibre is what replaces it. This is how a normal model of a smooth curve over an arbitrary discrete
valuation ring is compared with its base change to the completion, an excellent ring, whose normal
local rings have normal completions as Lipman's resolution of two-dimensional schemes by normalized
blowups requires.

## Main results

* `TauCeti.isRegularLocalRing_localization_tensorProduct_of_smooth`: if `A[1/s]` is smooth over
  `R[1/s]` and `R'[1/s]` is regular, the local rings of `A ⊗[R] R'` at primes not containing `s`
  are regular.
* `TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_smooth`: normality of
  `A ⊗[R] R'`.
* `TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_adicCompletion`:
  for a discrete valuation ring `R` and a finite type `R`-algebra `A` with smooth generic fibre,
  normal along its special fibre, the base change of `A` to the completion of `R` is normal.

## References

* [Stacks Project, Lemma 55.8.2](https://stacks.math.columbia.edu/tag/0C2T), whose proof passes
  through the normality of the base change of a normal model with smooth generic fibre to the
  completion of the discrete valuation ring.
* [Stacks Project, Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S), Serre's criterion
  for normality.
-/

public section

universe u

open TensorProduct IsLocalRing

namespace TauCeti

section Regular

variable {R R' A : Type*} [CommRing R] [CommRing R'] [CommRing A] [Algebra R R'] [Algebra R A]
  (s : R) (K K' : Type*) [CommRing K] [Algebra R K] [IsLocalization.Away s K]
  [CommRing K'] [Algebra R' K'] [IsLocalization.Away (algebraMap R R' s) K']

/-- **Regularity away from `s`.** Let `K = R[1/s]` and `K' = R'[1/s]`. If the generic fibre
`K ⊗[R] A` is smooth over `K` and `K'` is a regular ring, then the localization of `A ⊗[R] R'` at
every prime not containing `s` is a regular local ring. -/
theorem isRegularLocalRing_localization_tensorProduct_of_smooth [IsRegularRing K']
    [Algebra.Smooth K (K ⊗[R] A)] (Q : Ideal (A ⊗[R] R')) [Q.IsPrime]
    (hQ : algebraMap R (A ⊗[R] R') s ∉ Q) : IsRegularLocalRing (Localization.AtPrime Q) := by
  -- `K'` is a `K`-algebra, and `K' ⊗[K] (K ⊗[R] A) = K' ⊗[R] A` is smooth over `K'`.
  let : Algebra R K' := ((algebraMap R' K').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' K' := .of_algebraMap_eq' rfl
  have hs : IsUnit (algebraMap R K' s) :=
    IsLocalization.Away.algebraMap_isUnit (S := K') (algebraMap R R' s)
  let : Algebra K K' := (IsLocalization.Away.lift s hs).toAlgebra
  have : IsScalarTower R K K' := .of_algebraMap_eq fun r ↦
    (IsLocalization.Away.lift_eq s hs r).symm
  have : IsRegularRing (K' ⊗[K] (K ⊗[R] A)) := IsRegularRing.of_smooth (R := K')
  have : IsRegularRing (A ⊗[R] K') := .of_ringEquiv
    ((Algebra.TensorProduct.cancelBaseChange R K K' K' A).toRingEquiv.trans
      (Algebra.TensorProduct.comm R K' A).toRingEquiv)
  -- `A ⊗[R] K'` is the localization of `A ⊗[R] R'` away from `s`.
  let M := (Submonoid.powers (algebraMap R R' s)).map
    (Algebra.TensorProduct.includeRight (R := R) (A := A))
  let : Algebra (A ⊗[R] R') (A ⊗[R] K') :=
    (Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom R R' K')).toAlgebra
  have : IsScalarTower A (A ⊗[R] R') (A ⊗[R] K') := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have : IsLocalization M (A ⊗[R] K') :=
    IsLocalization.tensorProduct_tensorProduct_right R A _ K'
      (by ext; simp [RingHom.algebraMap_toAlgebra])
  have hd : Disjoint (M : Set (A ⊗[R] R')) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ hn
    refine hQ (Ideal.IsPrime.mem_of_pow_mem ‹_› n ?_)
    simpa [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
      using hn
  -- The local ring at `Q` is a localization of the regular ring `A ⊗[R] K'`.
  obtain ⟨Q', _, rfl⟩ : ∃ Q' : Ideal (A ⊗[R] K'), Q'.IsPrime ∧ Q'.under (A ⊗[R] R') = Q :=
    ⟨_, IsLocalization.isPrime_of_isPrime_disjoint M _ Q ‹_› hd,
      IsLocalization.under_map_of_isPrime_disjoint M _ ‹_› hd⟩
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime Q') Q'
  exact .of_ringEquiv (IsLocalization.algEquiv (Q'.under (A ⊗[R] R')).primeCompl
    (Localization.AtPrime Q') (Localization.AtPrime (Q'.under (A ⊗[R] R')))).toRingEquiv

end Regular

section Normal

variable {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A] [Algebra R R'] [Algebra R A]
  (s : R) (K K' : Type*) [CommRing K] [Algebra R K] [IsLocalization.Away s K]
  [CommRing K'] [Algebra R' K'] [IsLocalization.Away (algebraMap R R' s) K']

/-- **Normality of a base change with smooth generic fibre.** Let `s ∈ R`,
`K = R[1/s]` and `K' = R'[1/s]`. Suppose that `R'` is flat over `R`, that `R ⧸ s → R' ⧸ s R'` is
surjective and that `K'` is a regular ring. If `A` is normal at every prime containing `s`, its
generic fibre `K ⊗[R] A` is smooth over `K`, and `A ⊗[R] R'` is Noetherian, then `A ⊗[R] R'` is
normal: its localization at every prime is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_smooth [Module.Flat R R']
    [IsNoetherianRing (A ⊗[R] R')] [IsRegularRing K'] [Algebra.Smooth K (K ⊗[R] A)]
    (hs : Function.Surjective (Ideal.quotientMap ((Ideal.span {s}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map))
    (hA : ∀ (p : Ideal A) [p.IsPrime], algebraMap R A s ∈ p →
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    ∀ (Q : Ideal (A ⊗[R] R')) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  have hI : (Ideal.span {s}).map (algebraMap R A) = Ideal.span {algebraMap R A s} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine forall_isDomain_and_isIntegrallyClosed_of_quotientMap_surjective
    (Ideal.quotientMap_tensorProduct_surjective hs) (fun p _ hp ↦ hA p ?_) fun Q _ hQ ↦ ?_
  · rwa [hI, Ideal.span_singleton_le_iff_mem] at hp
  · have : IsRegularLocalRing (Localization.AtPrime Q) :=
      isRegularLocalRing_localization_tensorProduct_of_smooth s K K' Q fun h ↦ hQ <| by
        rwa [hI, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
          ← IsScalarTower.algebraMap_apply]
    exact ⟨inferInstance, inferInstance⟩

end Normal

/-- **Normality of the base change of a model to the completion** (a step in the proof of Stacks,
Lemma 55.8.2). Let `R` be a discrete valuation ring with fraction field `K`, and `A` a finite type
`R`-algebra whose generic fibre `K ⊗[R] A` is smooth over `K`. If `A` is normal at the primes of
its special fibre, then the base change of `A` to the completion `R̂` of `R` is normal: its
localization at every prime is an integrally closed domain. No excellence of `R` is assumed. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_adicCompletion {R A : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra.Smooth K (K ⊗[R] A)]
    (hA : ∀ (p : Ideal A) [p.IsPrime], (maximalIdeal R).map (algebraMap R A) ≤ p →
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    ∀ (Q : Ideal (A ⊗[R] AdicCompletion (maximalIdeal R) R)) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  let S := AdicCompletion (maximalIdeal R) R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away ϖ K := hϖ.isLocalizationAway_fractionRing
  have : IsNoetherianRing S :=
    (maximalIdeal R).isNoetherianRing_adicCompletion_of_fg (IsNoetherian.noetherian _)
  have : IsNoetherianRing (S ⊗[R] A) := Algebra.FiniteType.isNoetherianRing S _
  have : IsNoetherianRing (A ⊗[R] S) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R S A).toRingEquiv
  refine forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_smooth ϖ K
    (Localization.Away (algebraMap R S ϖ)) ?_ fun p _ hp ↦ hA p ?_
  · rw [← hϖ.maximalIdeal_eq]
    exact (AdicCompletion.quotientMap_algebraMap_bijective_one
      (IsNoetherian.noetherian (maximalIdeal R))).surjective
  · rwa [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]

end TauCeti
