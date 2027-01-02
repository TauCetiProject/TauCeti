/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.MinimalPrime.TorsionFree
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.QuasiFinite.Height
import TauCeti.RingTheory.Unramified.LocalStructure

/-!
# Unramified algebras over a normal base

Let `S` be an `R`-algebra and `q` a prime of `S` over `p`, at which `S` is unramified over `R` and
`S_q` is essentially of finite type over `R`. If `R_p` is a normal domain and `R_p → S_q` is
injective, then `S` is étale over `R` at `q`. Compare SGA 1, Exposé I, Théorème 9.5 (ii), on
unramified morphisms to a normal scheme. It shows that the unramified points of a dominant morphism
of integral schemes, locally of finite type over a normal scheme, are étale, without purity of the
branch locus. No Noetherian hypothesis is needed.

Two conditions imply injectivity. One is that `R_p` has finite Krull dimension and `q` has height
at least that of `p`. Since unramifiedness at `q` already forces `ht q ≤ ht p`
(`Ideal.height_le_height_of_quasiFiniteAt`), this says that the two heights agree. For instance
`R_p` may be a valuation ring of dimension one, where the condition says that `q` has positive
height, or a field, where the condition is automatic. The other is that `S_q` has going down over
`R`, with no bound on the dimension.

Over a domain `R` that has a prime of height one, for instance a Noetherian domain which is not a
field, an integral torsion-free algebra that is unramified at its primes of height one is also
unramified at its primes of height zero. Height-zero primes are the generic points of `Spec S`; each
is a generization of a height-one prime, so the hypothesis of purity of the branch locus (Stacks,
Lemma 58.21.4 (0BMB)), which only constrains codimension-one points, extends to them.

## Proof

By the local structure of unramified local algebras
(`Algebra.FormallyUnramified.exists_standardEtale_localization_surjective`), there are a standard
étale `R`-algebra `A` and a prime `Q` of `A` with a surjection `A_Q → S_q`. A surjective
homomorphism of local rings is local, so `Q` lies over `p`. As `A` is étale over `R` and `R_p` is a
normal domain, `A_Q` is a (normal) domain (Stacks, Lemma 10.163.9 (033C)). As `R_p → S_q` is
injective and `A_Q` is a domain that is quasi-finite, hence algebraic, over `R_p`, the map
`A_Q → S_q` is injective. So `S_q ≅ A_Q` is formally étale over `R`.

If `R_p` has finite Krull dimension and `ht p ≤ ht q`, then `R_p → S_q` is injective because `S_q`
is quasi-finite over `R_p` and has at least its dimension
(`Algebra.QuasiFinite.injective_algebraMap_of_ringKrullDim_le`). If `S_q` has going down over `R`,
then it has going down over the domain `R_p` (`Algebra.HasGoingDown.tower_top_of_comap_injective`),
so `R_p → S_q` is injective (`Algebra.HasGoingDown.injective_algebraMap`).

## Main results

* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_injective`: an algebra unramified at `q` over `p`, with
  `S_q` essentially of finite type, `R_p` a normal domain and `R_p → S_q` injective, is étale at
  `q`.
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`: an algebra unramified at `q` over `p`, with
  `S_q` essentially of finite type, `R_p` a normal domain of finite dimension and `ht p ≤ ht q`, is
  étale at `q`.
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_hasGoingDown`: an algebra unramified at `q` over `p`,
  with `S_q` essentially of finite type and with going down, and `R_p` a normal domain, is étale at
  `q`.
* `Algebra.IsUnramifiedAt.of_forall_height_eq_one`: over a domain with a prime of height one, an
  integral torsion-free algebra unramified at every prime of height one is unramified at every
  prime of height at most one.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé I, Théorème 9.5.
* [Stacks Project, Lemma 10.163.9](https://stacks.math.columbia.edu/tag/033C), normality of
  étale algebras over a normal ring.
* [Stacks Project, Lemma 58.21.4](https://stacks.math.columbia.edu/tag/0BMB), purity of the branch
  locus, whose unramifiedness hypothesis is at the points of codimension one.
-/

public section

open IsLocalRing KaehlerDifferential

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Unramified algebras over a normal base are étale where the base injects** (compare SGA 1,
Exposé I, Théorème 9.5 (ii)). Let `S` be an `R`-algebra unramified at a prime `q` over `p`, with
`S_q` essentially of finite type over `R`. If `R_p` is a normal domain and `R_p → S_q` is injective,
then `S` is étale over `R` at `q`. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_injective (p : Ideal R) [p.IsPrime] (q : Ideal S)
    [q.IsPrime] [q.LiesOver p] [EssFiniteType R (Localization.AtPrime q)] [IsUnramifiedAt R q]
    [IsDomain (Localization.AtPrime p)] [IsIntegrallyClosed (Localization.AtPrime p)]
    (h : Function.Injective (Localization.localRingHom p q (algebraMap R S) (q.over_def p))) :
    IsEtaleAt R q := by
  let T := Localization.AtPrime q
  obtain ⟨P, Q, _, θ, hsurj⟩ :=
    FormallyUnramified.exists_standardEtale_localization_surjective R T
  let D := Localization.AtPrime Q
  algebraize [θ.toRingHom]
  have hθ : ⇑(algebraMap D T) = θ := funext θ.algebraMap_toAlgebra_apply
  have : IsScalarTower R D T := .of_algebraMap_eq fun r ↦ by rw [hθ, θ.commutes]
  -- The surjective map `θ : A_Q → S_q` is local, so `Q` lies over `p`, and `A_Q` is a domain.
  have : IsLocalHom (algebraMap D T) := .of_surjective _ (by rwa [hθ])
  have : (maximalIdeal T).LiesOver p := .trans _ q p
  have : (maximalIdeal D).LiesOver p := .tower_bot (maximalIdeal T) (maximalIdeal D) p
  have : Q.LiesOver p := .tower_bot (maximalIdeal D) Q p
  obtain rfl := Q.over_def p
  have := TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_localization_under R Q
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R) q
  let Rp := Localization.AtPrime (Q.under R)
  have : IsScalarTower Rp D T :=
    IsLocalization.isScalarTower_of_isScalarTower (Q.under R).primeCompl Rp D T
  -- `A_Q` is a quasi-finite domain over `R_p`, hence algebraic, so `θ` is injective as `R_p → S_q`
  -- is.
  have : QuasiFinite Rp D := .of_restrictScalars R Rp D
  have hinj : Function.Injective θ := by
    rw [← Localization.AtPrime.algebraMap_eq] at h
    rw [← hθ]
    exact Algebra.IsAlgebraic.injective_tower_top (R := Rp) D h
  exact FormallyEtale.of_equiv (AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩)

/-- **Unramified algebras over a normal base of the same dimension are étale.** Let `S` be an
`R`-algebra unramified at a prime `q` over `p`, with `S_q` essentially of finite type over `R`. If
`R_p` is a normal domain of finite Krull dimension and `ht p ≤ ht q`, then `S` is étale over `R` at
`q`. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_height_le (p : Ideal R) [p.IsPrime] (q : Ideal S)
    [q.IsPrime] [q.LiesOver p] [EssFiniteType R (Localization.AtPrime q)] [IsUnramifiedAt R q]
    [IsDomain (Localization.AtPrime p)] [IsIntegrallyClosed (Localization.AtPrime p)]
    [FiniteRingKrullDim (Localization.AtPrime p)] (h : p.height ≤ q.height) : IsEtaleAt R q := by
  let Rp := Localization.AtPrime p
  let T := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : EssFiniteType Rp T := .of_comp R Rp T
  have hdim : ringKrullDim Rp ≤ ringKrullDim T := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Rp,
      IsLocalization.AtPrime.ringKrullDim_eq_height q T]
    exact mod_cast h
  refine .of_isUnramifiedAt_of_injective p q ?_
  rw [← Localization.AtPrime.algebraMap_eq]
  exact QuasiFinite.injective_algebraMap_of_ringKrullDim_le hdim

/-- **Unramified algebras with going down over a normal base are étale.** Let `S` be an `R`-algebra
unramified at a prime `q` over `p`, such that `S_q` is essentially of finite type over `R` and
satisfies going down over `R`, for instance because `S` does. If `R_p` is a normal domain, then `S`
is étale over `R` at `q`. Unlike in `Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`, the
dimension of `R_p` may be infinite. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_hasGoingDown (p : Ideal R) [p.IsPrime] (q : Ideal S)
    [q.IsPrime] [q.LiesOver p] [HasGoingDown R (Localization.AtPrime q)]
    [EssFiniteType R (Localization.AtPrime q)] [IsUnramifiedAt R q]
    [IsDomain (Localization.AtPrime p)] [IsIntegrallyClosed (Localization.AtPrime p)] :
    IsEtaleAt R q := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : HasGoingDown (Localization.AtPrime p) (Localization.AtPrime q) :=
    .tower_top_of_comap_injective (PrimeSpectrum.localization_comap_injective _ p.primeCompl)
  refine .of_isUnramifiedAt_of_injective p q ?_
  rw [← Localization.AtPrime.algebraMap_eq]
  exact HasGoingDown.injective_algebraMap _ _

/-- Let `S` be an integral, torsion-free algebra over a domain `R` that has a prime of height one,
such as a Noetherian domain which is not a field
(`Ideal.exists_isPrime_height_eq_one_of_not_isField`). If `S` is unramified over `R` at every prime
of height one, then it is unramified over `R` at every prime of height at most one. -/
theorem IsUnramifiedAt.of_forall_height_eq_one [IsDomain R] [Algebra.IsIntegral R S]
    [Module.IsTorsionFree R S] (hR : ∃ p : Ideal R, p.IsPrime ∧ p.height = 1)
    (h : ∀ (Q : Ideal S) [Q.IsPrime], Q.height = 1 → IsUnramifiedAt R Q)
    (q : Ideal S) [q.IsPrime] (hq : q.height ≤ 1) : IsUnramifiedAt R q := by
  rcases hq.lt_or_eq with hq | hq
  swap
  · exact h q hq
  -- `q` is a minimal prime, so it lies over the zero ideal of `R`.
  have hq0 : q.under R = ⊥ := Ideal.under_eq_bot_of_mem_minimalPrimes_of_isTorsionFree
    (Ideal.height_eq_zero_iff.mp (Order.lt_one_iff.mp hq))
  obtain ⟨p, _, hp1⟩ := hR
  -- By going up, `q` lies strictly below a prime `Q` over `p`, which has height one.
  obtain ⟨Q, hqQ, hQ, hQp⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p q (hq0 ▸ bot_le)
  have hlt : q < Q := hqQ.lt_of_ne fun hqQ ↦ by
    simp [← hQp, ← hqQ, hq0] at hp1
  have hQ1 : Q.height = 1 := le_antisymm (hp1 ▸ hQp ▸ Q.height_le_height_under_of_isIntegral)
    (le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt))
  -- The unramified locus is stable under generization, as the complement of a support.
  have hloc (P : PrimeSpectrum S) :
      IsUnramifiedAt R P.asIdeal ↔ P ∉ Module.support S Ω[S⁄R] := by
    rw [← Set.mem_compl_iff, ← unramifiedLocus_eq_compl_support, unramifiedLocus, Set.mem_ofPred_eq]
  exact (hloc ⟨q, ‹_›⟩).mpr fun hsupp ↦
    (hloc ⟨Q, hQ⟩).mp (h Q hQ1) (Module.mem_support_mono hqQ hsupp)

end Algebra
