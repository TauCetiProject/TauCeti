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
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.MinimalPrime.TorsionFree
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Integral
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
height, or a field, where the condition is automatic. The other is that `S` has going down over
`R`, with no bound on the dimension.

Over a Noetherian domain `R` which is not a field, an integral torsion-free algebra that is
unramified at its primes of height one is also unramified at its primes of height zero. Height-zero
primes are the generic points of `Spec S`; each is a generization of a height-one prime, so the
hypothesis of purity of the branch locus (Stacks, Lemma 58.21.4 (0BMB)), which only constrains
codimension-one points, extends to them.

## Proof

By the local structure of unramified local algebras
(`Algebra.FormallyUnramified.exists_standardEtale_localization_surjective`), there are a standard
étale `R`-algebra `A` and a prime `Q` of `A` with a surjection `A_Q → S_q`. A surjective
homomorphism of local rings is local, so `Q` lies over `p`. As `A` is étale over `R` and `R_p` is a
normal domain, `A_Q` is a (normal) domain (Stacks, Lemma 10.163.9 (033C)). As `R_p → S_q` is
injective, `S_q` has a prime over the zero ideal of `R_p`. The prime of `A_Q` below it and the zero
ideal of `A_Q` lie over the same prime of `R_p`, so they agree by quasi-finiteness. Hence
`A_Q → S_q` is injective, and `S_q ≅ A_Q` is formally étale over `R`.

If `ht p ≤ ht q`, let `B` be the image of `R_p` in `S_q`. As `S_q` is quasi-finite over `B`,
`dim R_p ≤ dim S_q ≤ dim B`. A surjection from a domain of finite dimension onto a ring of at least
the same dimension is injective (`RingHom.injective_iff_ringKrullDim_le_of_surjective`), so
`R_p → B` is injective. If `S` has going down over `R`, then `q` contains a prime over the generic
point of `Spec R_p`, and an element of `R` that vanishes in `S_q` lies in that prime.

## Main results

* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_injective`: an algebra unramified at `q` over `p`, with
  `S_q` essentially of finite type, `R_p` a normal domain and `R_p → S_q` injective, is étale at
  `q`.
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`: an algebra unramified at `q` over `p`, with
  `S_q` essentially of finite type, `R_p` a normal domain of finite dimension and `ht p ≤ ht q`, is
  étale at `q`.
* `Algebra.IsEtaleAt.of_isUnramifiedAt_of_hasGoingDown`: an algebra with going down, unramified at
  `q` over `p`, with `S_q` essentially of finite type and `R_p` a normal domain, is étale at `q`.
* `Algebra.IsUnramifiedAt.of_forall_height_eq_one`: over a Noetherian domain which is not a field,
  an integral torsion-free algebra unramified at every prime of height one is unramified at every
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
  have hθ (x : D) : algebraMap D T x = θ x := rfl
  have : IsScalarTower R D T := .of_algebraMap_eq' θ.comp_algebraMap.symm
  -- The surjective map `θ : A_Q → S_q` is local, so `Q` lies over `p`, and `A_Q` is a domain.
  have : IsLocalHom (algebraMap D T) := .of_surjective _ hsurj
  have : (maximalIdeal T).LiesOver p := .trans _ q p
  have : (maximalIdeal D).LiesOver p := .tower_bot (maximalIdeal T) (maximalIdeal D) p
  have : Q.LiesOver p := .tower_bot (maximalIdeal D) Q p
  obtain rfl := Q.over_def p
  have := TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_localization_under R Q
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q
  let := Localization.AtPrime.algebraOfLiesOver (Q.under R) q
  let Rp := Localization.AtPrime (Q.under R)
  have : IsScalarTower Rp D T := .of_algebraMap_eq' <|
    IsLocalization.ringHom_ext (Q.under R).primeCompl <| by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R Rp D, ← IsScalarTower.algebraMap_eq,
        ← IsScalarTower.algebraMap_eq]
  -- `S_q` has a prime `t` over the zero ideal of `R_p`. So has `A_Q`, and it is the zero ideal, as
  -- `A_Q` is a quasi-finite domain over `R_p`.
  obtain ⟨t, _, ht⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective h ⊥
    (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  have : QuasiFinite Rp D := .of_restrictScalars R Rp D
  have hbt : (⊥ : Ideal D) = t.under D :=
    QuasiFinite.eq_of_le_of_under_eq (R := Rp) _ _ bot_le <| by
      have ht' : (t.under D).under Rp = ⊥ := by rwa [Ideal.under_under]
      rw [ht', eq_bot_iff, ← ht']
      exact Ideal.comap_mono bot_le
  have hinj : Function.Injective θ := (injective_iff_map_eq_zero θ).mpr fun x hx ↦ by
    have hxt : x ∈ t.under D := by
      rw [Ideal.mem_comap, hθ, hx]
      exact t.zero_mem
    rwa [← hbt, Ideal.mem_bot] at hxt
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
  let f := algebraMap Rp T
  let B := f.range
  -- `S_q` is quasi-finite over the image `B` of `R_p`, so `dim R_p ≤ dim S_q ≤ dim B`. Hence the
  -- surjection `R_p → B` is injective.
  have : EssFiniteType Rp T := .of_comp R Rp T
  algebraize [f.rangeRestrict]
  have : IsScalarTower Rp B T := .of_algebraMap_eq fun _ ↦ rfl
  have : QuasiFinite B T := .of_restrictScalars Rp B T
  have hdim : ringKrullDim Rp ≤ ringKrullDim B := by
    calc ringKrullDim Rp = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p Rp
      _ ≤ q.height := mod_cast h
      _ = (maximalIdeal T).height := by
        rw [maximalIdeal_height_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height q T]
      _ ≤ ((maximalIdeal T).under B).height :=
        mod_cast (maximalIdeal T).height_le_height_under_of_quasiFinite
      _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  have hinj : Function.Injective f.rangeRestrict :=
    (f.rangeRestrict.injective_iff_ringKrullDim_le_of_surjective
      f.rangeRestrict_surjective).mpr hdim
  exact .of_isUnramifiedAt_of_injective p q (Subtype.val_injective.comp hinj)

/-- **Unramified algebras with going down over a normal base are étale.** Let `S` be an `R`-algebra
with going down, unramified at a prime `q` over `p`, with `S_q` essentially of finite type over `R`.
If `R_p` is a normal domain, then `S` is étale over `R` at `q`. Unlike in
`Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`, the dimension of `R_p` may be infinite. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_hasGoingDown [HasGoingDown R S] (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] [EssFiniteType R (Localization.AtPrime q)]
    [IsUnramifiedAt R q] [IsDomain (Localization.AtPrime p)]
    [IsIntegrallyClosed (Localization.AtPrime p)] : IsEtaleAt R q := by
  refine .of_isUnramifiedAt_of_injective p q ((injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_)
  -- By going down, `q` contains a prime `q₀` of `S` over the generic point `p₀` of `Spec R_p`.
  let p₀ := RingHom.ker (algebraMap R (Localization.AtPrime p))
  have : p₀.IsPrime := RingHom.ker_isPrime _
  have hp₀ : p₀ ≤ p := (Ideal.ker_le_comap _).trans_eq Localization.AtPrime.under_maximalIdeal
  obtain ⟨q₀, hq₀, _, _⟩ := q.exists_ideal_le_liesOver_of_le (p := p₀) (q := p) hp₀
  -- If `r / s` maps to zero in `S_q`, then `r` lies in `q₀`, hence in `p₀`, so `r / s = 0`.
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  have hr : algebraMap R S r ∈ q₀ :=
    (Ideal.IsPrime.mem_or_mem_of_mul_eq_zero ‹_› hm).resolve_left fun hmq ↦ m.property (hq₀ hmq)
  have hr₀ : r ∈ p₀ := by rwa [q₀.over_def p₀, Ideal.mem_comap]
  rw [IsLocalization.mk'_eq_mul_mk'_one, RingHom.mem_ker.mp hr₀, zero_mul]

/-- Let `S` be an integral, torsion-free algebra over a Noetherian domain `R` which is not a field.
If `S` is unramified over `R` at every prime of height one, then it is unramified over `R` at every
prime of height at most one. -/
theorem IsUnramifiedAt.of_forall_height_eq_one [IsDomain R] [IsNoetherianRing R]
    [Algebra.IsIntegral R S] [Module.IsTorsionFree R S] (hR : ¬IsField R)
    (h : ∀ (Q : Ideal S) [Q.IsPrime], Q.height = 1 → IsUnramifiedAt R Q)
    (q : Ideal S) [q.IsPrime] (hq : q.height ≤ 1) : IsUnramifiedAt R q := by
  rcases hq.lt_or_eq with hq | hq
  swap
  · exact h q hq
  -- `q` is a minimal prime, so it lies over a minimal prime of `R`, which is the zero ideal.
  have hq0 : q.under R = ⊥ := by
    simpa [IsDomain.minimalPrimes_eq_singleton_bot] using
      Ideal.under_mem_minimalPrimes_of_isTorsionFree (A := R)
        (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
        (Ideal.height_eq_zero_iff.mp (Order.lt_one_iff.mp hq))
  obtain ⟨p, _, hp1⟩ := Ideal.exists_isPrime_height_eq_one_of_not_isField hR
  -- By going up, `q` lies strictly below a prime `Q` over `p`, which has height one.
  obtain ⟨Q, hqQ, hQ, hQp⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p q (hq0 ▸ bot_le)
  have hlt : q < Q := hqQ.lt_of_ne fun hqQ ↦ by
    simp [← hQp, ← hqQ, hq0] at hp1
  have hQ1 : Q.height = 1 := le_antisymm (hp1 ▸ hQp ▸ Q.height_le_height_under_of_isIntegral)
    (Order.one_le_iff_ne_zero.mpr fun h0 ↦
      hlt.not_ge ((Ideal.height_eq_zero_iff.mp h0).2 ⟨‹_›, bot_le⟩ hqQ))
  -- The unramified locus is stable under generization, as the complement of a support.
  have hloc (P : PrimeSpectrum S) :
      IsUnramifiedAt R P.asIdeal ↔ P ∉ Module.support S Ω[S⁄R] := by
    rw [← Set.mem_compl_iff, ← unramifiedLocus_eq_compl_support]
    rfl
  exact (hloc ⟨q, ‹_›⟩).mpr fun hsupp ↦
    (hloc ⟨Q, hQ⟩).mp (h Q hQ1) (Module.mem_support_mono hqQ hsupp)

end Algebra
