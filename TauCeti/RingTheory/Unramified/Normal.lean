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
`S_q` is essentially of finite type over `R`. If `R_p` is a normal domain of finite Krull dimension
and `q` has height at least that of `p`, then `S` is étale over `R` at `q`. Compare SGA 1, Exposé I,
Théorème 9.5 (ii), on unramified morphisms to a normal scheme; here the hypothesis is a comparison
of dimensions. It shows that the unramified points of a dominant morphism of integral schemes,
locally of finite type over a locally Noetherian normal scheme, are étale, without purity of the
branch locus. Since unramifiedness at `q` already forces `ht q ≤ ht p`
(`Ideal.height_le_height_of_quasiFiniteAt`), the height condition says that the two heights agree.
No Noetherian hypothesis is needed. For instance `R_p` may be a valuation ring of dimension one, or
a field, when the height condition is automatic.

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
normal domain, `A_Q` is a (normal) domain (Stacks, Lemma 10.163.9 (033C)), and
`ht Q ≤ ht p ≤ ht q` because `A` is quasi-finite over `R`. A surjection from a domain of finite
dimension onto a ring of at least the same dimension is injective
(`RingHom.injective_iff_ringKrullDim_le_of_surjective`), so `S_q ≅ A_Q` is formally étale over
`R`.

If `S` has going down over `R`, no comparison of dimensions is needed: `q` contains a prime over the
generic point of `Spec R_p`. The prime of `A_Q` below it and the zero ideal lie over the same prime
of `R`, so they agree by quasi-finiteness, and `A_Q → S_q` is injective.

## Main results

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

open IsLocalRing

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The local structure of `S` at an unramified prime `q` over `p`, when `R_p` is a normal domain:
`S_q` is a quotient of the local ring, a domain, of a standard étale `R`-algebra at a prime over
`p`. -/
private theorem exists_standardEtale_surjective_of_isUnramifiedAt (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] [EssFiniteType R (Localization.AtPrime q)]
    [IsUnramifiedAt R q] [IsDomain (Localization.AtPrime p)]
    [IsIntegrallyClosed (Localization.AtPrime p)] :
    ∃ (P : StandardEtalePair R) (Q : Ideal P.Ring) (_ : Q.IsPrime)
      (θ : Localization.AtPrime Q →ₐ[R] Localization.AtPrime q),
      Q.LiesOver p ∧ IsDomain (Localization.AtPrime Q) ∧ Function.Surjective θ := by
  obtain ⟨P, Q, _, θ, hsurj⟩ :=
    FormallyUnramified.exists_standardEtale_localization_surjective R (Localization.AtPrime q)
  -- The surjective map `θ` is local, so `Q` lies over `p`.
  algebraize [θ.toRingHom]
  have : IsScalarTower R (Localization.AtPrime Q) (Localization.AtPrime q) :=
    .of_algebraMap_eq' θ.comp_algebraMap.symm
  have : IsLocalHom (algebraMap (Localization.AtPrime Q) (Localization.AtPrime q)) :=
    .of_surjective _ hsurj
  have : (maximalIdeal (Localization.AtPrime q)).LiesOver p := .trans _ q p
  have : (maximalIdeal (Localization.AtPrime Q)).LiesOver p :=
    .tower_bot (maximalIdeal (Localization.AtPrime q)) _ p
  have : Q.LiesOver p := .tower_bot (maximalIdeal (Localization.AtPrime Q)) Q p
  obtain rfl := Q.over_def p
  exact ⟨P, Q, _, θ, ‹_›,
    TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_localization_under R Q, hsurj⟩

/-- **Unramified algebras over a normal base of the same dimension are étale** (compare SGA 1,
Exposé I, Théorème 9.5 (ii)). Let `S` be an `R`-algebra unramified at a prime `q` over `p`, with
`S_q` essentially of finite type over `R`. If `R_p` is a normal domain of finite Krull dimension and
`ht p ≤ ht q`, then `S` is étale over `R` at `q`. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_height_le (p : Ideal R) [p.IsPrime] (q : Ideal S)
    [q.IsPrime] [q.LiesOver p] [EssFiniteType R (Localization.AtPrime q)] [IsUnramifiedAt R q]
    [IsDomain (Localization.AtPrime p)] [IsIntegrallyClosed (Localization.AtPrime p)]
    [FiniteRingKrullDim (Localization.AtPrime p)] (h : p.height ≤ q.height) : IsEtaleAt R q := by
  obtain ⟨P, Q, _, θ, _, _, hsurj⟩ := exists_standardEtale_surjective_of_isUnramifiedAt p q
  -- `A_Q` is a domain of finite dimension, at most that of `S_q`, so `θ` is injective.
  have hD : ringKrullDim (Localization.AtPrime Q) ≤ ringKrullDim (Localization.AtPrime p) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
      IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact_mod_cast Ideal.height_le_height_of_quasiFiniteAt p Q
  have : FiniteRingKrullDim (Localization.AtPrime Q) := finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton _),
      (hD.trans_lt ringKrullDim_lt_top).ne⟩
  have hq : ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
      IsLocalization.AtPrime.ringKrullDim_eq_height q]
    exact_mod_cast h
  have hinj : Function.Injective θ :=
    (θ.toRingHom.injective_iff_ringKrullDim_le_of_surjective hsurj).2 (hD.trans hq)
  exact FormallyEtale.of_equiv (AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩)

/-- **Unramified algebras with going down over a normal base are étale.** Let `S` be an `R`-algebra
with going down, unramified at a prime `q` over `p`, with `S_q` essentially of finite type over `R`.
If `R_p` is a normal domain, then `S` is étale over `R` at `q`. Unlike in
`Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`, the dimension of `R_p` may be infinite. -/
theorem IsEtaleAt.of_isUnramifiedAt_of_hasGoingDown [HasGoingDown R S] (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] [EssFiniteType R (Localization.AtPrime q)]
    [IsUnramifiedAt R q] [IsDomain (Localization.AtPrime p)]
    [IsIntegrallyClosed (Localization.AtPrime p)] : IsEtaleAt R q := by
  let T := Localization.AtPrime q
  obtain ⟨P, Q, _, θ, _, _, hsurj⟩ := exists_standardEtale_surjective_of_isUnramifiedAt p q
  let D := Localization.AtPrime Q
  algebraize [θ.toRingHom]
  have : IsScalarTower R D T := .of_algebraMap_eq' θ.comp_algebraMap.symm
  -- By going down, `q` contains a prime `q₀` of `S` over the generic point `p₀` of `Spec R_p`.
  let p₀ := RingHom.ker (algebraMap R (Localization.AtPrime p))
  have : p₀.IsPrime := RingHom.ker_isPrime _
  have hp₀ : p₀ ≤ p := (Ideal.ker_le_comap _).trans_eq Localization.AtPrime.under_maximalIdeal
  obtain ⟨q₀, hq₀, _, _⟩ := q.exists_ideal_le_liesOver_of_le (p := p₀) (q := p) hp₀
  obtain ⟨t, _, ht⟩ : ∃ t : Ideal T, ∃ _ : t.IsPrime, t.under S = q₀ := by
    have hdisj : Disjoint (q.primeCompl : Set S) q₀ :=
      Set.disjoint_left.mpr fun _ hx hx₀ ↦ hx (hq₀ hx₀)
    exact ⟨_, IsLocalization.isPrime_of_isPrime_disjoint _ T q₀ ‹_› hdisj,
      IsLocalization.under_map_of_isPrime_disjoint _ T ‹_› hdisj⟩
  -- The prime of `D` below it lies over `p₀`, as does `⊥`, so it is `⊥` as `D` is quasi-finite.
  have ht₀ : (t.under D).under R = p₀ := by
    rw [Ideal.under_under, ← Ideal.under_under (B := S), ht, ← q₀.over_def p₀]
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have hbot : p₀ ≤ (⊥ : Ideal D).under R := fun r hr ↦ by
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R (Localization.AtPrime p) D,
      RingHom.mem_ker.mp hr, map_zero]
    exact zero_mem _
  have hbt : (⊥ : Ideal D) = t.under D :=
    Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ bot_le
      (((Ideal.comap_mono bot_le).trans_eq ht₀).antisymm hbot |>.trans ht₀.symm)
  have hinj : Function.Injective θ := (injective_iff_map_eq_zero θ).mpr fun x hx ↦ by
    have : x ∈ t.under D := Ideal.mem_comap.mpr ((congrArg (· ∈ t) hx).mpr t.zero_mem)
    simpa [← hbt] using this
  exact FormallyEtale.of_equiv (AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩)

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
  have hmem : (⟨Q, hQ⟩ : PrimeSpectrum S) ∈ unramifiedLocus R S := h Q hQ1
  rw [unramifiedLocus_eq_compl_support] at hmem
  suffices (⟨q, ‹_›⟩ : PrimeSpectrum S) ∈ unramifiedLocus R S from this
  rw [unramifiedLocus_eq_compl_support]
  exact fun hsupp ↦ hmem (Module.mem_support_mono hqQ hsupp)

end Algebra
