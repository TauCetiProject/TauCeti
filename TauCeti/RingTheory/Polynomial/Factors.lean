/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Algebra.Polynomial.FieldDivision
import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# The monic irreducible factors of a polynomial over a field

For a polynomial `f` over a field `K`, `Polynomial.Factors f` is the type of its distinct monic
irreducible factors: the subtype of `K[X]` cut out by `Irreducible p ∧ p.Monic ∧ p ∣ f`. Working
with this subtype rather than with `normalizedFactors f` keeps `DecidableEq K` out of the
statements; the two are compared by Mathlib's `Polynomial.mem_normalizedFactors_iff`, whose
conjunct order the predicate above follows.

The factors are pairwise coprime, and when `f` is nonzero and squarefree their product is
associated to `f`. The Chinese Remainder Theorem then decomposes `K[X] ⧸ (f)` into the product
of the fields `K[X] ⧸ (p)`.

## Main definitions

* `Polynomial.Factors`: the distinct monic irreducible factors of `f`, as a type.
* `Polynomial.Factors.linearEquivRoots`: the linear factors correspond to the roots of `f`, with
  `linearEquivRoots_apply` and `linearEquivRoots_symm_apply` computing both directions.
* `Polynomial.primeFactorsPermOfMapEq`: the permutation of
  `UniqueFactorizationMonoid.primeFactors P` induced by an automorphism `σ : K ≃+* K` fixing `P`.

## Main results

* `Polynomial.Factors.finite`: a nonzero polynomial has finitely many factors.
* `Polynomial.Factors.infinite_zero`, `Polynomial.Factors.finite_iff`: the zero polynomial has
  infinitely many factors (an instance), so finiteness characterizes nonzero polynomials.
* `Polynomial.Factors.normalizedFactors_eq_map_univ_val`: for a nonzero squarefree polynomial,
  its normalized factors are precisely the distinct monic irreducible factors.
* `Polynomial.Factors.subsingleton_iff_exists_associated_pow`: a polynomial has at most one factor
  exactly when it is a unit times a power of an irreducible polynomial.
* `Polynomial.Factors.isCoprime`: distinct factors are coprime.
* `Polynomial.Factors.associated_prod`: for `f` nonzero and squarefree, the product of its
  distinct monic irreducible factors is associated to `f`.
* `Polynomial.Factors.isCoprime_iff_forall_not_dvd` and `Polynomial.Factors.gcd_eq_one_iff`
  characterize coprimality and `gcd x f = 1` by the absence of factors of `f` dividing `x`.
* `Polynomial.Factors.dvd_iff_forall_dvd` characterizes `f ∣ x` for squarefree `f` by requiring
  every factor of `f` to divide `x`. For monic squarefree `f`, `Polynomial.Factors.gcd_eq_self_iff`
  gives the same criterion for `gcd x f = f`.
* `Polynomial.map_natDegree_normalizedFactors_eq_singleton_iff`: those degrees form a singleton
  exactly when the polynomial is irreducible.
* `Polynomial.count_one_map_natDegree_normalizedFactors`: a nonzero squarefree polynomial has as
  many linear normalized factors as distinct roots.
* `Polynomial.sum_natDegree_toFinset_normalizedFactors`: the degrees of the distinct normalized
  factors of a squarefree polynomial add up to its degree.
* `Polynomial.card_normalizedFactors_le_natDegree`: a polynomial has at most as many normalized
  irreducible factors, counted with multiplicity, as its degree.
* `Polynomial.monic_squarefree_normalizedFactors_prod`: a product of distinct monic irreducible
  polynomials is monic and squarefree, and its normalized factors are those polynomials.
* `Polynomial.monic_squarefree_prod_of_subset_normalizedFactors`: the same for a duplicate-free
  multiset of normalized factors of a polynomial.
* `Polynomial.aroots_le_of_mem_normalizedFactors`: the roots of a normalized factor of `g`, in any
  domain over the base field, are roots of `g`.
* `Polynomial.aroots_eq_bind_normalizedFactors`: the roots of `g` in such a domain are the roots of
  its normalized factors.
* `Polynomial.filter_aroots_eq_count_normalizedFactors_nsmul_aroots`: the roots of `g` in an
  extension field at which a monic irreducible `p` vanishes are the roots of `p`, repeated with the
  multiplicity of `p` in the normalized factorization of `g`.
* `Polynomial.card_filter_aroots_eq_count_normalizedFactors_mul_natDegree`: their number, for `g`
  split over the extension.
* `Polynomial.Monic.eq_of_forall_card_filter_aroots_eq`: monic polynomials which split over an
  extension are equal if every monic irreducible polynomial vanishes at equally many of their
  roots there.
* `Polynomial.pairwise_isCoprime_map_primeFactors`: the images `q.map f` of distinct prime factors
  `q ∈ UniqueFactorizationMonoid.primeFactors P` under `f : K →+* S` are pairwise coprime in `S[X]`.
* `Polynomial.pairwiseDisjoint_aroots_primeFactors`,
  `Polynomial.aroots_eq_sum_primeFactors`: distinct prime factors have no common root, and the
  roots of a squarefree polynomial are the roots of its prime factors.
* `Polynomial.exists_forall_map_dvd_sub_primeFactors`: Chinese remainder theorem for the prime
  factors of `P` after base change along `f : K →+* S`.
* `Polynomial.aeval_eq_of_forall_map_dvd_sub_primeFactors`: two polynomials in `S[X]` congruent
  modulo `q.map f` for every `q ∈ UniqueFactorizationMonoid.primeFactors P` agree upon evaluation
  at any element of an `S`-algebra annihilated by `(UniqueFactorizationMonoid.radical P).map f`.
* `Polynomial.map_mem_primeFactors_map_iff`: a ring equivalence `σ : K ≃+* K'` preserves and
  reflects membership in `UniqueFactorizationMonoid.primeFactors`.
* `Polynomial.map_mem_primeFactors_iff_of_map_eq`, `Polynomial.primeFactorsPermOfMapEq_refl`,
  `Polynomial.primeFactorsPermOfMapEq_symm`, `Polynomial.primeFactorsPermOfMapEq_trans`,
  `Polynomial.coe_primeFactorsPermOfMapEq_pow`, and `Polynomial.primeFactorsPermOfMapEq_pow`:
  functoriality of the permutation of `UniqueFactorizationMonoid.primeFactors P` induced by
  automorphisms fixing `P`.
* `Polynomial.minimalPeriod_primeFactorsPermOfMapEq_eq_one_or_eq`: if `σ ^ p = 1` for a prime
  `p`, the permutation induced by `σ` has minimal period `1`, at a factor fixed by `σ`, or `p`.

## Provenance

Adapted, with the author's proofs, from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, commit `66889eada51a`),
`EllipticCurves/Mathlib/Basic.lean`, section `EtaleDecomposition`. The source is written against
Lean `v4.32.0`; this is a forward port. The section on the roots of the normalized irreducible
factors is not taken from that source.

The four criteria for coprimality, divisibility and gcd in `Polynomial.Factors` are adapted
from B. Braams, `lean-POLY`, `POLY/FactorizationAlgorithms/CantorZassenhaus.lean`.

The base-changed Chinese remainder theorem, radical evaluation agreement, and automorphism action
on `UniqueFactorizationMonoid.primeFactors` are adapted and generalized from
`New.exists_forall_map_dvd_sub`, `New.aeval_eq_of_forall_map_dvd_sub`, and
`New.smul_mem_primeFactors_of_smul_eq` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
`grh-lean` (<https://github.com/lsernau/grh-lean>, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

variable {K : Type*} [Field K] {f : K[X]}

/-- The distinct monic irreducible factors of `f`, as an index type.

This is *not* defined via `normalizedFactors` (which would require `DecidableEq K`); the
predicate is spelled in the order of `Polynomial.mem_normalizedFactors_iff`, which is therefore
the characterization of membership in `normalizedFactors f`. -/
abbrev Factors (f : K[X]) : Type _ := {p : K[X] // Irreducible p ∧ p.Monic ∧ p ∣ f}

namespace Factors

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.property.1

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.property.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.property.2.2

lemma ne_zero (p : f.Factors) : (p : K[X]) ≠ 0 := p.irreducible.ne_zero

lemma prime (p : f.Factors) : Prime (p : K[X]) := p.irreducible.prime

lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (Polynomial.mem_normalizedFactors_iff hf).mpr hp).injective

/-- For a nonzero squarefree polynomial, its normalized factors list its distinct monic
irreducible factors exactly once. -/
lemma normalizedFactors_eq_map_univ_val [Fintype f.Factors] [DecidableEq K]
    (hsq : Squarefree f) :
    normalizedFactors f = Finset.univ.val.map (Subtype.val : f.Factors → K[X]) := by
  have hf := hsq.ne_zero
  refine (Multiset.Nodup.ext
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).1 hsq)
    (Finset.univ.nodup.map Subtype.val_injective)).2 fun p => ?_
  rw [Polynomial.mem_normalizedFactors_iff hf, Multiset.mem_map]
  exact ⟨fun hp => ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩, fun ⟨q, _, hq⟩ => hq ▸ q.property⟩

/-- The zero polynomial has infinitely many distinct monic irreducible factors, since every monic
irreducible polynomial divides it. -/
instance infinite_zero : Infinite (0 : K[X]).Factors := by
  classical
  refine Infinite.of_not_fintype fun hfin : Fintype (0 : K[X]).Factors ↦ ?_
  -- Euclid's argument: `X` times the product of the factors, plus one, has a new factor.
  set S : Finset K[X] := (Finset.univ : Finset (0 : K[X]).Factors).image Subtype.val
  have hSm : ∀ q ∈ S, q.Monic := fun q hq ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hq
    exact Factors.monic q
  have hPdeg : 0 < (X * ∏ q ∈ S, q).natDegree := by
    rw [monic_X.natDegree_mul (monic_prod_of_monic _ _ hSm), natDegree_X]
    omega
  have hN := not_isUnit_of_natDegree_pos (X * ∏ q ∈ S, q + 1)
    (by rwa [natDegree_add_eq_left_of_natDegree_lt (by simpa using hPdeg)])
  obtain ⟨q, hqm, hqirr, hqdvd⟩ := exists_monic_irreducible_factor _ hN
  have hqS : q ∈ S := Finset.mem_image.mpr ⟨⟨q, hqirr, hqm, dvd_zero q⟩, Finset.mem_univ _, rfl⟩
  have h1 : q ∣ X * ∏ q ∈ S, q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) X
  exact hqirr.not_isUnit (isUnit_of_dvd_one ((dvd_add_right h1).mp hqdvd))

/-- A polynomial has finitely many distinct monic irreducible factors exactly when it is nonzero. -/
lemma finite_iff : Finite f.Factors ↔ f ≠ 0 :=
  ⟨fun h hf ↦ by
    subst hf
    exact _root_.not_finite (Factors (0 : K[X])), finite⟩

lemma nonempty (hu : ¬ IsUnit f) : Nonempty f.Factors :=
  let ⟨p, hmonic, hirr, hdvd⟩ := f.exists_monic_irreducible_factor hu
  ⟨⟨p, hirr, hmonic, hdvd⟩⟩

/-- A polynomial has at most one monic irreducible factor exactly when it is a unit times a power
of one irreducible polynomial. -/
lemma subsingleton_iff_exists_associated_pow :
    Subsingleton f.Factors ↔ ∃ q : K[X], Irreducible q ∧ ∃ n : ℕ, Associated (q ^ n) f := by
  classical
  by_cases hf : f = 0
  · -- Both sides fail: `0` has infinitely many factors and is not associated to a power of an
    -- irreducible polynomial.
    subst f
    exact iff_of_false (not_subsingleton _) fun ⟨q, hq, n, hq0⟩ ↦
      pow_ne_zero n hq.ne_zero (hq0.eq_zero_iff.mpr rfl)
  refine ⟨fun h ↦ ?_, fun ⟨q, hq, n, hqf⟩ ↦ ⟨fun a b ↦ Subtype.ext ?_⟩⟩
  · by_cases hu : IsUnit f
    · exact ⟨X, irreducible_X, 0, by rw [pow_zero]; exact (associated_one_iff_isUnit.mpr hu).symm⟩
    obtain ⟨q⟩ := nonempty hu
    refine ⟨q, q.irreducible, exists_associated_prime_pow_of_unique_normalized_factor
      (fun {m} hm ↦ ?_) hf⟩
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨m, (Polynomial.mem_normalizedFactors_iff hf).mp hm⟩ : f.Factors) q)
  · -- Every factor divides `q ^ n`, hence `q`, so all of them are associated to `q`.
    have key (r : f.Factors) : Associated (r : K[X]) q :=
      r.irreducible.associated_of_dvd hq (r.prime.dvd_of_dvd_pow (r.dvd.trans hqf.symm.dvd))
    exact eq_of_monic_of_associated a.monic b.monic ((key a).trans (key b).symm)

/-- The monic linear factors of `f` correspond to the roots of `f`. -/
noncomputable def linearEquivRoots :
    {p : f.Factors // (p : K[X]).natDegree = 1} ≃ {x : K // f.eval x = 0} where
  toFun p := ⟨-((p : f.Factors) : K[X]).coeff 0,
    eval_eq_zero_of_dvd_of_eval_eq_zero (p : f.Factors).dvd <| by
      conv_lhs => rw [(p : f.Factors).monic.eq_X_add_C p.property]
      simp⟩
  invFun x := ⟨⟨X - C (x : K), irreducible_X_sub_C _, monic_X_sub_C _,
    dvd_iff_isRoot.mpr x.property⟩, natDegree_X_sub_C _⟩
  left_inv p := Subtype.ext <| Subtype.ext <| by
    simpa using ((p : f.Factors).monic.eq_X_add_C p.property).symm
  right_inv x := Subtype.ext <| by simp

/-- `linearEquivRoots` sends a monic linear factor to the root it records, the negated constant
coefficient. -/
@[simp]
lemma linearEquivRoots_apply (p : {p : f.Factors // (p : K[X]).natDegree = 1}) :
    (linearEquivRoots p : K) = -((p : f.Factors) : K[X]).coeff 0 :=
  (rfl)

/-- `linearEquivRoots.symm` sends a root `x` to the monic linear factor `X - C x`. -/
@[simp]
lemma linearEquivRoots_symm_apply (x : {x : K // f.eval x = 0}) :
    ((linearEquivRoots.symm x : f.Factors) : K[X]) = X - C (x : K) :=
  (rfl)

/-- Distinct monic irreducible factors of `f` are coprime. -/
lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  TauCeti.Polynomial.isCoprime_of_monicIrreducible_ne (p := ⟨p.val, p.monic, p.irreducible⟩)
    (q := ⟨q.val, q.monic, q.irreducible⟩) fun h ↦ hne <| Subtype.ext <| Subtype.mk.inj h

/-- A nonzero squarefree polynomial is associated to the product of its distinct monic
irreducible factors. -/
lemma associated_prod [Fintype f.Factors] (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  rw [Finset.prod_eq_multiset_prod, ← normalizedFactors_eq_map_univ_val hsq]
  exact prod_normalizedFactors hsq.ne_zero

/-- The degrees of the distinct monic irreducible factors of `f` sum to at most the degree of
`f`. The `Fintype` instance forces `f ≠ 0`, by `finite_iff`. -/
lemma sum_natDegree_le [Fintype f.Factors] :
    ∑ p : f.Factors, (p : K[X]).natDegree ≤ f.natDegree := by
  rw [← natDegree_prod _ _ fun p _ ↦ p.ne_zero]
  exact natDegree_le_of_dvd
    (Fintype.prod_dvd_of_coprime (fun p q hpq ↦ isCoprime hpq) fun p ↦ p.dvd)
    (finite_iff.mp inferInstance)

/-- A prime factor of the image of `f` under a ring homomorphism to a commutative semiring
divides the image of one of the monic irreducible factors of `f`.

This lets computations after changing coefficients be indexed by the factors over the base
field, including when the target is a nonfield ring such as a product of fields. -/
lemma exists_dvd_map {L : Type*} [CommSemiring L] (σ : K →+* L) (hf : f ≠ 0) {q : L[X]}
    (hq : Prime q) (hdvd : q ∣ f.map σ) : ∃ p : f.Factors, q ∣ (p : K[X]).map σ := by
  classical
  have h1 : Associated ((normalizedFactors f).map (Polynomial.map σ)).prod (f.map σ) := by
    have h2 := (prod_normalizedFactors hf).map (mapRingHom σ)
    rwa [map_multiset_prod, coe_mapRingHom] at h2
  obtain ⟨g, hgmem, hgdvd⟩ := hq.exists_mem_multiset_dvd (hdvd.trans h1.symm.dvd)
  obtain ⟨p₀, hp₀, rfl⟩ := Multiset.mem_map.mp hgmem
  exact ⟨⟨p₀, (Polynomial.mem_normalizedFactors_iff hf).mp hp₀⟩, hgdvd⟩

/-! The following criteria are adapted from B. Braams, `lean-POLY`,
`POLY/FactorizationAlgorithms/CantorZassenhaus.lean`. -/

/-- A polynomial `x` is coprime to `f` exactly when no monic irreducible factor of `f` divides
`x`. -/
theorem isCoprime_iff_forall_not_dvd (x : K[X]) :
    IsCoprime x f ↔ ∀ p : f.Factors, ¬ (p : K[X]) ∣ x := by
  refine ⟨fun h p hp ↦ p.irreducible.not_isUnit (h.isUnit_of_dvd' hp p.dvd), fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨p, hi, hm, hx, hf⟩ := exists_monic_irreducible_dvd_of_not_isCoprime hn
  exact h ⟨p, hi, hm, hf⟩ hx

/-- The gcd of a polynomial `x` with `f` is `1` exactly when no monic irreducible factor of `f`
divides `x`. -/
theorem gcd_eq_one_iff [DecidableEq K] (x : K[X]) :
    gcd x f = 1 ↔ ∀ p : f.Factors, ¬ (p : K[X]) ∣ x := by
  rw [← normalize_gcd, normalize_eq_one, gcd_isUnit_iff, isCoprime_iff_forall_not_dvd]

/-- For `f` squarefree, `f` divides a polynomial `x` exactly when every monic irreducible factor of
`f` divides `x`. -/
theorem dvd_iff_forall_dvd (hsq : Squarefree f) (x : K[X]) :
    f ∣ x ↔ ∀ p : f.Factors, (p : K[X]) ∣ x := by
  refine ⟨fun h p ↦ p.dvd.trans h, fun h ↦ ?_⟩
  have := finite hsq.ne_zero
  let := Fintype.ofFinite f.Factors
  exact (associated_prod hsq).symm.dvd_iff_dvd_left.mpr
    (Finset.prod_dvd_of_coprime (fun p _ q _ hpq ↦ isCoprime hpq) fun p _ ↦ h p)

/-- For `f` monic and squarefree, the gcd of a polynomial `x` with `f` is `f` exactly when every
monic irreducible factor of `f` divides `x`. -/
theorem gcd_eq_self_iff [DecidableEq K] (hm : f.Monic) (hsq : Squarefree f) (x : K[X]) :
    gcd x f = f ↔ ∀ p : f.Factors, (p : K[X]) ∣ x := by
  rw [gcd_eq_right_iff _ _ hm.normalize_eq_self, dvd_iff_forall_dvd hsq]

end Factors

/-! ### Degrees of the normalized irreducible factors

`Polynomial.Factors` keeps `DecidableEq K` out of its statements by working with a subtype, at
the cost of forgetting multiplicities. The lemmas below are the counterparts for
`normalizedFactors`, which does record them.
-/

variable [DecidableEq K]

/-- The degrees of the normalized irreducible factors of a polynomial over a field form the
singleton `{g.natDegree}` exactly when the polynomial is irreducible. -/
@[simp]
lemma map_natDegree_normalizedFactors_eq_singleton_iff {g : K[X]} :
    (normalizedFactors g).map natDegree = {g.natDegree} ↔ Irreducible g := by
  refine ⟨fun h ↦ card_normalizedFactors_eq_one_iff.mp ?_, fun h ↦ ?_⟩
  · simpa using congrArg Multiset.card h
  · rw [normalizedFactors_irreducible h, Multiset.map_singleton, natDegree_normalize]

/-- For a nonzero squarefree polynomial over a field, the number of linear factors among its
normalized irreducible factors is the number of its distinct roots. Over a finite field this
bounds the number of linear factors by the number of elements of the field. -/
lemma count_one_map_natDegree_normalizedFactors {g : K[X]} (hsq : Squarefree g) :
    ((normalizedFactors g).map natDegree).count 1 = g.roots.toFinset.card := by
  have hg := hsq.ne_zero
  have := Factors.finite hg
  let _ : Fintype g.Factors := Fintype.ofFinite _
  -- Squarefreeness lists the normalized factors as the distinct factors `g.Factors`; the linear
  -- ones correspond to the roots through `Factors.linearEquivRoots`.
  have hlin : ((normalizedFactors g).map natDegree).count 1 =
      Nat.card {p : g.Factors // (p : K[X]).natDegree = 1} := by
    simp [Multiset.count_map, Factors.normalizedFactors_eq_map_univ_val hsq, eq_comm (a := 1),
      Fintype.card_subtype, Finset.card_def]
  rw [hlin, Nat.card_congr Factors.linearEquivRoots, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [hg])

/-- For a squarefree polynomial over a field, the degrees of its distinct normalized irreducible
factors add up to its degree. -/
lemma sum_natDegree_toFinset_normalizedFactors {g : K[X]} (hsq : Squarefree g) :
    ∑ p ∈ (normalizedFactors g).toFinset, p.natDegree = g.natDegree := by
  -- Squarefreeness means that no normalized factor is repeated.
  have hnodup : (normalizedFactors g).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq
  calc ∑ p ∈ (normalizedFactors g).toFinset, p.natDegree
      = ((normalizedFactors g).map natDegree).sum := by
        rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]
    _ = g.natDegree := sum_natDegree_normalizedFactors g

/-- A polynomial over a field has at most as many normalized irreducible factors, counted with
multiplicity, as its degree, since each of them has positive degree. -/
lemma card_normalizedFactors_le_natDegree (g : K[X]) :
    Multiset.card (normalizedFactors g) ≤ g.natDegree := by
  rw [← sum_natDegree_normalizedFactors g, ← Multiset.card_map natDegree]
  simpa using Multiset.card_nsmul_le_sum (s := (normalizedFactors g).map natDegree) (a := 1)
    fun n hn ↦ by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hn
      exact (irreducible_of_normalized_factor p hp).natDegree_pos

/-- If the characteristic is zero or exceeds the degree of `f`, each normalized factor of
`f` is separable and, in positive characteristic, its multiplicity is below the characteristic. -/
lemma separable_and_ringChar_eq_zero_or_count_lt_of_mem_normalizedFactors
    (hchar : ringChar K = 0 ∨ f.natDegree < ringChar K) :
    ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar K = 0 ∨ (normalizedFactors f).count p < ringChar K) := by
  intro p hp
  have hirr := irreducible_of_normalized_factor p hp
  rcases hchar with hc | hc
  · refine ⟨hirr.separable_of_not_dvd ?_, Or.inl hc⟩
    rw [hc, zero_dvd_iff]
    exact hirr.natDegree_pos.ne'
  · have hf : f ≠ 0 := by
      rintro rfl
      simp at hp
    have hdeg := natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hp) hf
    exact ⟨hirr.separable_of_not_dvd (Nat.not_dvd_of_pos_of_lt hirr.natDegree_pos
      (hdeg.trans_lt hc)), Or.inr ((Multiset.count_le_card p _).trans_lt
        ((card_normalizedFactors_le_natDegree f).trans_lt hc))⟩

/-- The product of a duplicate-free multiset of monic irreducible polynomials is monic and
squarefree, and its normalized factors are the multiset itself. -/
theorem monic_squarefree_normalizedFactors_prod {s : Multiset K[X]}
    (smonic : ∀ p ∈ s, p.Monic) (sirr : ∀ p ∈ s, Irreducible p) (snodup : s.Nodup) :
    s.prod.Monic ∧ Squarefree s.prod ∧ normalizedFactors s.prod = s := by
  have hfac : normalizedFactors s.prod = s := by
    rw [normalizedFactors_prod_eq s sirr]
    exact (Multiset.map_congr rfl fun p hp ↦ (smonic p hp).normalize_eq_self).trans s.map_id'
  refine ⟨by simpa using monic_multiset_prod_of_monic s id smonic, ?_, hfac⟩
  rw [squarefree_iff_nodup_normalizedFactors
    (Multiset.prod_ne_zero fun hp ↦ (sirr 0 hp).ne_zero rfl), hfac]
  exact snodup

/-- The product of a duplicate-free multiset of normalized factors of `f` is monic and squarefree,
and its normalized factors are the multiset itself. This is the specialization of
`Polynomial.monic_squarefree_normalizedFactors_prod` to normalized factors of a polynomial. -/
theorem monic_squarefree_prod_of_subset_normalizedFactors {s : Multiset K[X]}
    (hs : s ⊆ normalizedFactors f) (hnodup : s.Nodup) :
    s.prod.Monic ∧ Squarefree s.prod ∧ normalizedFactors s.prod = s :=
  monic_squarefree_normalizedFactors_prod
    (fun g hg ↦ normalize_normalized_factor g (Multiset.mem_of_subset hs hg) ▸
      monic_normalize (irreducible_of_normalized_factor g (Multiset.mem_of_subset hs hg)).ne_zero)
    (fun g hg ↦ irreducible_of_normalized_factor g (Multiset.mem_of_subset hs hg)) hnodup

/-! ### Roots of the normalized irreducible factors

In an extension field `L`, the roots of `g` at which a monic irreducible `p` vanishes
are the roots of `p`, repeated as often as `p` occurs among the normalized irreducible factors of
`g`: a root of a monic irreducible polynomial has it as its minimal polynomial, so it is a root of
no other monic irreducible factor. Counting these roots therefore recovers the factorization of a
polynomial which splits over `L`.
-/

section Roots

variable {L : Type*} [Field L] [Algebra K L] [DecidableEq L]

/-- The roots of a normalized irreducible factor `p` of `g`, in any domain over `K`, are roots of
`g`, with multiplicity. -/
theorem aroots_le_of_mem_normalizedFactors {S : Type*} [CommRing S] [IsDomain S] [Algebra K S]
    {g p : K[X]} (hp : p ∈ normalizedFactors g) : p.aroots S ≤ g.aroots S := by
  have hg : g ≠ 0 := by rintro rfl; simp at hp
  exact roots.le_of_dvd (map_ne_zero hg) (Polynomial.map_dvd _ (dvd_of_mem_normalizedFactors hp))

/-- The roots of `g`, counted with multiplicity in any domain over the base field, are the roots
of its normalized factors. -/
theorem aroots_eq_bind_normalizedFactors {S : Type*} [CommRing S] [IsDomain S] [Algebra K S]
    (g : K[X]) : g.aroots S = (normalizedFactors g).bind fun q ↦ q.aroots S := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  conv_lhs => rw [← leadingCoeff_mul_prod_normalizedFactors g]
  rw [aroots_C_mul _ (leadingCoeff_ne_zero.2 hg), aroots, Polynomial.map_multiset_prod,
    roots_multiset_prod, Multiset.bind_map]
  simp only [Multiset.mem_map, not_exists, not_and]
  exact fun q hq h ↦ ((Polynomial.mem_normalizedFactors_iff hg).1 hq).1.ne_zero
    ((Polynomial.map_eq_zero_iff (algebraMap K S).injective).1 h)

/-- The roots in `L` of `g`, counted with multiplicity, at which a monic irreducible `p` vanishes
are the roots of `p`, each repeated as often as `p` occurs in the normalized factorization of
`g`. -/
theorem filter_aroots_eq_count_normalizedFactors_nsmul_aroots (g : K[X]) {p : K[X]}
    (hp : Irreducible p) (hpm : p.Monic) :
    (g.aroots L).filter (fun a ↦ aeval a p = 0) = (normalizedFactors g).count p • p.aroots L := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hmem {q : K[X]} (hq : q ∈ normalizedFactors g) :=
    (Polynomial.mem_normalizedFactors_iff hg).1 hq
  -- At a root of a normalized factor `q`, the polynomial `p` vanishes exactly when `p = q`.
  have hfactor : ∀ q ∈ normalizedFactors g, (q.aroots L).filter (fun a ↦ aeval a p = 0) =
      if q = p then p.aroots L else 0 := fun q hq ↦ by
    obtain ⟨hqi, hqm, -⟩ := hmem hq
    split_ifs with h
    · exact h ▸ Multiset.filter_eq_self.2 fun a ha ↦ (mem_aroots.1 (h ▸ ha)).2
    · refine Multiset.filter_eq_nil.2 fun a ha hpa ↦ h ?_
      rw [minpoly.eq_of_irreducible_of_monic hqi (mem_aroots.1 ha).2 hqm,
        minpoly.eq_of_irreducible_of_monic hp hpa hpm]
  rw [aroots_eq_bind_normalizedFactors, Multiset.filter_bind, Multiset.bind_congr hfactor]
  induction normalizedFactors g using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    obtain rfl | h := eq_or_ne q p
    · simp [ih, succ_nsmul, add_comm]
    · simp [h, ih, Multiset.count_cons_of_ne h.symm]

/-- For a separable monic irreducible polynomial, its multiplicity in the normalized
factorization of `g` is the multiplicity of any of its roots in `g` after scalar extension. -/
theorem count_normalizedFactors_eq_count_aroots (g : K[X]) {p : K[X]}
    (hp : Irreducible p) (hpm : p.Monic) (hs : p.Separable) {x : L} (hx : aeval x p = 0) :
    (normalizedFactors g).count p = (g.aroots L).count x := by
  have hone : (p.aroots L).count x = 1 := Multiset.count_eq_one_of_mem
    (nodup_roots hs.map) (mem_aroots.mpr ⟨hp.ne_zero, hx⟩)
  have h := congrArg (Multiset.count x)
    (filter_aroots_eq_count_normalizedFactors_nsmul_aroots (L := L) g hp hpm)
  simpa only [Multiset.count_filter_of_pos (p := fun a : L ↦ aeval a p = 0) hx,
    Multiset.count_nsmul, hone, Nat.mul_one] using h.symm

/-- If `g` splits over `L`, the number of its roots in `L`, counted with multiplicity, at which a
monic irreducible `p` vanishes is the multiplicity of `p` in the normalized factorization of `g`
times the degree of `p`. -/
theorem card_filter_aroots_eq_count_normalizedFactors_mul_natDegree {g p : K[X]}
    (hs : (g.map (algebraMap K L)).Splits) (hp : Irreducible p) (hpm : p.Monic) :
    ((g.aroots L).filter fun a ↦ aeval a p = 0).card =
      (normalizedFactors g).count p * p.natDegree := by
  rw [filter_aroots_eq_count_normalizedFactors_nsmul_aroots g hp hpm, Multiset.card_nsmul]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  by_cases hpg : p ∈ normalizedFactors g
  · rw [aroots, ← (hs.of_dvd ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hg)
      (Polynomial.map_dvd _ (dvd_of_mem_normalizedFactors hpg))).natDegree_eq_card_roots,
      natDegree_map]
  · simp [Multiset.count_eq_zero.2 hpg]

omit [DecidableEq K] in
/-- Two monic polynomials which split over `L` are equal if every monic irreducible polynomial
vanishes at equally many of their roots in `L`, counted with multiplicity. -/
theorem Monic.eq_of_forall_card_filter_aroots_eq {g₁ g₂ : K[X]} (hg₁ : g₁.Monic)
    (hg₂ : g₂.Monic) (hs₁ : (g₁.map (algebraMap K L)).Splits)
    (hs₂ : (g₂.map (algebraMap K L)).Splits)
    (h : ∀ p : K[X], Irreducible p → p.Monic →
      ((g₁.aroots L).filter fun a ↦ aeval a p = 0).card =
        ((g₂.aroots L).filter fun a ↦ aeval a p = 0).card) :
    g₁ = g₂ := by
  classical
  have hfac : normalizedFactors g₁ = normalizedFactors g₂ := by
    ext p
    by_cases hp : Irreducible p ∧ p.Monic
    · have := h p hp.1 hp.2
      rw [card_filter_aroots_eq_count_normalizedFactors_mul_natDegree hs₁ hp.1 hp.2,
        card_filter_aroots_eq_count_normalizedFactors_mul_natDegree hs₂ hp.1 hp.2] at this
      exact Nat.eq_of_mul_eq_mul_right hp.1.natDegree_pos this
    · have hnot {g : K[X]} (hg : g ≠ 0) : p ∉ normalizedFactors g := fun hm ↦
        hp ⟨((Polynomial.mem_normalizedFactors_iff hg).1 hm).1,
          ((Polynomial.mem_normalizedFactors_iff hg).1 hm).2.1⟩
      rw [Multiset.count_eq_zero.2 (hnot hg₁.ne_zero), Multiset.count_eq_zero.2 (hnot hg₂.ne_zero)]
  have hprod {g : K[X]} (hg : g.Monic) : (normalizedFactors g).prod = g := by
    simpa [hg.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors g
  rw [← hprod hg₁, ← hprod hg₂, hfac]

end Roots

section PrimeFactors

variable {K S : Type*} [Field K] [DecidableEq K] [CommRing S]

/-- The images of distinct prime factors of `P : K[X]` under a ring homomorphism `f : K →+* S` are
pairwise coprime in `S[X]`. -/
theorem pairwise_isCoprime_map_primeFactors (f : K →+* S) (P : K[X]) :
    (primeFactors P : Set K[X]).Pairwise fun q q' ↦ IsCoprime (q.map f) (q'.map f) :=
  pairwise_primeFactors_isRelPrime.imp fun _ _ hrel ↦ hrel.isCoprime.map (mapRingHom f)

/-- **Chinese remainder theorem for polynomial prime factors after base change.** For any ring
homomorphism `f : K →+* S`, polynomial `P : K[X]`, and prescribed residues `x q : S[X]` at each
prime factor `q` of `P`, there exists `r : S[X]` congruent to `x q` modulo `q.map f` for all `q`. -/
theorem exists_forall_map_dvd_sub_primeFactors (f : K →+* S) (P : K[X])
    (x : primeFactors P → S[X]) :
    ∃ r : S[X], ∀ q : primeFactors P, q.val.map f ∣ r - x q := by
  have hcop : Pairwise fun q q' : primeFactors P ↦
      IsCoprime (Ideal.span {q.val.map f}) (Ideal.span {q'.val.map f}) := by
    intro q q' hne
    rw [Ideal.isCoprime_span_singleton_iff]
    exact pairwise_isCoprime_map_primeFactors f P q.property q'.property
      (Subtype.coe_injective.ne hne)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop x
  exact ⟨r, fun q ↦ Ideal.mem_span_singleton.mp (hr q)⟩

/-- Two polynomials `g, g' : S[X]` that are congruent modulo `q.map f` for every prime factor `q`
of `P : K[X]` have the same evaluation at any element `a` of an `S`-algebra annihilated by
`(radical P).map f`. -/
theorem aeval_eq_of_forall_map_dvd_sub_primeFactors {A : Type*} [Ring A] [Algebra S A]
    (f : K →+* S) {P : K[X]} {a : A} (ha : aeval a ((radical P).map f) = 0) {g g' : S[X]}
    (hg : ∀ q ∈ primeFactors P, q.map f ∣ g - g') : aeval a g = aeval a g' := by
  have hdvd : (radical P).map f ∣ g - g' := by
    rw [UniqueFactorizationMonoid.radical, Polynomial.map_prod]
    exact Finset.prod_dvd_of_coprime (pairwise_isCoprime_map_primeFactors f P) hg
  have hzero : aeval a (g - g') = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd ha
  rwa [map_sub, sub_eq_zero] at hzero

section Domain

variable [IsDomain S] [Algebra K S]

/-- Distinct prime factors of `P` have no common root in a domain over the base field. -/
theorem pairwiseDisjoint_aroots_primeFactors (P : K[X]) :
    (primeFactors P : Set K[X]).PairwiseDisjoint fun q ↦ q.aroots S := by
  intro p hp q hq hpq
  refine Multiset.disjoint_left.mpr fun {a} hap haq ↦ ?_
  obtain ⟨u, v, h⟩ := pairwise_isCoprime_map_primeFactors (algebraMap K S) P hp hq hpq
  have := congrArg (eval a) h
  simp [(mem_aroots.mp hap).2, (mem_aroots.mp haq).2] at this

/-- The roots of a squarefree polynomial `P`, counted with multiplicity in a domain over the base
field, are the roots of its distinct prime factors. By
`Polynomial.pairwiseDisjoint_aroots_primeFactors` the summands have no common elements. -/
theorem aroots_eq_sum_primeFactors {P : K[X]} (hP : Squarefree P) :
    P.aroots S = ∑ q ∈ primeFactors P, q.aroots S := by
  rw [aroots_eq_bind_normalizedFactors, ← primeFactors_val_eq_normalizedFactors hP.isRadical,
    Finset.sum_eq_multiset_sum]
  simp [Multiset.bind, Multiset.join]

end Domain

end PrimeFactors

section PrimeFactorsEquiv

variable {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']

/-- A ring equivalence `σ : K ≃+* K'` preserves and reflects membership in `primeFactors`. -/
@[simp]
theorem map_mem_primeFactors_map_iff (σ : K ≃+* K') {P q : K[X]} :
    q.map (σ : K →+* K') ∈ primeFactors (P.map (σ : K →+* K')) ↔ q ∈ primeFactors P := by
  have he : ∀ x : K[X], normalize (mapEquiv σ x) = mapEquiv σ (normalize x) :=
    fun x ↦ (Polynomial.map_normalize (f := (σ : K →+* K')) x).symm
  have he' : ∀ x : K'[X], normalize (mapEquiv σ.symm x) = mapEquiv σ.symm (normalize x) :=
    fun x ↦ (Polynomial.map_normalize (f := (σ.symm : K' →+* K)) x).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (q.map (σ : K →+* K')).map (σ.symm : K' →+* K) ∈
        primeFactors ((P.map (σ : K →+* K')).map (σ.symm : K' →+* K)) := by
      rw [mem_primeFactors, ← mapEquiv_apply, ← mapEquiv_apply]
      exact (normalizedFactorsEquiv he' (P.map (σ : K →+* K'))
        ⟨q.map (σ : K →+* K'), mem_primeFactors.mp h⟩).property
    rwa [Polynomial.map_map, Polynomial.map_map, RingEquiv.symm_comp, Polynomial.map_id,
      Polynomial.map_id] at h'
  · rw [mem_primeFactors, ← mapEquiv_apply, ← mapEquiv_apply]
    exact (normalizedFactorsEquiv he P ⟨q, mem_primeFactors.mp h⟩).property

end PrimeFactorsEquiv

section PrimeFactorsAut

variable {K : Type*} [Field K] [DecidableEq K]

/-- An automorphism `σ : K ≃+* K` fixing `P : K[X]` preserves and reflects membership in
`primeFactors P`. -/
theorem map_mem_primeFactors_iff_of_map_eq {σ : K ≃+* K} {P q : K[X]}
    (hP : P.map (σ : K →+* K) = P) :
    q.map (σ : K →+* K) ∈ primeFactors P ↔ q ∈ primeFactors P := by
  nth_rw 1 [← hP]
  exact map_mem_primeFactors_map_iff σ

/-- The permutation of `primeFactors P` induced by an automorphism `σ : K ≃+* K` fixing `P`. -/
noncomputable def primeFactorsPermOfMapEq (σ : K ≃+* K) {P : K[X]}
    (hP : P.map (σ : K →+* K) = P) : Equiv.Perm (primeFactors P) :=
  Equiv.subtypeEquiv (mapEquiv σ).toEquiv fun _ ↦ (map_mem_primeFactors_iff_of_map_eq hP).symm

@[simp]
theorem coe_primeFactorsPermOfMapEq (σ : K ≃+* K) {P : K[X]} (hP : P.map (σ : K →+* K) = P)
    (q : primeFactors P) : (primeFactorsPermOfMapEq σ hP q).val = q.val.map (σ : K →+* K) := by
  rfl

@[simp]
theorem coe_primeFactorsPermOfMapEq_symm (σ : K ≃+* K) {P : K[X]} (hP : P.map (σ : K →+* K) = P)
    (q : primeFactors P) :
    ((primeFactorsPermOfMapEq σ hP).symm q).val = q.val.map (σ.symm : K →+* K) := by
  rfl

@[simp]
theorem primeFactorsPermOfMapEq_refl {P : K[X]}
    (hP : P.map (RingEquiv.refl K : K →+* K) = P) :
    primeFactorsPermOfMapEq (RingEquiv.refl K) hP = 1 := by
  ext q
  simp

theorem primeFactorsPermOfMapEq_symm (σ : K ≃+* K) {P : K[X]}
    (hP : P.map (σ : K →+* K) = P) (hP' : P.map (σ.symm : K →+* K) = P) :
    primeFactorsPermOfMapEq σ.symm hP' = (primeFactorsPermOfMapEq σ hP)⁻¹ := by
  ext q
  rw [Equiv.Perm.inv_def, coe_primeFactorsPermOfMapEq, coe_primeFactorsPermOfMapEq_symm]

theorem primeFactorsPermOfMapEq_trans (σ τ : K ≃+* K) {P : K[X]}
    (hσ : P.map (σ : K →+* K) = P) (hτ : P.map (τ : K →+* K) = P)
    (hστ : P.map (σ.trans τ : K →+* K) = P) :
    primeFactorsPermOfMapEq (σ.trans τ) hστ =
      primeFactorsPermOfMapEq τ hτ * primeFactorsPermOfMapEq σ hσ := by
  ext q
  simp [Polynomial.map_map]

@[simp]
theorem coe_primeFactorsPermOfMapEq_pow (σ : K ≃+* K) {P : K[X]}
    (hP : P.map (σ : K →+* K) = P) (n : ℕ) (q : primeFactors P) :
    (((primeFactorsPermOfMapEq σ hP) ^ n) q).val =
      q.val.map ((σ ^ n : K ≃+* K) : K →+* K) := by
  induction n with
  | zero => simp [RingAut.one_eq_refl]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_primeFactorsPermOfMapEq, ih, Polynomial.map_map]
    congr 1
    ext x
    simp [pow_succ']

theorem primeFactorsPermOfMapEq_pow (σ : K ≃+* K) {P : K[X]}
    (hP : P.map (σ : K →+* K) = P) (n : ℕ)
    (hPn : P.map ((σ ^ n : K ≃+* K) : K →+* K) = P) :
    primeFactorsPermOfMapEq (σ ^ n) hPn = (primeFactorsPermOfMapEq σ hP) ^ n := by
  ext q
  simp

/-- An automorphism `σ` with `σ ^ p = 1` for a prime `p` that fixes `P` permutes the prime factors
of `P` with minimal period `1`, at a factor fixed by `σ`, or `p`. -/
theorem minimalPeriod_primeFactorsPermOfMapEq_eq_one_or_eq {σ : K ≃+* K} {p : ℕ}
    (hp : p.Prime) (hσp : σ ^ p = 1) {P : K[X]} (hP : P.map (σ : K →+* K) = P)
    (q : primeFactors P) :
    q.val.map (σ : K →+* K) = q.val ∧
        Function.minimalPeriod (primeFactorsPermOfMapEq σ hP) q = 1 ∨
      Function.minimalPeriod (primeFactorsPermOfMapEq σ hP) q = p := by
  have hper : Function.IsPeriodicPt (primeFactorsPermOfMapEq σ hP) p q := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow]
    apply Subtype.ext
    rw [coe_primeFactorsPermOfMapEq_pow, hσp, RingAut.one_eq_refl]
    simp
  rcases hp.eq_one_or_self_of_dvd _ hper.minimalPeriod_dvd with h | h
  · refine .inl ⟨?_, h⟩
    simpa using congrArg Subtype.val (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  · exact .inr h

end PrimeFactorsAut

end Polynomial

end
