/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Chinese remainder theorem and automorphism action on polynomial prime factors

Let `K` be a field and `P : K[X]`. The distinct monic irreducible factors of `P` form the finite
set `UniqueFactorizationMonoid.primeFactors P`. Since `K[X]` is a principal ideal domain, distinct
elements of `primeFactors P` are coprime, and this coprimality is preserved under any ring
homomorphism `f : K →+* S` into a commutative ring `S`.

## Main results

* `TauCeti.pairwise_isCoprime_map_primeFactors`: the images `q.map f` of distinct prime factors
  `q ∈ UniqueFactorizationMonoid.primeFactors P` are pairwise coprime in `S[X]`.
* `TauCeti.exists_forall_map_dvd_sub_primeFactors`: Chinese remainder theorem for the prime
  factors of `P` after base change along `f : K →+* S`.
* `TauCeti.aeval_eq_of_forall_map_dvd_sub_primeFactors`: two polynomials in `S[X]` congruent
  modulo `q.map f` for every `q ∈ UniqueFactorizationMonoid.primeFactors P` agree upon evaluation
  at any element of an `S`-algebra annihilated by `(UniqueFactorizationMonoid.radical P).map f`.
* `TauCeti.map_mem_primeFactors_map_iff`: a ring equivalence `σ : K ≃+* K'` preserves and
  reflects membership in `UniqueFactorizationMonoid.primeFactors`.
* `TauCeti.map_mem_primeFactors_iff_of_map_eq`, `TauCeti.primeFactorsPermOfMapEq`,
  `TauCeti.coe_primeFactorsPermOfMapEq`, and `TauCeti.coe_primeFactorsPermOfMapEq_symm`: an
  automorphism `σ : K ≃+* K` fixing `P` permutes `UniqueFactorizationMonoid.primeFactors P`.

## Provenance

Adapted and generalized from `New.exists_forall_map_dvd_sub`, `New.aeval_eq_of_forall_map_dvd_sub`,
and `New.smul_mem_primeFactors_of_smul_eq` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
`grh-lean` (<https://github.com/lsernau/grh-lean>, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace TauCeti

section BaseChange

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

end BaseChange

section RingEquiv

variable {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']

/-- A ring equivalence `σ : K ≃+* K'` preserves and reflects membership in `primeFactors`. -/
theorem map_mem_primeFactors_map_iff (σ : K ≃+* K') {P q : K[X]} :
    q.map σ.toRingHom ∈ primeFactors (P.map σ.toRingHom) ↔ q ∈ primeFactors P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hPσ : P.map σ.toRingHom ≠ 0 :=
    fun h ↦ hP (Polynomial.map_injective _ σ.injective (h.trans (Polynomial.map_zero _).symm))
  rw [mem_primeFactors, Polynomial.mem_normalizedFactors_iff hPσ,
    mem_primeFactors, Polynomial.mem_normalizedFactors_iff hP]
  have h_irred : Irreducible (q.map σ.toRingHom) ↔ Irreducible q :=
    ⟨fun h ↦ by simpa [Polynomial.map_map] using h.map (mapEquiv σ.symm).toMulEquiv,
      fun h ↦ h.map (mapEquiv σ).toMulEquiv⟩
  have h_monic : (q.map σ.toRingHom).Monic ↔ q.Monic :=
    ⟨fun h ↦ by simpa [Polynomial.map_map] using h.map σ.symm.toRingHom,
      fun h ↦ h.map σ.toRingHom⟩
  have h_dvd : q.map σ.toRingHom ∣ P.map σ.toRingHom ↔ q ∣ P :=
    ⟨fun h ↦ by simpa [Polynomial.map_map] using Polynomial.map_dvd σ.symm.toRingHom h,
      Polynomial.map_dvd σ.toRingHom⟩
  exact and_congr h_irred (and_congr h_monic h_dvd)

end RingEquiv

section Aut

variable {K : Type*} [Field K] [DecidableEq K]

/-- An automorphism `σ : K ≃+* K` fixing `P : K[X]` preserves and reflects membership in
`primeFactors P`. -/
theorem map_mem_primeFactors_iff_of_map_eq {σ : K ≃+* K} {P q : K[X]}
    (hP : P.map σ.toRingHom = P) :
    q.map σ.toRingHom ∈ primeFactors P ↔ q ∈ primeFactors P := by
  nth_rw 1 [← hP]
  exact map_mem_primeFactors_map_iff σ

/-- The permutation of `primeFactors P` induced by an automorphism `σ : K ≃+* K` fixing `P`. -/
noncomputable def primeFactorsPermOfMapEq (σ : K ≃+* K) {P : K[X]}
    (hP : P.map σ.toRingHom = P) : Equiv.Perm (primeFactors P) where
  toFun q := ⟨q.val.map σ.toRingHom, (map_mem_primeFactors_iff_of_map_eq hP).mpr q.property⟩
  invFun q :=
    ⟨q.val.map σ.symm.toRingHom, (map_mem_primeFactors_iff_of_map_eq (σ := σ.symm) <| by
      conv_lhs => rw [← hP]
      simp [Polynomial.map_map]).mpr q.property⟩
  left_inv q := Subtype.ext <| by
    simp [Polynomial.map_map]
  right_inv q := Subtype.ext <| by
    simp [Polynomial.map_map]

@[simp]
theorem coe_primeFactorsPermOfMapEq (σ : K ≃+* K) {P : K[X]} (hP : P.map σ.toRingHom = P)
    (q : primeFactors P) : (primeFactorsPermOfMapEq σ hP q).val = q.val.map σ.toRingHom := by
  rfl

@[simp]
theorem coe_primeFactorsPermOfMapEq_symm (σ : K ≃+* K) {P : K[X]} (hP : P.map σ.toRingHom = P)
    (q : primeFactors P) :
    ((primeFactorsPermOfMapEq σ hP).symm q).val = q.val.map σ.symm.toRingHom := by
  rfl

end Aut

end TauCeti
