/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Irreducible factors of standard étale algebras

Let `S = (R[X]/f)[1/g]` be a standard étale algebra. A polynomial over `R` vanishes in `S` exactly
when `f` divides its product with a power of `g`. When `R[X]` is factorial, `S` is therefore a
domain only if some irreducible factor `p` of `f` is divisible by `f` up to a power of `g`;
conversely, such a prime factor makes `S` a ring without zero divisors. Both conditions are finitely
many polynomial identities, so they can be moved between base rings.

For a standard étale algebra over a polynomial ring `A[X_σ]`, extension of the coefficients along
`A → k` gives the standard étale algebra over `k[X_σ]` with the same equations.

## Main results

* `StandardEtalePresentation.aeval_x_eq_zero_iff`: the polynomials that vanish in `S`.
* `StandardEtalePresentation.exists_irreducible_dvd` and
  `StandardEtalePresentation.noZeroDivisors_of_prime`: integrality in terms of a factor of `f`.
* `StandardEtalePresentation.exists_tensorProduct`: extension of coefficients of a standard étale
  algebra over a polynomial ring.
-/

public section

open TensorProduct Polynomial

section Pushout

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- If `T` is the base change of an `A[X_σ]`-algebra `E` along `A → k`, then it is also its base
change along `A[X_σ] → k[X_σ]`. -/
private theorem MvPolynomial.isPushout_of_isPushout (A k : Type*) {σ E T : Type*} [CommRing A]
    [CommRing E] [CommRing k] [CommRing T] [Algebra A E] [Algebra A k] [Algebra A T]
    [Algebra k T] [Algebra E T]
    [IsScalarTower A k T] [IsScalarTower A E T] [Algebra.IsPushout A k E T]
    [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower k (MvPolynomial σ k) T]
    [Algebra (MvPolynomial σ A) T] [IsScalarTower (MvPolynomial σ A) E T]
    [IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) T] :
    Algebra.IsPushout (MvPolynomial σ A) (MvPolynomial σ k) E T := by
  have hp : Algebra.IsPushout A E k T := .symm inferInstance
  have : IsScalarTower A (MvPolynomial σ k) T := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A k T, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) T,
      ← IsScalarTower.algebraMap_apply A k (MvPolynomial σ k)]
  have h := (Algebra.IsPushout.comp_iff A (MvPolynomial σ A) k (MvPolynomial σ k) (T := E)
    (T' := T)).mp hp
  exact h.symm

/-- Two compatible coefficient structures and agreement on the variables give a scalar tower
`A[X_σ] → k[X_σ] → T`. -/
private theorem MvPolynomial.isScalarTower_of_algebraMap_X {A k σ E T : Type*} [CommRing A]
    [CommRing E] [CommRing k] [CommRing T] [Algebra A E] [Algebra A k] [Algebra A T]
    [Algebra k T] [Algebra E T]
    [IsScalarTower A k T] [IsScalarTower A E T]
    [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower k (MvPolynomial σ k) T]
    [Algebra (MvPolynomial σ A) T] [IsScalarTower (MvPolynomial σ A) E T]
    (h : ∀ i, algebraMap (MvPolynomial σ k) T (.X i) =
      algebraMap E T (algebraMap (MvPolynomial σ A) E (.X i))) :
    IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) T := .of_algebraMap_eq' <| by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · have h₂ : algebraMap (MvPolynomial σ A) (MvPolynomial σ k) (.C a) = .C (algebraMap A k a) :=
      MvPolynomial.map_C _ _
    rw [RingHom.comp_apply, h₂, IsScalarTower.algebraMap_apply (MvPolynomial σ A) E T,
      ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply A _ E, ← IsScalarTower.algebraMap_apply A E T,
      ← IsScalarTower.algebraMap_apply k (MvPolynomial σ k) T,
      ← IsScalarTower.algebraMap_apply A k T]
  · have h₂ : algebraMap (MvPolynomial σ A) (MvPolynomial σ k) (.X i) = .X i :=
      MvPolynomial.map_X _ _
    rw [RingHom.comp_apply, h₂, h, IsScalarTower.algebraMap_apply (MvPolynomial σ A) E T]

end Pushout

namespace StandardEtalePresentation

section Factor

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (P : StandardEtalePresentation R S)

/-- A polynomial vanishes at the generator of a standard étale algebra `(R[X]/f)[1/g]` exactly when
`f` divides its product with a power of `g`. -/
theorem aeval_x_eq_zero_iff {h : R[X]} : aeval P.x h = 0 ↔ ∃ m : ℕ, P.f ∣ h * P.g ^ m := by
  refine ⟨fun hh ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · let φ := (P.equivRing.trans P.P.equivAwayAdjoinRoot).toAlgHom
    have hx : φ P.x = algebraMap (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g))
        (AdjoinRoot.root P.f) := by
      have hφ : φ P.x = P.P.equivAwayAdjoinRoot P.X := by simp [φ]
      rw [hφ, StandardEtalePair.equivAwayAdjoinRoot, AlgEquiv.ofAlgHom_apply]
      exact P.P.lift_X _ _
    have h0 : algebraMap (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g))
        (AdjoinRoot.mk P.f h) = 0 := by
      rw [← AdjoinRoot.aeval_eq h, ← aeval_algebraMap_apply, ← hx, aeval_algHom_apply, hh, map_zero]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
      (.powers (AdjoinRoot.mk P.f P.g)) _ _).mp h0
    refine ⟨m, AdjoinRoot.mk_eq_zero.mp ?_⟩
    rw [mul_comm, map_mul, map_pow]
    exact hm
  · have := map_dvd (aeval P.x) hm
    rw [P.hasMap.1, zero_dvd_iff, map_mul, map_pow] at this
    exact (P.hasMap.2.pow m).mul_left_eq_zero.mp this

/-- If a standard étale algebra `(R[X]/f)[1/g]` over a factorial ring is a domain, then `f` has an
irreducible factor that is divisible by `f` up to a power of `g`. -/
theorem exists_irreducible_dvd [IsDomain R] [UniqueFactorizationMonoid R[X]] [IsDomain S] :
    ∃ p : R[X], Irreducible p ∧ p ∣ P.f ∧ ∃ m : ℕ, P.f ∣ p * P.g ^ m := by
  obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors P.f P.monic_f.ne_zero
  have h0 : aeval P.x s.prod = 0 := by
    have := P.hasMap.1
    rw [← hu, map_mul] at this
    exact (u.isUnit.map (aeval P.x)).mul_left_eq_zero.mp this
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨p, hp, hp0⟩ := h0
  exact ⟨p, (hs p hp).irreducible, (Multiset.dvd_prod hp).trans ⟨u, hu.symm⟩,
    P.aeval_x_eq_zero_iff.mp hp0⟩

/-- If `f` has a prime factor that is divisible by `f` up to a power of `g`, then the standard étale
algebra `(R[X]/f)[1/g]` has no zero divisors. -/
theorem noZeroDivisors_of_prime {p : R[X]} (hp : Prime p) (hpf : p ∣ P.f) {m : ℕ}
    (hm : P.f ∣ p * P.g ^ m) : NoZeroDivisors S := by
  -- The polynomials vanishing at the generator are exactly the multiples of `p`.
  have h0 {q : R[X]} (hq : p ∣ q) : aeval P.x q = 0 := by
    have := map_dvd (aeval P.x) hq
    rwa [P.aeval_x_eq_zero_iff.mpr ⟨m, hm⟩, zero_dvd_iff] at this
  have hu {x : S} {n : ℕ} (hx : x * aeval P.x P.g ^ n = 0) : x = 0 :=
    (P.hasMap.2.pow n).mul_left_eq_zero.mp hx
  refine ⟨fun {x y} hxy ↦ ?_⟩
  obtain ⟨q, n, hq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x x
  obtain ⟨r, l, hr⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x y
  obtain ⟨i, hi⟩ := P.aeval_x_eq_zero_iff.mp (show aeval P.x (q * r) = 0 by
    rw [map_mul, ← hq, ← hr]; linear_combination (aeval P.x P.g ^ n * aeval P.x P.g ^ l) * hxy)
  rcases hp.dvd_or_dvd (hpf.trans hi) with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · exact .inl (hu (hq.trans (h0 h)))
    · exact .inr (hu (hr.trans (h0 h)))
  · have hg := P.hasMap.2
    rw [h0 (hp.dvd_of_dvd_pow h)] at hg
    exact .inl (hg.mul_left_eq_zero.mp (mul_zero x))

end Factor

section TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial Algebra.TensorProduct.rightAlgebra

private theorem exists_of_isPushout {A k σ E T : Type*} [CommRing A] [CommRing E]
    [CommRing k] [CommRing T] [Algebra A E] [Algebra A k] [Algebra A T] [Algebra k T] [Algebra E T]
    [IsScalarTower A k T] [IsScalarTower A E T] [Algebra.IsPushout A k E T]
    [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower k (MvPolynomial σ k) T]
    [Algebra (MvPolynomial σ A) T] [IsScalarTower (MvPolynomial σ A) E T]
    [IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) T]
    (P : StandardEtalePresentation (MvPolynomial σ A) E) :
    ∃ Q : StandardEtalePresentation (MvPolynomial σ k) T,
      Q.f = P.f.map (MvPolynomial.map (algebraMap A k)) ∧
      Q.g = P.g.map (MvPolynomial.map (algebraMap A k)) := by
  have := MvPolynomial.isPushout_of_isPushout A k (σ := σ) (E := E) (T := T)
  exact ⟨(P.baseChange (T := MvPolynomial σ k)).mapEquiv
    (Algebra.IsPushout.equiv (MvPolynomial σ A) (MvPolynomial σ k) E T), rfl, rfl⟩

/-- **Standard étale algebras over a polynomial ring, after extension of the coefficients.** If `E`
is the standard étale algebra `(A[X_σ][Y]/f)[1/g]`, then `k ⊗[A] E` is the standard étale algebra
`(k[X_σ][Y]/f)[1/g]`. -/
theorem exists_tensorProduct {A σ E : Type*} [CommRing A] [CommRing E]
    [Algebra A E] [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    (P : StandardEtalePresentation (MvPolynomial σ A) E) (k : Type*) [CommRing k] [Algebra A k] :
    ∃ (_ : Algebra (MvPolynomial σ k) (k ⊗[A] E))
      (Q : StandardEtalePresentation (MvPolynomial σ k) (k ⊗[A] E)),
      Q.f = P.f.map (MvPolynomial.map (algebraMap A k)) ∧
      Q.g = P.g.map (MvPolynomial.map (algebraMap A k)) := by
  let ψ : MvPolynomial σ k →ₐ[k] k ⊗[A] E :=
    MvPolynomial.aeval fun i ↦ 1 ⊗ₜ[A] algebraMap (MvPolynomial σ A) E (.X i)
  let : Algebra (MvPolynomial σ k) (k ⊗[A] E) := ψ.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) (k ⊗[A] E) :=
    .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let : Algebra (MvPolynomial σ A) (k ⊗[A] E) :=
    Algebra.compHom _ (algebraMap (MvPolynomial σ A) E)
  have : IsScalarTower (MvPolynomial σ A) E (k ⊗[A] E) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) (k ⊗[A] E) :=
    MvPolynomial.isScalarTower_of_algebraMap_X (E := E) fun i ↦ MvPolynomial.aeval_X _ i
  exact ⟨inferInstance, P.exists_of_isPushout⟩

end TensorProduct

end StandardEtalePresentation
