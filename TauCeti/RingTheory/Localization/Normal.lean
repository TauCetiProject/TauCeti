/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Localization.TensorProduct

/-!
# Normal rings under isomorphisms and localization

A ring `R` is *normal* when its localization at every prime is an integrally closed domain
(Stacks, Definition 10.37.11 (00GV)); this is the condition
`∀ p [p.IsPrime], IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)`,
which `TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization` identifies with the
normality of `Spec R`. This file shows that integrally closed domains are normal and that
normality is preserved by localization and by ring isomorphisms, and by localizing the first factor
of a tensor product. No Noetherian hypothesis is made.

## Main results

* `Localization.AtPrime.isIntegrallyClosed`: the localization of an integrally closed domain at a
  prime is integrally closed.
* `IsLocalization.forall_isDomain_and_isIntegrallyClosed`: a localization of a normal ring is
  normal (Stacks, Lemma 10.37.13 (037C)).
* `IsIntegrallyClosed.of_localizationAway_of_forall_dvd`: a domain is integrally closed if it is so
  after inverting `x` and after inverting `y`, where `x ≠ 0` and `y` is a nonzerodivisor modulo `x`.
* `RingEquiv.forall_isDomain_and_isIntegrallyClosed`: normality is invariant under ring
  isomorphisms.
* `TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed`: an integrally closed
  domain is a normal ring.
* `TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization`: if `C` is a
  localization of the `k`-algebra `A` and `A ⊗[k] B` is a normal ring, then so is `C ⊗[k] B`.

## References

* [Stacks Project, Definition 10.37.11](https://stacks.math.columbia.edu/tag/00GV) and
  [Lemma 10.37.13](https://stacks.math.columbia.edu/tag/037C).
-/

public section

/-- **Localizations at primes of an integrally closed domain are integrally closed.** -/
instance Localization.AtPrime.isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime p) :=
  isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors

/-- **A localization of a normal ring is normal.** If every localization of `R` at a prime is an
integrally closed domain, then so is every localization at a prime of a localization `S` of `R`:
it is a localization of `R` at a prime. Stacks, Lemma 10.37.13 (037C). -/
@[stacks 037C]
theorem IsLocalization.forall_isDomain_and_isIntegrallyClosed {R : Type*} [CommRing R]
    (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime q) q
  let e : Localization.AtPrime (q.under R) ≃+* Localization.AtPrime q :=
    (IsLocalization.algEquiv (q.under R).primeCompl _ (Localization.AtPrime q)).toRingEquiv
  obtain ⟨_, _⟩ := hR (q.under R)
  exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

/-- If inverting `x` in a domain `R` gives an integrally closed ring, an element of the fraction
field integral over `R` has a power of `x` as a denominator. -/
private theorem IsLocalization.Away.exists_pow_mul_eq_algebraMap_of_isIntegral {R S K : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [IsIntegrallyClosed S] [Field K]
    [Algebra R K] [IsFractionRing R K] {x : R} (hx : x ≠ 0) [IsLocalization.Away x S] {f : K}
    (hf : IsIntegral R f) : ∃ (n : ℕ) (c : R), algebraMap R K x ^ n * f = algebraMap R K c := by
  have hle : Submonoid.powers x ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hx
  let := localizationAlgebraOfSubmonoidLe S K _ _ hle
  have := localization_isScalarTower_of_submonoid_le S K _ _ hle
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers x) S K
  obtain ⟨g, rfl⟩ := (isIntegrallyClosed_iff K).mp ‹_› (hf.tower_top (A := S))
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj x g
  refine ⟨n, c, ?_⟩
  rw [IsScalarTower.algebraMap_apply R S K, ← map_pow, ← map_mul, mul_comm, hc,
    ← IsScalarTower.algebraMap_apply]

/-- **Normality from two localizations.** Let `x ≠ 0` and `y` be elements of a domain `R` such that
`y` is a nonzerodivisor modulo `x`. If the localizations of `R` away from `x` and away from `y` are
integrally closed, then so is `R`: it is their intersection in the fraction field. -/
theorem IsIntegrallyClosed.of_localizationAway_of_forall_dvd {R S T : Type*} [CommRing R]
    [IsDomain R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T] {x y : R} (hx : x ≠ 0)
    (hxy : ∀ c, x ∣ y * c → x ∣ c) [IsLocalization.Away x S] [IsLocalization.Away y T]
    [IsIntegrallyClosed S] [IsIntegrallyClosed T] : IsIntegrallyClosed R := by
  let K := FractionRing R
  have hxK : algebraMap R K x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx
  have hpow (n : ℕ) : ∀ c, x ∣ y ^ n * c → x ∣ c := by
    induction n with
    | zero => simp
    | succ n ih => exact fun c h ↦ ih c (hxy _ (by rwa [pow_succ', mul_assoc] at h))
  -- a power of `x` dividing `y ^ n * c` divides `c`, one factor at a time
  have hdvd (m n : ℕ) : ∀ c, x ^ m ∣ y ^ n * c → x ^ m ∣ c := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro c h
      obtain ⟨d, rfl⟩ := ih c ((pow_dvd_pow x m.le_succ).trans h)
      rw [pow_succ, mul_left_comm, mul_dvd_mul_iff_left (pow_ne_zero m hx)] at h
      exact pow_succ x m ▸ mul_dvd_mul_left _ (hpow n d h)
  refine (isIntegrallyClosed_iff K).mpr fun {f} hf ↦ ?_
  obtain ⟨m, c, hc⟩ := IsLocalization.Away.exists_pow_mul_eq_algebraMap_of_isIntegral (S := S) hx hf
  obtain ⟨n, d, hd⟩ : ∃ (n : ℕ) (d : R), algebraMap R K y ^ n * f = algebraMap R K d := by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨1, 0, by simp⟩
    · exact IsLocalization.Away.exists_pow_mul_eq_algebraMap_of_isIntegral (S := T) hy hf
  obtain ⟨e, rfl⟩ := hdvd m n c ⟨d, IsFractionRing.injective R K (by
    rw [map_mul, map_mul, map_pow, map_pow, ← hc, ← hd, mul_left_comm])⟩
  rw [map_mul, map_pow] at hc
  exact ⟨e, (mul_left_cancel₀ (pow_ne_zero m hxK) hc).symm⟩

/-- **Normality is invariant under ring isomorphisms.** If every localization of `R` at a prime is
an integrally closed domain and `R ≃+* S`, then so is every localization of `S` at a prime: along
`e`, the ring `S` is a localization of `R` at the trivial submonoid. -/
theorem RingEquiv.forall_isDomain_and_isIntegrallyClosed {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S)
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) R := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid R) S :=
    IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofCommutes (e := e) fun _ ↦ rfl)
  exact IsLocalization.forall_isDomain_and_isIntegrallyClosed ⊥ S hR q

namespace TauCeti

open scoped TensorProduct

/-- **An integrally closed domain is normal**: every localization at a prime of an integrally
closed domain `R` is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed (R : Type*) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  ⟨inferInstance, inferInstance⟩

/-- **Localization of the first factor preserves normality of a tensor product.** Let `C` be a
localization of the `k`-algebra `A` at `M`. If the localizations at primes of `A ⊗[k] B` are
integrally closed domains, then so are those of `C ⊗[k] B`, which is the localization of
`A ⊗[k] B` at the image of `M`. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization {k A B : Type*}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (M : Submonoid A)
    (C : Type*) [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
    [IsLocalization M C]
    (h : ∀ (p : Ideal (A ⊗[k] B)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (C ⊗[k] B)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let φ : A ⊗[k] B →ₐ[k] C ⊗[k] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A C) (AlgHom.id k B)
  algebraize [φ.toRingHom]
  have := IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq k B M C rfl
  exact IsLocalization.forall_isDomain_and_isIntegrallyClosed
    (Algebra.algebraMapSubmonoid (A ⊗[k] B) M) (C ⊗[k] B) h q

end TauCeti
