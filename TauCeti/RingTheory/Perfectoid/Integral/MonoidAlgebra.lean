/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Completion

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Frobenius
import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# Completed monoid algebras that are integral perfectoid

Let `A` be a commutative ring and `M` a commutative monoid whose `p`-th power map is bijective, such
as the group `ℤ[1/p]ᵈ` written multiplicatively. Then `A[M]` inherits from `A` the bijectivity of
the relative Frobenius `A ⧸ π → A ⧸ π ^ p`, `[x] ↦ [x ^ p]`, for `π ^ p ∣ p`. Hence the completion
of `A[M]` is integral perfectoid as soon as `A` is integral perfectoid and the element at which one
completes is a nonzerodivisor.

## Main results

* `TauCeti.MonoidAlgebra.frobeniusModPow_injective` and
  `TauCeti.MonoidAlgebra.frobeniusModPow_surjective`: relative Frobenius of `A[M]` is injective,
  respectively surjective, when relative Frobenius of `A` and the `p`-th power map of `M` are.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.adicCompletion_monoidAlgebra`: if `A` is integral
  perfectoid and `π`-adically complete for a nonzerodivisor `π` with `π ^ p ∣ p`, and the `p`-th
  power map of `M` is bijective, then the `π`-adic completion of `A[M]` is integral perfectoid.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.adicCompletion_natCast_monoidAlgebra`: if `A` is
  integral perfectoid, `p` is a nonzerodivisor of `A`, and the `p`-th power map of `M` is bijective,
  then the `p`-adic completion of `A[M]` is integral perfectoid.

Each statement has an additive form for `AddMonoidAlgebra`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.10 and §8.1.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [CommMonoid M] {π : A}

namespace MonoidAlgebra

open _root_.MonoidAlgebra

/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and the `p`-th power map of the commutative monoid `M`
are injective, then so is relative Frobenius of `A[M]`. -/
@[to_additive (dont_translate := A) _root_.TauCeti.AddMonoidAlgebra.frobeniusModPow_injective
/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and multiplication by `p` on the additive commutative
monoid `M` are injective, then so is relative Frobenius of `A[M]`. -/]
theorem frobeniusModPow_injective {h : π ^ p ∣ (p : A)}
    (hA : Function.Injective (frobeniusModPow p h)) (hM : Function.Injective fun m : M ↦ m ^ p)
    (h' : algebraMap A (MonoidAlgebra A M) π ^ p ∣ (p : MonoidAlgebra A M)) :
    Function.Injective (frobeniusModPow p h') := by
  refine (frobeniusModPow_injective_iff h').mpr fun y hy ↦ algebraMap_dvd_iff.mpr fun m ↦ ?_
  rw [← map_pow, algebraMap_dvd_iff] at hy
  exact (frobeniusModPow_injective_iff h).mp hA _ <| (dvd_sub_right (hy _)).mp <|
    h.trans (natCast_dvd_coeff_pow_sub_pow Fact.out hM y m)

/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and the `p`-th power map of the commutative monoid `M`
are surjective, then so is relative Frobenius of `A[M]`. -/
@[to_additive (dont_translate := A) _root_.TauCeti.AddMonoidAlgebra.frobeniusModPow_surjective
/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and multiplication by `p` on the additive commutative
monoid `M` are surjective, then so is relative Frobenius of `A[M]`. -/]
theorem frobeniusModPow_surjective {h : π ^ p ∣ (p : A)}
    (hA : Function.Surjective (frobeniusModPow p h)) (hM : Function.Surjective fun m : M ↦ m ^ p)
    (h' : algebraMap A (MonoidAlgebra A M) π ^ p ∣ (p : MonoidAlgebra A M)) :
    Function.Surjective (frobeniusModPow p h') := by
  refine (frobeniusModPow_surjective_iff h').mpr fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [(Fact.out : p.Prime).ne_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) a b
    refine ⟨a + b, ?_⟩
    have := (dvd_add ha hb).sub (h'.mul_right (a * b * r))
    convert this using 1
    rw [hr]
    ring
  | single m r =>
    obtain ⟨n, rfl⟩ := hM m
    obtain ⟨s, hs⟩ := (frobeniusModPow_surjective_iff h).mp hA r
    refine ⟨single n s, ?_⟩
    rw [single_pow, ← single_sub, ← map_pow, algebraMap_dvd_iff]
    classical
    intro k
    rw [coeff_single, Finsupp.single_apply]
    split_ifs
    exacts [hs, dvd_zero _]

end MonoidAlgebra

namespace Perfectoid.IsIntegralPerfectoid

variable [IsIntegralPerfectoid p A]

/-- **Completed monoid algebras over integral perfectoid rings.** Let `A` be an integral perfectoid
ring which is `π`-adically complete for a nonzerodivisor `π` with `π ^ p ∣ p`, and let `M` be a
commutative monoid whose `p`-th power map is bijective. Then the `π`-adic completion of `A[M]` is
integral perfectoid. -/
@[to_additive (dont_translate := A)
/-- **Completed additive monoid algebras over integral perfectoid rings.** Let `A` be an integral
perfectoid ring which is `π`-adically complete for a nonzerodivisor `π` with `π ^ p ∣ p`, and let
`M` be an additive commutative monoid on which multiplication by `p` is bijective. Then the
`π`-adic completion of `A[M]` is integral perfectoid. -/]
theorem adicCompletion_monoidAlgebra [IsAdicComplete (span {π}) A] (hπ : π ∈ A⁰)
    (h : π ^ p ∣ (p : A)) (hM : Function.Bijective fun m : M ↦ m ^ p) :
    IsIntegralPerfectoid p
      (AdicCompletion (span {algebraMap A (MonoidAlgebra A M) π}) (MonoidAlgebra A M)) := by
  have h' : algebraMap A (MonoidAlgebra A M) π ^ p ∣ (p : MonoidAlgebra A M) := by
    simpa using map_dvd (algebraMap A (MonoidAlgebra A M)) h
  have hA := frobeniusModPow_bijective h
  refine isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow ?_ h'
    ⟨MonoidAlgebra.frobeniusModPow_injective hA.1 hM.1 h',
      MonoidAlgebra.frobeniusModPow_surjective hA.2 hM.2 h'⟩
  rw [← isRegular_iff_mem_nonZeroDivisors] at hπ ⊢
  simpa using hπ

/-- **The `p`-adic completion of a monoid algebra over a `p`-torsion-free integral perfectoid
ring.** Let `A` be an integral perfectoid ring in which `p` is a nonzerodivisor, and `M` a
commutative monoid whose `p`-th power map is bijective. Then the `p`-adic completion of `A[M]` is
integral perfectoid. -/
@[to_additive (dont_translate := A)
/-- **The `p`-adic completion of an additive monoid algebra over a `p`-torsion-free integral
perfectoid ring.** Let `A` be an integral perfectoid ring in which `p` is a nonzerodivisor, and `M`
an additive commutative monoid on which multiplication by `p` is bijective. Then the `p`-adic
completion of `A[M]` is integral perfectoid. -/]
theorem adicCompletion_natCast_monoidAlgebra (hpA : (p : A) ∈ A⁰)
    (hM : Function.Bijective fun m : M ↦ m ^ p) :
    IsIntegralPerfectoid p
      (AdicCompletion (span {(p : MonoidAlgebra A M)}) (MonoidAlgebra A M)) := by
  have hp := (Fact.out : p.Prime)
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (MonoidAlgebra A M) := Module.subsingleton A _
    have := (algebraMap (MonoidAlgebra A M)
      (AdicCompletion (span {(p : MonoidAlgebra A M)}) (MonoidAlgebra A M))).codomain_trivial
    exact of_subsingleton p _
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  -- The `p`-th root of a sharp associated to `p` gives `π` with `(π ^ p) = (p)`.
  obtain ⟨t, ht⟩ := exists_associated_untilt_natCast (p := p) (A := A)
  set π := ((frobeniusEquiv (PreTilt A p) p).symm t).untilt with hπdef
  have hπ : Associated (π ^ p) (p : A) := by
    rwa [hπdef, ← map_pow, frobeniusEquiv_symm_pow_p]
  have := IsAdicComplete.of_span_singleton_pow_eq (M := A) hp.ne_zero <| le_antisymm
    (span_singleton_le_span_singleton.mpr hπ.symm.dvd)
    (span_singleton_le_span_singleton.mpr hπ.dvd)
  have hreg : π ∈ A⁰ := by
    obtain ⟨u, hu⟩ := hπ
    rw [← hu] at hpA
    exact (pow_mem_nonZeroDivisors_iff hp.ne_zero).mp (mul_mem_nonZeroDivisors.mp hpA).1
  have := adicCompletion_monoidAlgebra (M := M) hreg hπ.dvd hM
  refine .of_ringEquiv (AdicCompletion.equivOfPowLe
    (I := span {algebraMap A (MonoidAlgebra A M) π}) (J := span {(p : MonoidAlgebra A M)})
    ⟨p, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [span_singleton_pow, span_singleton_le_span_singleton]
    simpa using map_dvd (algebraMap A (MonoidAlgebra A M)) hπ.symm.dvd
  · rw [pow_one, span_singleton_le_span_singleton]
    simpa using map_dvd (algebraMap A (MonoidAlgebra A M))
      ((dvd_pow_self π hp.ne_zero).trans hπ.dvd)

end Perfectoid.IsIntegralPerfectoid

end TauCeti
