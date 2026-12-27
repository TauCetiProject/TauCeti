/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Completion

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.Ideal.Quotient.MonoidAlgebra
import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# Completed monoid algebras that are integral perfectoid

Let `A` be an integral perfectoid ring and `M` a commutative monoid whose `p`-th power map is
bijective, such as the group `ℤ[1/p]ᵈ` written multiplicatively. If `A` is `π`-adically complete for
a nonzerodivisor `π` with `π ^ p ∣ p`, then the monoid algebra `A[M]` inherits from `A` the
bijectivity of the relative Frobenius `A ⧸ π → A ⧸ π ^ p`, `[x] ↦ [x ^ p]`
(`TauCeti.MonoidAlgebra.frobeniusModPow_injective`,
`TauCeti.MonoidAlgebra.frobeniusModPow_surjective`), so the `π`-adic completion of `A[M]` is
integral perfectoid. If `p` is a nonzerodivisor of `A`, then the `p`-adic completion of `A[M]` is
integral perfectoid.

## Main results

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
  -- Some `π` has `π ^ p` associated to `p`, and the completions at `π` and at `p` agree.
  obtain ⟨s, hπ, _⟩ := exists_associated_untilt_pow_natCast (p := p) (A := A)
  set π := s.untilt
  have hreg : π ∈ A⁰ := by
    obtain ⟨u, hu⟩ := hπ
    rw [← hu] at hpA
    exact (pow_mem_nonZeroDivisors_iff hp.ne_zero).mp (mul_mem_nonZeroDivisors.mp hpA).1
  have := adicCompletion_monoidAlgebra (M := M) hreg hπ.dvd hM
  refine isIntegralPerfectoid_adicCompletion_of_dvd_of_dvd_pow
    (π := algebraMap A (MonoidAlgebra A M) π) (n := p) ?_ ?_
  · simpa using map_dvd (algebraMap A (MonoidAlgebra A M))
      ((dvd_pow_self π hp.ne_zero).trans hπ.dvd)
  · simpa using map_dvd (algebraMap A (MonoidAlgebra A M)) hπ.symm.dvd

end Perfectoid.IsIntegralPerfectoid

end TauCeti
