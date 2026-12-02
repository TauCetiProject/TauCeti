/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Algebra.Pi

/-!
# Minimal primes, radicals and domains

The zero ideal is the unique minimal prime of an integral domain. Since the minimal primes over an
ideal `I` intersect in `I.radical` (`Ideal.sInf_minimalPrimes`), an element lies outside
`I.radical` if and only if it avoids some minimal prime over `I`. In particular, a reduced ring
embeds into the product of its quotients by its minimal primes. No finiteness of the set of
minimal primes is needed. Likewise an ideal lies in the nilradical exactly when it lies in every
minimal prime, and in a reduced ring such an ideal is zero.

A reduced `P`-algebra `B` is torsion-free as soon as no nonzerodivisor of `P` vanishes in `B ⧸ p`
for any minimal prime `p` of `B`: each quotient `B ⧸ p` is then a torsion-free domain, and `B`
embeds into their product.

## Main results

* `IsDomain.uniqueMinimalPrimes`: an integral domain has a unique minimal prime.
* `Ideal.injective_pi_quotient_mk_minimalPrimes`: a reduced ring embeds into the product of its
  quotients by its minimal primes.
* `Ideal.notMem_radical_iff_exists_mem_minimalPrimes_notMem`: an element lies outside `I.radical`
  if and only if some minimal prime over `I` does not contain it.
* `Ideal.le_nilradical_iff_forall_mem_minimalPrimes`: an ideal lies in the nilradical if and only
  if it lies in every minimal prime.
* `Ideal.eq_bot_of_forall_mem_minimalPrimes`: in a reduced ring, an ideal contained in every
  minimal prime is zero.
* `TauCeti.isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero`: a reduced algebra in whose
  components no nonzerodivisor of `P` vanishes is torsion-free over `P`.
-/

public section

/-- The zero ideal is the unique minimal prime of an integral domain. -/
instance IsDomain.uniqueMinimalPrimes (R : Type*) [CommSemiring R] [IsDomain R] :
    Unique (minimalPrimes R) where
  default := ⟨⊥, by simp [IsDomain.minimalPrimes_eq_singleton_bot]⟩
  uniq p := Subtype.ext <| by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using p.property

namespace Ideal

/-- A reduced ring embeds into the product of its quotients by its minimal primes: the
intersection of the minimal primes is the nilradical, which is `0`. -/
theorem injective_pi_quotient_mk_minimalPrimes (A : Type*) [CommRing A] [IsReduced A] :
    Function.Injective (RingHom.pi fun p : minimalPrimes A ↦ Ideal.Quotient.mk p.val) := by
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_Pi_Quotient_mk, iInf_subtype, ← sInf_eq_iInf,
    minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]

/-- An element lies outside the radical of an ideal `I` if and only if some minimal prime over `I`
does not contain it. -/
theorem notMem_radical_iff_exists_mem_minimalPrimes_notMem {A : Type*} [CommSemiring A]
    (I : Ideal A) {a : A} : a ∉ I.radical ↔ ∃ p ∈ I.minimalPrimes, a ∉ p := by
  simp only [← I.sInf_minimalPrimes, Ideal.mem_sInf, not_forall, exists_prop]

/-- An ideal lies in the nilradical if and only if it lies in every minimal prime, since the
minimal primes intersect in the nilradical. -/
theorem le_nilradical_iff_forall_mem_minimalPrimes {A : Type*} [CommSemiring A] {J : Ideal A} :
    J ≤ nilradical A ↔ ∀ p ∈ minimalPrimes A, J ≤ p := by
  rw [nilradical, Ideal.zero_eq_bot, ← Ideal.sInf_minimalPrimes, le_sInf_iff, minimalPrimes]

/-- In a reduced ring, an ideal contained in every minimal prime is zero. -/
theorem eq_bot_of_forall_mem_minimalPrimes {A : Type*} [CommSemiring A] [IsReduced A]
    {J : Ideal A} (h : ∀ p ∈ minimalPrimes A, J ≤ p) : J = ⊥ :=
  le_bot_iff.1 <| (le_nilradical_iff_forall_mem_minimalPrimes.2 h).trans
    (nilradical_eq_zero A).le

end Ideal

namespace TauCeti

/-- A reduced `P`-algebra `B` is torsion-free as soon as no nonzerodivisor of `P` vanishes in
`B ⧸ p` for any minimal prime `p` of `B`: each such quotient is then a torsion-free domain, and `B`
embeds into their product. -/
theorem isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero {P B : Type*} [CommRing P]
    [CommRing B] [Algebra P B] [IsReduced B]
    (h : ∀ p ∈ minimalPrimes B, ∀ a ∈ nonZeroDivisors P, algebraMap P (B ⧸ p) a ≠ 0) :
    Module.IsTorsionFree P B := by
  have (p : minimalPrimes B) : Module.IsTorsionFree P (B ⧸ p.val) := by
    have := p.property.1.1
    refine ⟨fun a ha ↦ ?_⟩
    rw [← isSMulRegular_algebraMap_iff (B ⧸ p.val)]
    exact .of_ne_zero (h p.val p.property a (isRegular_iff_mem_nonZeroDivisors.mp ha))
  exact (Ideal.injective_pi_quotient_mk_minimalPrimes B).moduleIsTorsionFree _
    fun a b ↦ map_smul (AlgHom.pi fun p : minimalPrimes B ↦ Ideal.Quotient.mkₐ P p.val) a b

end TauCeti
