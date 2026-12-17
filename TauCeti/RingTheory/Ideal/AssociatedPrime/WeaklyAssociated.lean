/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon

/-!
# Weakly associated primes

A prime `p` of a commutative ring `R` is *weakly associated* to an `R`-module `M` if it is minimal
among the primes containing the annihilator of some element of `M`. Every associated prime is
weakly associated, and over a Noetherian ring the two notions agree. By Stacks, Tag 0566, `p` is
weakly associated to `M` exactly when some element of `M_p` has an annihilator with radical
`p R_p`; these are the primes that Raynaud and Gruson call associated to `M`.

An element `x` of `M` is zero as soon as, for each weakly associated prime `p`, some element
outside `p` kills `x`: otherwise a prime minimal over the annihilator of `x` is weakly associated,
and it contains every element killing `x`.

## Main definitions

* `TauCeti.IsWeaklyAssociatedPrime I M`: the ideal `I` is minimal among the primes containing the
  annihilator of some element of `M`.

## Main results

* `TauCeti.IsWeaklyAssociatedPrime.isPrime`: a weakly associated ideal is prime.
* `IsAssociatedPrime.isWeaklyAssociatedPrime`: associated primes are weakly associated.
* `TauCeti.isWeaklyAssociatedPrime_iff_isAssociatedPrime`: over a Noetherian ring, the weakly
  associated primes are the associated primes.
* `TauCeti.eq_zero_of_forall_isWeaklyAssociatedPrime`: an element killed by some element outside
  each weakly associated prime is zero.

## References

* The Stacks Project, Section 10.66, *Weakly associated primes* (Tag 0546): Definition 10.66.1
  (Tag 0547) and Lemmas 10.66.2 (Tag 0566), 10.66.6 (Tag 0589), 10.66.9 (Tag 058A) and 10.66.17
  (Tag 05CB).
* M. Raynaud and L. Gruson, *Critères de platitude et de projectivité*, Première partie,
  Définition 3.2.1.
-/

public section

namespace TauCeti

variable {R : Type*} [CommSemiring R] (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M]

/-- The ideal `I` is *weakly associated* to the module `M` if it is minimal among the primes
containing the annihilator of some element of `M` (Stacks, Tag 0547). -/
def IsWeaklyAssociatedPrime : Prop :=
  ∃ x : M, I ∈ ((⊥ : Submodule R M).colon {x}).minimalPrimes

/-- The definition of a weakly associated prime. -/
theorem isWeaklyAssociatedPrime_iff :
    IsWeaklyAssociatedPrime I M ↔ ∃ x : M, I ∈ ((⊥ : Submodule R M).colon {x}).minimalPrimes :=
  Iff.rfl

variable {I M}

/-- A weakly associated ideal is prime. -/
theorem IsWeaklyAssociatedPrime.isPrime (h : IsWeaklyAssociatedPrime I M) : I.IsPrime := by
  obtain ⟨x, hx⟩ := h
  exact hx.1.1

/-- Every associated prime is weakly associated (Stacks, Tag 0589). -/
theorem _root_.IsAssociatedPrime.isWeaklyAssociatedPrime (h : IsAssociatedPrime I M) :
    IsWeaklyAssociatedPrime I M := by
  obtain ⟨x, hx⟩ := h.eq_radical_colon
  have := h.toIsPrime
  refine ⟨x, ?_⟩
  rw [← Ideal.radical_minimalPrimes, ← hx, Ideal.minimalPrimes_eq_subsingleton_self]
  exact Set.mem_singleton I

/-- Over a Noetherian ring, the weakly associated primes are the associated primes (Stacks,
Tag 058A). -/
theorem isWeaklyAssociatedPrime_iff_isAssociatedPrime [IsNoetherianRing R] :
    IsWeaklyAssociatedPrime I M ↔ IsAssociatedPrime I M := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, IsAssociatedPrime.isWeaklyAssociatedPrime⟩
  obtain ⟨y, rfl⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hx
  exact Submodule.isAssociatedPrime_iff.2 ⟨hx.1.1, y, rfl⟩

/-- **Elements are detected at the weakly associated primes** (Stacks, Tag 05CB). If, for every
weakly associated prime `I` of `M`, some element outside `I` kills `x`, then `x = 0`. Equivalently,
an element of `M` whose image in `M_I` vanishes for every weakly associated prime `I` is zero. -/
theorem eq_zero_of_forall_isWeaklyAssociatedPrime {x : M}
    (h : ∀ I : Ideal R, IsWeaklyAssociatedPrime I M → ∃ s ∉ I, s • x = 0) : x = 0 := by
  by_contra hx
  have hne : (⊥ : Submodule R M).colon {x} ≠ ⊤ := by
    simpa only [ne_eq, Submodule.colon_eq_top_iff_subset, Set.singleton_subset_iff,
      SetLike.mem_coe, Submodule.mem_bot] using hx
  obtain ⟨⟨I, hI⟩⟩ := Ideal.nonempty_minimalPrimes hne
  obtain ⟨s, hsI, hs⟩ := h I ⟨x, hI⟩
  exact hsI (hI.1.2 (Submodule.mem_colon_singleton.mpr ((Submodule.mem_bot R).mpr hs)))

end TauCeti
