/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Regular elements of a localized quotient avoid the minimal primes

Let `S` be a localization of `R` at a submonoid `M`, and `I` an ideal of `R`. The minimal primes of
`I S` are the extensions of the minimal primes of `I` disjoint from `M`, and a non-zero-divisor of
`S ⧸ I S` lies in none of its minimal primes. So an element of `R` that becomes a non-zero-divisor
in `S ⧸ I S` lies in no minimal prime of `I` that survives in the localization. For `M` the
complement of a prime `p`, these are the minimal primes contained in `p`: a function that is regular
on `V(I)` at `p` vanishes on no component of `V(I)` through `p`.

## Main results

* `Ideal.notMem_of_mem_minimalPrimes_of_mk_mem_nonZeroDivisors`: the statement above.
-/

public section

open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M : Submonoid R}
  [IsLocalization M S] {I q : Ideal R}

/-- Let `S` be a localization of `R` at `M` and `I` an ideal of `R`. An element of `R` whose image
is a non-zero-divisor in `S ⧸ I S` lies in no minimal prime of `I` disjoint from `M`. -/
theorem notMem_of_mem_minimalPrimes_of_mk_mem_nonZeroDivisors (hq : q ∈ I.minimalPrimes)
    (hMq : Disjoint (M : Set R) q) {r : R}
    (hr : Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) ∈
      (S ⧸ I.map (algebraMap R S))⁰) : r ∉ q := by
  intro hrq
  have hqS : q.map (algebraMap R S) ∈ (I.map (algebraMap R S)).minimalPrimes := by
    rwa [IsLocalization.minimalPrimes_map M S, Set.mem_preimage,
      IsLocalization.under_map_of_isPrime_disjoint M S hq.isPrime hMq]
  obtain ⟨q', hq', h⟩ := minimalPrimes_eq_comap (I := I.map (algebraMap R S)) ▸ hqS
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
    (mem_comap.mp (h ▸ mem_map_of_mem _ hrq)) hq' hr

end Ideal
