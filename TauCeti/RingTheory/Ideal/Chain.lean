/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import Mathlib.RingTheory.Ideal.Prime

import Mathlib.LinearAlgebra.Span.Defs

/-!
# Chains of prime ideals

The union of a nonempty chain of prime ideals is a prime ideal
(`Ideal.isPrime_sSup_of_isChain`). This complements Mathlib's `Ideal.sInf_isPrime_of_isChain`,
for the intersection of such a chain. Together they show that every chain of primes has a least
upper bound and a greatest lower bound among the primes, which makes the prime spectrum of a ring
whose primes are totally ordered, such as a valuation domain, a complete linear order.
-/

public section

namespace Ideal

variable {α : Type*} [Semiring α]

/-- The supremum of a nonempty chain of prime ideals is prime: it is their union, so a product
lying in it lies in one of the primes of the chain. -/
theorem isPrime_sSup_of_isChain {s : Set (Ideal α)} (hs : s.Nonempty) (hs' : IsChain (· ≤ ·) s)
    (H : ∀ p ∈ s, p.IsPrime) : (sSup s).IsPrime := by
  have hmem {x : α} : x ∈ sSup s ↔ ∃ p ∈ s, x ∈ p :=
    Submodule.mem_sSup_of_directed hs hs'.directedOn
  refine ⟨fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨p, hp, h1⟩ := hmem.1 (h ▸ Submodule.mem_top (x := (1 : α)))
    exact (H p hp).ne_top ((eq_top_iff_one p).2 h1)
  · obtain ⟨p, hp, hxy⟩ := hmem.1 hxy
    exact ((H p hp).mem_or_mem hxy).imp (fun hx ↦ hmem.2 ⟨p, hp, hx⟩) fun hy ↦ hmem.2 ⟨p, hp, hy⟩

end Ideal
