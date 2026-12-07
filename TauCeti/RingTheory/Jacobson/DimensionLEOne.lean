/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# The Jacobson radical of a Noetherian ring whose nonzero primes are maximal

In a Noetherian ring in which every nonzero prime ideal is maximal (`Ring.DimensionLEOne`), a
nonzero element lies in only finitely many maximal ideals: each of them is a minimal prime over the
principal ideal it generates, and a Noetherian ring has finitely many such primes. So such a ring
with infinitely many maximal ideals, for instance a principal ideal domain such as `ℤ` or a
polynomial ring over a field, has zero Jacobson radical. An element lying in every maximal ideal is
then zero, which is how a congruence modulo every maximal ideal becomes an equality.

## Main results

* `TauCeti.Ring.jacobson_eq_bot_of_infinite_setOf_isMaximal`: a Noetherian ring in which every
  nonzero prime ideal is maximal, with infinitely many maximal ideals, has zero Jacobson radical.
-/

public section

namespace TauCeti.Ring

/-- **A Noetherian ring in which every nonzero prime ideal is maximal, with infinitely many maximal
ideals, has zero Jacobson radical.** Krull dimension at most one would not suffice for rings that
are not domains. A nonzero element lies in only finitely many maximal ideals, the minimal primes
over the principal ideal it generates. -/
theorem jacobson_eq_bot_of_infinite_setOf_isMaximal {A : Type*} [CommRing A] [IsNoetherianRing A]
    [_root_.Ring.DimensionLEOne A] (h : {m : Ideal A | m.IsMaximal}.Infinite) :
    _root_.Ring.jacobson A = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ Ideal.mem_bot.mpr <| by_contra fun ha0 ↦ h ?_
  refine (Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing.subset fun m hm ↦ ?_
  have ham : a ∈ m := (@_root_.Ring.jacobson_le_of_isMaximal A _ m hm) ha
  refine ⟨⟨hm.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ham)⟩,
    fun q ⟨hq, haq⟩ hqm ↦ ?_⟩
  -- A prime `q` between `(a)` and `m` is nonzero, hence maximal, hence equal to `m`.
  have hq0 : q ≠ ⊥ := fun hq0 ↦ ha0 <| by
    simpa [hq0] using haq (Ideal.mem_span_singleton_self a)
  exact ((hq.isMaximal hq0).eq_of_le hm.ne_top hqm).ge

end TauCeti.Ring
