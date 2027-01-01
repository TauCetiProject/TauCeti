/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Minimal primes of a larger ideal

Let `I ≤ J` be ideals of a commutative ring `R`. This file compares the minimal primes of `J` with
those of `I`. Geometrically, they are the generic points of the components of the closed subscheme
`V(J)` of `V(I)`, so the finiteness hypotheses are on the ring `R ⧸ I` of functions on `V(I)`, and
not on `R`.

## Main results

* `Ideal.mem_minimalPrimes_of_le`: a prime `p ⊇ J` that is minimal over `I` is minimal over `J`; a
  component of `V(I)` contained in `V(J)` is a component of `V(J)`.
* `Ideal.finite_minimalPrimes_of_isNoetherianRing_quotient`: if `R ⧸ I` is Noetherian, `J` has
  finitely many minimal primes.
* `Ideal.mem_minimalPrimes_of_lt_of_mem_minimalPrimes_sup_span_singleton`: if `R ⧸ I` is Noetherian
  and `p` is minimal over `I + (x)`, every prime `q ⊇ I` strictly below `p` is minimal over `I`.
-/

public section

namespace Ideal

/-- A prime minimal over `I` is minimal over every ideal `J` between `I` and the prime. -/
theorem mem_minimalPrimes_of_le {R : Type*} [CommSemiring R] {I J p : Ideal R}
    (hp : p ∈ I.minimalPrimes) (hIJ : I ≤ J) (hJp : J ≤ p) : p ∈ J.minimalPrimes :=
  ⟨⟨hp.1.1, hJp⟩, fun _ hr hrp ↦ hp.2 ⟨hr.1, hIJ.trans hr.2⟩ hrp⟩

variable {R : Type*} [CommRing R] {I J p q : Ideal R}

/-- If `R ⧸ I` is Noetherian, every ideal containing `I` has finitely many minimal primes. -/
theorem finite_minimalPrimes_of_isNoetherianRing_quotient [IsNoetherianRing (R ⧸ I)] (hIJ : I ≤ J) :
    J.minimalPrimes.Finite := by
  have : IsNoetherianRing (R ⧸ J) :=
    isNoetherianRing_of_surjective _ _ (Quotient.factor hIJ) (Quotient.factor_surjective hIJ)
  rw [minimalPrimes_eq_comap]
  exact (minimalPrimes.finite_of_isNoetherianRing _).image _

/-- **Krull's principal ideal theorem** for the ring `R ⧸ I`, if it is Noetherian: a prime `q ⊇ I`
strictly below a prime minimal over `I + (x)` is minimal over `I`. -/
theorem mem_minimalPrimes_of_lt_of_mem_minimalPrimes_sup_span_singleton
    [IsNoetherianRing (R ⧸ I)] [q.IsPrime] {x : R} (hIq : I ≤ q) (hqp : q < p)
    (hp : p ∈ (I ⊔ span {x}).minimalPrimes) : q ∈ I.minimalPrimes := by
  have hf := Quotient.mk_surjective (I := I)
  have hker : RingHom.ker (Quotient.mk I) ≤ q := by rwa [mk_ker]
  have hq : (q.map (Quotient.mk I)).comap (Quotient.mk I) = q := by
    rw [comap_map_of_surjective' _ hf, sup_eq_left.mpr hker]
  have hlt : q.map (Quotient.mk I) < p.map (Quotient.mk I) :=
    lt_of_le_not_ge (map_mono hqp.le) fun h ↦ hqp.not_ge <|
      (le_comap_map.trans (comap_mono h)).trans hq.le
  have : (q.map (Quotient.mk I)).IsPrime := map_isPrime_of_surjective hf hker
  have hp' : p.map (Quotient.mk I) ∈ (span (insert (Quotient.mk I x) ∅)).minimalPrimes := by
    have := map_quotientMk_mem_minimalPrimes_map (R := R) (I := span {x}) (K := I) (P := p)
      (by rwa [Algebra.algebraMap_self, map_id, sup_comm])
    rwa [map_span, Set.image_singleton, Quotient.algebraMap_eq, ← insert_empty_eq] at this
  have h := mem_minimalPrimes_span_of_mem_minimalPrimes_span_insert hlt _ ∅ hp' ∅
    (Set.empty_subset _) (Set.empty_subset _)
  rw [span_empty] at h
  rw [minimalPrimes_eq_comap]
  exact ⟨_, h, hq⟩

end Ideal
