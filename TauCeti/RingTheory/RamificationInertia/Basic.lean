/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Ramification

import TauCeti.RingTheory.Ideal.Maps

/-!
# Ramification indices over `ℤ`

For an ideal `v` of a Dedekind domain over a natural number `p`, the ramification index of `v` over
`ℤ` is the exponent of `v` in the factorization of `(p)`.

## Main results

* `Ideal.ramificationIdx_eq_count_normalizedFactors_span_natCast`: if `p ≠ 0` in `S`, then the
  ramification index of `v` over `ℤ` is the number of occurrences of `v` in the factorization of
  `(p)`.
-/

public section

open UniqueFactorizationMonoid

namespace Ideal

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {p : ℕ}

/-- The ramification index over `ℤ` of an ideal `v` over a natural number `p` that is not zero in
`S` is the number of occurrences of `v` in the factorization of `(p)`. -/
theorem ramificationIdx_eq_count_normalizedFactors_span_natCast (v : Ideal S)
    [v.LiesOver (span {(p : ℤ)})] [DecidableEq (Ideal S)] (hp : (p : S) ≠ 0) :
    v.ramificationIdx ℤ = (normalizedFactors (span {(p : S)})).count v := by
  classical
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (span {(p : ℤ)}) v (by simpa [map_span_natCast] using hp)
  rw [map_span_natCast] at h
  -- `convert` identifies the given `DecidableEq (Ideal S)` instance with the classical one.
  convert h

end Ideal
