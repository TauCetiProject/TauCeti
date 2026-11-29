/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.Basic

/-!
# Basic lemmas on divided powers

This file supplements `Mathlib.RingTheory.DividedPowers.Basic` with transport of `.dpow` along an
ideal equality and divisibility of positive-degree divided powers on a principal ideal.

## Main results

* `DividedPowers.eqRec_dpow`: transporting a `DividedPowers` structure along an ideal equality does
  not change `.dpow`.
* `DividedPowers.exists_dpow_eq_mul`: on a principal ideal `I = Ideal.span {x}`, every
  positive-degree divided power `hI.dpow n x` (`n ≠ 0`) is a multiple of `x`.
-/

public section

namespace DividedPowers

/-- Transporting a `DividedPowers` structure along an ideal equality preserves `.dpow`. -/
@[simp]
theorem eqRec_dpow {A : Type*} [CommSemiring A] {I J : Ideal A} (h : I = J)
    (hI : DividedPowers I) : (h ▸ hI).dpow = hI.dpow := by
  subst h
  rfl

/-- On a principal ideal `I = Ideal.span {x}`, every positive-degree divided power `hI.dpow n x`
(`n ≠ 0`) is a multiple of the generator `x`. -/
theorem exists_dpow_eq_mul {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)
    {x : A} (hIx : I = Ideal.span {x}) {n : ℕ} (hn : n ≠ 0) :
    ∃ a : A, hI.dpow n x = x * a :=
  Ideal.mem_span_singleton.mp (hIx ▸ hI.dpow_mem hn (hIx ▸ Ideal.mem_span_singleton_self x))

end DividedPowers
