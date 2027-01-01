/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient

/-!
# The trace of an algebra in characteristic `p`

Over a ring of characteristic `p`, the trace of an algebra commutes with `p ^ m`-th powers. This is
the statement for matrices, `TauCeti.trace_pow_char_pow`, applied to the matrix of multiplication by
an element.

## Main results

* `Algebra.trace_pow_expChar_pow`: in characteristic exponent `p`, the trace of a `p ^ m`-th power
  is the `p ^ m`-th power of the trace. `Algebra.trace_pow_expChar` is the case `m = 1`.
-/

public section

namespace Algebra

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ)

/-- The trace of an algebra over a ring of characteristic exponent `p` commutes with `p ^ m`-th
powers. -/
theorem trace_pow_expChar_pow [hR : ExpChar R p] (x : S) (m : ℕ) :
    trace R S (x ^ p ^ m) = trace R S x ^ p ^ m := by
  classical
  obtain _ | hp := hR
  · simp
  have := Fact.mk hp
  by_cases hb : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    rw [trace_eq_matrix_trace b, trace_eq_matrix_trace b, map_pow]
    simpa using TauCeti.trace_pow_char_pow R s p (leftMulMatrix b x) m
  · simp [trace_eq_zero_of_not_exists_basis R hb, hp.ne_zero]

/-- The trace of an algebra over a ring of characteristic exponent `p` commutes with `p`-th
powers. -/
theorem trace_pow_expChar [ExpChar R p] (x : S) : trace R S (x ^ p) = trace R S x ^ p := by
  simpa using trace_pow_expChar_pow R p x 1

end Algebra
