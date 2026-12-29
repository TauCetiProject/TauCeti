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

Over a ring of characteristic `p`, the trace of an algebra commutes with `p`-th powers. This is the
statement for matrices, `TauCeti.trace_pow_char_pow`, applied to the matrix of multiplication by an
element.

## Main results

* `Algebra.trace_pow_expChar`: in characteristic exponent `p`, the trace of a `p`-th power is the
  `p`-th power of the trace.
-/

public section

/-- The trace of an algebra over a ring of characteristic exponent `p` commutes with `p`-th
powers. -/
theorem Algebra.trace_pow_expChar (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [hR : ExpChar R p] (x : S) :
    Algebra.trace R S (x ^ p) = Algebra.trace R S x ^ p := by
  classical
  obtain _ | hp := hR
  · simp
  have := Fact.mk hp
  by_cases hb : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    rw [trace_eq_matrix_trace b, trace_eq_matrix_trace b, map_pow]
    simpa using TauCeti.trace_pow_char_pow R s p (leftMulMatrix b x) 1
  · simp [trace_eq_zero_of_not_exists_basis R hb, hp.ne_zero]
