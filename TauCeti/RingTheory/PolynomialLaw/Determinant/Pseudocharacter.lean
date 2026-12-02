/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.Pseudocharacter.Basic

/-!
# The trace of a degree-one determinant

The trace of a degree-one determinant agrees with its ground-algebra evaluation
and satisfies the degree-one pseudocharacter predicate.
-/

public section

namespace TauCeti.Determinant

/-- For a degree-one determinant, the trace agrees with evaluation in the ground algebra. -/
@[simp]
theorem trace_apply_dim_one {A R : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    (D : Determinant A R 1) (x : R) : D.trace x = D x :=
  (D.trace_apply x).trans (D.charCoeff_dim x)

variable {A R : Type*} [CommRing A] [Semiring R] [Algebra A R]

/-- The trace of a determinant of dimension `1` is a `1`-dimensional pseudocharacter.
This is the degree-one case of Chenevier, Lemma 1.12(iii). -/
theorem isPseudocharacter_trace_of_dim_one (D : Determinant A R 1) :
    IsPseudocharacter D.trace 1 := by
  refine (isPseudocharacter_one_iff D.trace).2 ⟨by simp only [trace_one, Nat.cast_one], ?_⟩
  intro x y
  simpa only [trace_apply_dim_one] using D.map_mul x y

end TauCeti.Determinant
