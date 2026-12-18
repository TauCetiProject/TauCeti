/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Scalar multiplication in an ideal quotient

The quotient ring map commutes with the action of the base semiring, even when the
algebra is noncommutative.
-/

public section

/-- Reduction modulo a two-sided ideal commutes with scalar multiplication. -/
@[simp]
theorem Ideal.Quotient.mk_smul {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (I : Ideal A) [I.IsTwoSided] (c : R) (x : A) :
    Ideal.Quotient.mk I (c • x) = c • Ideal.Quotient.mk I x := by
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using map_smul (Ideal.Quotient.mkₐ R I) c x
