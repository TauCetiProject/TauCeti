/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Boolean ring quotients by two-sided ideals

When `a * a - a ∈ I` for every `a : R`, the quotient `R ⧸ I` is a Boolean ring
(`Ideal.Quotient.booleanRing`).
-/

public section

namespace Ideal.Quotient

/-- If `a * a - a ∈ I` for every `a : R`, then `R ⧸ I` is a Boolean ring. -/
abbrev booleanRing {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a * a - a ∈ I) : BooleanRing (R ⧸ I) :=
  { (inferInstance : Ring (R ⧸ I)) with
    isIdempotentElem x := by
      obtain ⟨r, rfl⟩ := mk_surjective x
      exact isIdempotentElem_mk_iff.mpr (h r) }

end Ideal.Quotient
