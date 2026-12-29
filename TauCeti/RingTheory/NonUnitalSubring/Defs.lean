/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.RingTheory.NonUnitalSubring.Defs

/-!
# Subrings with an identity of their own

The first axis of `ℝ × ℝ` has identity `(1, 0)`. A specified identity makes a commutative
subring into a unital ring on its original carrier, keeping all inherited operations.
The unit is chosen locally, so it can differ from the ambient unit.
-/

public section

namespace NonUnitalSubringClass

variable {S A : Type*} [NonUnitalNonAssocCommRing A] [SetLike S A]
  [NonUnitalSubringClass S A] (s : S) {c : A}

/-- Use a specified identity of a subring as its unit. The structure must reduce so that
`letI := NonUnitalSubringClass.nonAssocCommRingOfUnit s hc h` retains the inherited operations. -/
abbrev nonAssocCommRingOfUnit (hc : c ∈ s) (h : ∀ x ∈ s, c * x = x) : NonAssocCommRing s where
  __ := NonUnitalSubringClass.toNonUnitalNonAssocCommRing s
  one := ⟨c, hc⟩
  one_mul x := Subtype.ext (h x x.property)
  mul_one x := Subtype.ext ((mul_comm (x : A) c).trans (h x x.property))

/-- In the ambient ring the chosen unit of the subring is `c`. -/
@[simp]
theorem coe_one_nonAssocCommRingOfUnit (hc : c ∈ s) (h : ∀ x ∈ s, c * x = x) :
    letI := nonAssocCommRingOfUnit s hc h
    ((1 : s) : A) = c := (rfl)

end NonUnitalSubringClass
