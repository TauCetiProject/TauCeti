/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingInvo

/-!
# Ring involutions

This file adds the evaluation lemma for the identity involution `RingInvo.id` of a commutative
ring: it sends `r` to `MulOpposite.op r`.
-/

public section

namespace RingInvo

variable {R : Type*} [CommRing R]

@[simp]
theorem id_apply (r : R) : RingInvo.id R r = MulOpposite.op r :=
  (rfl)

end RingInvo
