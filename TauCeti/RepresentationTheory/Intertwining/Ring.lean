/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Ring of equivariant endomorphisms

When the representation space is an additive group, the composition semiring of intertwining
endomorphisms is a ring. This lets its centre inherit the additive inverses of endomorphisms.
-/

public section

namespace Representation.IntertwiningMap

variable {A G V : Type*} [CommSemiring A] [Monoid G] [AddCommGroup V] [Module A V]

/-- Equivariant endomorphisms form a ring under composition and pointwise addition. -/
instance instRing (ρ : Representation A G V) : Ring (IntertwiningMap ρ ρ) where

end Representation.IntertwiningMap
