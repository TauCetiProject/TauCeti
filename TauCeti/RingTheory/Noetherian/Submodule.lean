/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Intersections of Noetherian submodules

The intersection of a Noetherian submodule with an arbitrary submodule is Noetherian.  The ambient
module need not be Noetherian.  When it is, Mathlib's `isNoetherian_submodule'` applies to every
submodule and is preferred: the instances here have low priority.
-/

public section

namespace TauCeti

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {p q : Submodule R M}

/-- The intersection of a Noetherian submodule with any submodule is Noetherian. -/
instance (priority := low) isNoetherian_inf_left [IsNoetherian R p] :
    IsNoetherian R (p ⊓ q : Submodule R M) :=
  isNoetherian_of_le inf_le_left

/-- The intersection of any submodule with a Noetherian submodule is Noetherian. -/
instance (priority := low) isNoetherian_inf_right [IsNoetherian R q] :
    IsNoetherian R (p ⊓ q : Submodule R M) :=
  isNoetherian_of_le inf_le_right

end TauCeti
