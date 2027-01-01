/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module

/-!
# Images and intersections of Artinian submodules

The image of an Artinian submodule under a linear map is Artinian, and so is its intersection with
an arbitrary submodule.  The ambient module need not be Artinian.  Mathlib has the corresponding
instances for ranges of linear maps and for sums of submodules; the image of a Noetherian submodule
is its `isNoetherian_map`.  If the ambient module is Artinian, Mathlib's `isArtinian_submodule'`
applies to every submodule and is preferred: the instances here have low priority.
-/

public section

namespace TauCeti

section Map

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The image of an Artinian submodule under a linear map is Artinian. -/
instance (priority := low) isArtinian_map {f : M →ₗ[R] N} {p : Submodule R M} [IsArtinian R p] :
    IsArtinian R (p.map f) :=
  isArtinian_of_surjective p (f.submoduleMap p) (f.submoduleMap_surjective p)

end Map

section Inf

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {p q : Submodule R M}

/-- The intersection of an Artinian submodule with any submodule is Artinian. -/
instance (priority := low) isArtinian_inf_left [IsArtinian R p] :
    IsArtinian R (p ⊓ q : Submodule R M) :=
  isArtinian_of_le inf_le_left

/-- The intersection of any submodule with an Artinian submodule is Artinian. -/
instance (priority := low) isArtinian_inf_right [IsArtinian R q] :
    IsArtinian R (p ⊓ q : Submodule R M) :=
  isArtinian_of_le inf_le_right

end Inf

end TauCeti
