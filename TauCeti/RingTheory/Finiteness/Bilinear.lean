/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite submodules and bilinear maps

The image `Submodule.map₂ f p q` of two finite submodules under a bilinear map is finite. This is
the instance form of Mathlib's `Submodule.FG.map₂`, in the style of `Module.Finite.map`.
-/

public section

namespace Module.Finite

/-- The image of two finite submodules under a bilinear map is finite. -/
instance map₂ {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module R M] [Module R N] [Module R P] (f : M →ₗ[R] N →ₗ[R] P)
    (p : Submodule R M) (q : Submodule R N) [Module.Finite R p] [Module.Finite R q] :
    Module.Finite R (Submodule.map₂ f p q) :=
  Module.Finite.iff_fg.mpr (.map₂ f (Module.Finite.iff_fg.mp ‹_›) (Module.Finite.iff_fg.mp ‹_›))

end Module.Finite
