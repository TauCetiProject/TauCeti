/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite modules and bilinear maps

The image `Submodule.map₂ f p q` of two finitely generated submodules under a bilinear map `f` is
finitely generated, by Mathlib's `Submodule.FG.map₂`. This file states that fact for
`Module.Finite`, as the instance `Submodule.finite_map₂`. In particular the image of `P ⊗ Q` in
`M ⊗ N` is a finite module when the submodules `P` and `Q` are.
-/

public section

namespace Submodule

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- The image of two finite submodules under a bilinear map is a finite module. -/
instance finite_map₂ (f : M →ₗ[R] N →ₗ[R] P) (p : Submodule R M) (q : Submodule R N)
    [Module.Finite R p] [Module.Finite R q] : Module.Finite R (map₂ f p q) :=
  Module.Finite.iff_fg.mpr (.map₂ f (Module.Finite.iff_fg.mp ‹_›) (Module.Finite.iff_fg.mp ‹_›))

end Submodule
