/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep

/-!
# Integer multiples of morphisms of topological representations

This file supplements the additive structure on the morphisms of Mathlib's category `TopRep k G`
of continuous representations: integer multiples of a morphism are computed pointwise.

## Main results

* `TopRep.hom_zsmul_apply`: the value of `n • f` at `x` is `n • f x`.
-/

public section

namespace TopRep

open CategoryTheory

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]

/-- An integer multiple of a morphism of topological representations is computed pointwise. -/
theorem hom_zsmul_apply {A B : TopRep k G} (n : ℤ) (f : A ⟶ B) (x : A) :
    (n • f).hom x = n • f.hom x :=
  -- Evaluation at `x` is additive in the morphism, so it commutes with integer multiples.
  map_zsmul (AddMonoidHom.mk' (fun g : A ⟶ B ↦ g.hom x) fun _ _ ↦ rfl) n f

end TopRep
