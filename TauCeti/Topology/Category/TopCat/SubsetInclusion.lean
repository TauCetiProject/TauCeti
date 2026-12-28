/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The inclusion of a subset as a morphism of `TopCat`

For a subset `S` of a topological space `X : TopCat`, `TopCat.subsetInclusion S : TopCat.of S ⟶ X`
is the inclusion `Subtype.val`, as a morphism of `TopCat`.

## Implementation notes

The morphism agrees with `TopCat.ofHom (ContinuousMap.subtypeVal S)` by definition, but it is an
`abbrev` whose target is `X` itself rather than `TopCat.of X`. Its value at `⟨x, hx⟩` therefore
unfolds to `x` at reducible transparency. Statements about the twisted local homology of `S` at a
point `⟨x, hx⟩` and of `X` at `x` need that unfolding to be rewritten into each other; for
`ContinuousMap.subtypeVal`, which is not reducible, those rewrites fail.
-/

public section

universe u

namespace TopCat

/-- The inclusion of a subset `S` of `X`, as a morphism `TopCat.of S ⟶ X` of `TopCat`. -/
abbrev subsetInclusion {X : TopCat.{u}} (S : Set X) : of S ⟶ X :=
  ofHom ⟨Subtype.val, continuous_subtypeVal⟩

end TopCat
