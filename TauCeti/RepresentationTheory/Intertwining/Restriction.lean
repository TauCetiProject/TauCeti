/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Intertwining maps out of a restricted representation

Let `ρ` be a representation of a monoid `G`, let `φ : M →* G` be a homomorphism of monoids, and let
`σ` be a representation of `M`. An intertwining map `l` from the restriction `ρ.comp φ` to `σ` is a
linear map with `l (ρ (φ m) v) = σ m (l v)`. The projection of `ρ` to a Jacquet module is such a
map, with `φ` the inclusion of a Levi subgroup. For the inclusion of an arbitrary subgroup, see also
`TauCeti.RepresentationTheory.Intertwining.Subgroup`.

## Main results

* `Representation.IntertwiningMap.apply_map_apply`: `l (ρ (φ m) v) = σ m (l v)`.
-/

public section

namespace Representation.IntertwiningMap

/-- An intertwining map `l` out of the restriction of `ρ` along `φ : M →* G` satisfies
`l (ρ (φ m) v) = σ m (l v)`. This is `Representation.IntertwiningMap.isIntertwining` with the action
of `M` on the source written through `ρ`. -/
theorem apply_map_apply {A G M V W : Type*} [Semiring A] [Monoid G] [Monoid M] [AddCommMonoid V]
    [Module A V] [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {φ : M →* G}
    {σ : Representation A M W} (l : IntertwiningMap (ρ.comp φ) σ) (m : M) (v : V) :
    l (ρ (φ m) v) = σ m (l v) :=
  -- The restriction `ρ.comp φ` sends `m` to `ρ (φ m)` by definition.
  l.isIntertwining _ _ m v

end Representation.IntertwiningMap
