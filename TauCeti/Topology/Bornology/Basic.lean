/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bornology.Basic

/-!
# Bounded sets in an unbounded space

When the cobounded filter is nontrivial, that is, when the whole space is not bounded, a bounded
set has a nonempty complement (`Bornology.IsBounded.nonempty_compl`). This applies to every
nontrivial real normed space (`RealNormedSpace.cobounded_neBot`), so a bounded open set there has a
point outside it to measure distances to.
-/

public section

namespace Bornology

/-- A bounded set has a nonempty complement when the whole space is not bounded, for instance in a
nontrivial real normed space. -/
theorem IsBounded.nonempty_compl {α : Type*} [Bornology α] [(cobounded α).NeBot] {s : Set α}
    (hs : IsBounded s) : sᶜ.Nonempty :=
  Filter.nonempty_of_mem (isBounded_def.1 hs)

end Bornology
