/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact support and proper maps

The composite `f ∘ g` of a function `f` with compact support and a proper map `g` has compact
support. No separation hypothesis is needed on either space, so this is not a case of
`HasCompactSupport.comp_cocompactMap`: Mathlib identifies proper maps with continuous cocompact maps
only for a Hausdorff, compactly generated codomain.

## Main results

* `HasCompactSupport.comp_isProperMap`, with multiplicative version
  `HasCompactMulSupport.comp_isProperMap`.
-/

public section

/-- The composite of a function with compact multiplicative support and a proper map has compact
multiplicative support. -/
@[to_additive /-- The composite of a compactly supported function and a proper map is compactly
supported. -/]
theorem HasCompactMulSupport.comp_isProperMap {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {f : Y → M} (hf : HasCompactMulSupport f) {g : X → Y}
    (hg : IsProperMap g) : HasCompactMulSupport (f ∘ g) :=
  (hg.isCompact_preimage hf).of_isClosed_subset (isClosed_mulTSupport _)
    (mulTSupport_comp_subset_preimage f hg.continuous)
