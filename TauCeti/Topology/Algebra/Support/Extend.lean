/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support

/-!
# Extension from a compact space

Extending any function by `1` (or by `0`) along a continuous map from a compact space into an
`R1Space` gives a function with compact multiplicative support (or compact support), since its
support lies in the compact range of the map, whose closure is compact in an `R1Space`. Unlike
Mathlib's `HasCompactMulSupport.extend_one`, this needs no support hypothesis on the extended
function and only an `R1Space` codomain.

## Main results

* `Continuous.hasCompactMulSupport_extend_one_of_compactSpace`,
  `Continuous.hasCompactSupport_extend_zero_of_compactSpace`: extension along a continuous map
  from a compact space into an `R1Space` has compact (multiplicative) support.
-/

public section

/-- Extension by `1` along a continuous map from a compact space into an `R1Space` has compact
multiplicative support. -/
@[to_additive /-- Extension by `0` along a continuous map from a compact space into an `R1Space`
has compact support. -/]
theorem Continuous.hasCompactMulSupport_extend_one_of_compactSpace {X Y M : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [R1Space Y] [One M] {e : X → Y}
    (he : Continuous e) (g : X → M) : HasCompactMulSupport (Function.extend e g 1) :=
  .of_mulSupport_subset_isCompact (_root_.isCompact_range he)
    (Function.mulSupport_extend_one_subset.trans (Set.image_subset_range _ _))
