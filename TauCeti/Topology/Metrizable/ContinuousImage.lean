/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Maps.Proper.SecondCountable

/-!
# Metrizability of continuous images of compact spaces

A Hausdorff space that is a continuous image of a compact, second-countable space is metrizable
(`Continuous.metrizableSpace`). A compact metrizable space is second-countable, so in particular a
Hausdorff continuous image of a compact metrizable space is metrizable.

None of the three assumptions on the spaces can be dropped. A countable Hausdorff space need not be
first-countable, and it is a continuous image of a countable discrete space, which is
second-countable. The square `[0, 1]²` with the topology of the lexicographic order is compact and
Hausdorff, but not metrizable. And the indiscrete space with two points is a continuous image of
`[0, 1]`.

## References

* S. Willard, *General Topology*, Addison-Wesley, 1970, §23.
-/

public section

open TopologicalSpace

/-- A Hausdorff space that is a continuous image of a compact, second-countable space, for instance
of a compact metrizable space, is metrizable. -/
theorem Continuous.metrizableSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [SecondCountableTopology X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : MetrizableSpace Y :=
  have := hsurj.compactSpace hf
  have := hf.isProperMap.secondCountableTopology hsurj
  inferInstance
