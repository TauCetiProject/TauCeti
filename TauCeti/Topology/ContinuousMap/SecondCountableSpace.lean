/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Second countability of `C(X, Y)` for compact `X`

Mathlib shows that `C(X, Y)` with the compact-open topology is second countable when `X` is second
countable and locally compact. A compact space need not be locally compact unless it satisfies a
separation axiom; `ContinuousMap.secondCountableTopology_of_compactSpace` covers every compact
second-countable `X`, without separation assumptions, for regular second-countable `Y`.
-/

public section

open Filter Set Topology TopologicalSpace

namespace ContinuousMap

/-- If `X` is compact and second countable, with no separation assumption, and `Y` is regular and
second countable, then `C(X, Y)` is second countable in the compact-open topology. -/
theorem secondCountableTopology_of_compactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [SecondCountableTopology X] [RegularSpace Y]
    [SecondCountableTopology Y] : SecondCountableTopology C(X, Y) :=
  secondCountableTopology
    ⟨closure '' countableBasis X, (countable_countableBasis X).image closure,
      by rintro _ ⟨U, -, rfl⟩; exact isClosed_closure.isCompact,
      fun f V hV x hx ↦ by
        obtain ⟨W, hW_nhds, hW_closed, hWV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hx)
        obtain ⟨U, hU, hxU, hUW⟩ := (isBasis_countableBasis X).mem_nhds_iff.1
          (f.continuous.continuousAt.preimage_mem_nhds hW_nhds)
        exact ⟨closure U, mem_image_of_mem closure hU,
          mem_of_superset ((isOpen_of_mem_countableBasis hU).mem_nhds hxU) subset_closure,
          (closure_minimal hUW (hW_closed.preimage f.continuous)).trans (preimage_mono hWV)⟩⟩

end ContinuousMap
