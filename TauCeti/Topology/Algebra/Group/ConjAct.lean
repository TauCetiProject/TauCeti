/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The topology of the conjugation-action copy of a group

The type synonym `ConjAct G`, through which a group `G` acts by conjugation, carries the topology of
`G`. It is a topological group when `G` is, and compact when `G` is.

## Main results

* `TauCeti.instTopologicalSpaceConjAct`: the topology of `ConjAct G`.
* `TauCeti.instIsTopologicalGroupConjAct`: `ConjAct G` is a topological group when `G` is.
* `TauCeti.instCompactSpaceConjAct`: `ConjAct G` is compact when `G` is.
-/

public section

namespace TauCeti

variable {G : Type*} [topG : TopologicalSpace G]

/-- The conjugation-action copy of a topological space carries the original topology. -/
instance instTopologicalSpaceConjAct : TopologicalSpace (ConjAct G) := topG

/-- The conjugation-action copy of a topological group is a topological group. -/
instance instIsTopologicalGroupConjAct [Group G] [IsTopologicalGroup G] :
    IsTopologicalGroup (ConjAct G) :=
  -- The topology and the group law of `ConjAct G` are by definition those of `G`.
  inferInstanceAs (IsTopologicalGroup G)

/-- The conjugation-action copy of a compact space is compact. -/
instance instCompactSpaceConjAct [CompactSpace G] : CompactSpace (ConjAct G) :=
  inferInstanceAs (CompactSpace G)

end TauCeti
