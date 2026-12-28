/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Path images under relatively homotopic maps

`Path.homotopic_map_of_homotopicRel` restricts a relative homotopy of maps to a path whose
endpoints lie in the fixed set. Precomposing with the path gives a homotopy relative to the
preimage of that set, which contains the two endpoints of the parameter interval.
-/

public section

open Set

namespace Path

/-- If `f` and `g` are homotopic relative to `S`, their images of a path whose endpoints
are in `S` are homotopic relative to the common endpoints. -/
theorem homotopic_map_of_homotopicRel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} {S : Set X} (H : f.HomotopicRel g S)
    {a b : X} (α : Path a b) (ha : a ∈ S) (hb : b ∈ S) :
    (α.map f.continuous).Homotopic
      ((α.map g.continuous).cast (H.fst_eq_snd ha) (H.fst_eq_snd hb)) := by
  change (f.comp α.toContinuousMap).HomotopicRel (g.comp α.toContinuousMap) {0, 1}
  refine (H.precomp α.toContinuousMap).mono (pair_subset_iff.2 ?_)
  simpa only [mem_preimage, coe_toContinuousMap, α.source, α.target] using And.intro ha hb

end Path
