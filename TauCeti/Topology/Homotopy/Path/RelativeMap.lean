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

* `Path.homotopic_iff_toContinuousMap_homotopicRel` expresses path homotopy as continuous-map
  homotopy relative to the endpoints of the parameter interval.
* `Path.toContinuousMap_cast_map` identifies the continuous map of a mapped and cast path with
  the corresponding composite.
-/

public section

open Set
open scoped unitInterval

namespace Path

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X}

/-- Path homotopy is homotopy of the underlying continuous maps relative to `{0, 1}`.
Both relations express nonemptiness of `Path.Homotopy`, which is defined using
`ContinuousMap.HomotopyRel` on those two points. -/
theorem homotopic_iff_toContinuousMap_homotopicRel {α β : Path a b} :
    α.Homotopic β ↔ α.toContinuousMap.HomotopicRel β.toContinuousMap ({0, 1} : Set I) :=
  Iff.rfl

/-- Mapping a path by a continuous map and casting its endpoints gives the underlying
continuous map obtained by composing with the original path. -/
theorem toContinuousMap_cast_map (α : Path a b) (f : C(X, Y))
    {a' b' : Y} (ha : a' = f a) (hb : b' = f b) :
    ((α.map f.continuous).cast ha hb).toContinuousMap = f.comp α.toContinuousMap := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [coe_toContinuousMap, cast_coe, map_coe, ContinuousMap.comp_apply, Function.comp_apply]

/-- If `f` and `g` are homotopic relative to `S`, their images of a path whose endpoints
are in `S` are homotopic relative to the common endpoints. -/
theorem homotopic_map_of_homotopicRel (α : Path a b) {f g : C(X, Y)} {S : Set X}
    (H : f.HomotopicRel g S) (ha : a ∈ S) (hb : b ∈ S) :
    (α.map f.continuous).Homotopic
      ((α.map g.continuous).cast (H.fst_eq_snd ha) (H.fst_eq_snd hb)) := by
  have hMap : (α.map f.continuous).toContinuousMap = f.comp α.toContinuousMap := by
    simpa only [cast_rfl_rfl] using α.toContinuousMap_cast_map f rfl rfl
  rw [homotopic_iff_toContinuousMap_homotopicRel, hMap, toContinuousMap_cast_map]
  refine (H.precomp α.toContinuousMap).mono (pair_subset_iff.2 ?_)
  simpa only [mem_preimage, coe_toContinuousMap, α.source, α.target] using And.intro ha hb

end Path
