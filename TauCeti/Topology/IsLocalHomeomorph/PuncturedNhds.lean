/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Local homeomorphisms and punctured neighbourhoods

Near a point `x`, a local homeomorphism `f` is an open partial homeomorphism whose source contains
`x`, so it maps the punctured neighbourhood filter of `x` onto that of `f x`
(`IsLocalHomeomorphOn.map_nhdsNE_eq`, `IsLocalHomeomorph.map_nhdsNE_eq`), as an open partial
homeomorphism does on its source (`OpenPartialHomeomorph.map_nhdsNE_eq`) and an open embedding
does everywhere (`Topology.IsOpenEmbedding.map_nhdsNE_eq`). For instance, the projection of a space
onto its orbit space under a free, properly discontinuous action is a local homeomorphism, so it
maps punctured neighbourhoods into punctured neighbourhoods.
-/

public section

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- A local homeomorphism on `s` maps the punctured neighbourhood filter of a point of `s` onto
the punctured neighbourhood filter of its image. -/
theorem IsLocalHomeomorphOn.map_nhdsNE_eq {s : Set X} (hf : IsLocalHomeomorphOn f s) {x : X}
    (hx : x ∈ s) : map f (𝓝[≠] x) = 𝓝[≠] (f x) := by
  obtain ⟨e, hxe, rfl⟩ := hf x hx
  exact e.map_nhdsNE_eq hxe

/-- A local homeomorphism maps the punctured neighbourhood filter of a point onto the punctured
neighbourhood filter of its image. -/
theorem IsLocalHomeomorph.map_nhdsNE_eq (hf : IsLocalHomeomorph f) (x : X) :
    map f (𝓝[≠] x) = 𝓝[≠] (f x) :=
  (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hf).map_nhdsNE_eq (Set.mem_univ x)
