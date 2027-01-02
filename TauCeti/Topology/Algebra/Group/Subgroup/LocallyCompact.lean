/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.IsUniformGroup.Defs

/-!
# Locally compact subgroups

For subgroups `H` and `K` of a group with a topology, `H.subgroupOf K` is the intersection `H ⊓ K`,
as a subgroup of `K`. If `H` is locally compact and `K` is closed, it is locally compact. For
`H ≤ K` no assumption on `K` is needed (`Subgroup.locallyCompactSpace_subgroupOf`).

A weakly locally compact subgroup `H` of a topological group `G` is complete, so a family in `H`
that converges in `G` converges in `H`, and the intersection of `H` with a closed compact subset of
`G` is compact. If `G` is Hausdorff, `H` is closed and both statements are immediate. Here no
separation axiom is assumed, and `H` need not be closed.

## Main results

* `Subgroup.locallyCompactSpace_subgroupOf_of_isClosed`: if `H` is locally compact and `K` is
  closed, `H.subgroupOf K` is locally compact.
* `Subgroup.exists_tendsto_of_tendsto_coe`: a family in a weakly locally compact subgroup that
  converges in the group converges in the subgroup.
* `Subgroup.isCompact_preimage_coe`: the intersection of a weakly locally compact subgroup with a
  closed compact set is compact, as a subset of the subgroup.

There are additive versions.
-/

public section

open Filter Topology

namespace Subgroup

/-- If `H` is a locally compact subgroup and `K` is a closed subgroup, the intersection of `H` and
`K` is locally compact, as a subgroup of `K`. -/
@[to_additive /-- If `H` is a locally compact additive subgroup and `K` is a closed additive
subgroup, the intersection of `H` and `K` is locally compact, as an additive subgroup of `K`. -/]
theorem locallyCompactSpace_subgroupOf_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} [LocallyCompactSpace H] (hK : IsClosed (K : Set G)) :
    LocallyCompactSpace (H.subgroupOf K) := by
  -- The intersection is a closed subset of `H`.
  let f : H.subgroupOf K → H := fun u ↦ ⟨u, u.property⟩
  have hf : IsClosedEmbedding f := by
    refine ⟨⟨?_, fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : H ↦ (u : G)) h))⟩, ?_⟩
    · exact IsInducing.subtypeVal.of_comp_iff.1
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing fun
          u : H.subgroupOf K ↦ (u : G))
    · have hr : Set.range f = Subtype.val ⁻¹' (K : Set G) :=
        Set.ext fun u ↦ ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.val.property,
          fun hu ↦ ⟨⟨⟨u, hu⟩, u.property⟩, rfl⟩⟩
      exact hr ▸ hK.preimage continuous_subtypeVal
  exact hf.locallyCompactSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
  [WeaklyLocallyCompactSpace H]

/-- A family in a weakly locally compact subgroup `H` that converges in the ambient topological
group converges in `H`. The limit in `H` need not be the given limit if the group is not
Hausdorff. -/
@[to_additive /-- A family in a weakly locally compact additive subgroup `H` that converges in the
ambient topological additive group converges in `H`. The limit in `H` need not be the given limit if
the group is not Hausdorff. -/]
theorem exists_tendsto_of_tendsto_coe {ι : Type*} {l : Filter ι} {u : ι → H} {x : G}
    (hu : Tendsto (fun i ↦ (u i : G)) l (𝓝 x)) : ∃ y : H, Tendsto u l (𝓝 y) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨1, tendsto_bot⟩
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have : IsRightUniformGroup G := IsTopologicalGroup.isRightUniformGroup G
  let _ : UniformSpace H := IsTopologicalGroup.rightUniformSpace H
  have : IsRightUniformGroup H := IsTopologicalGroup.isRightUniformGroup H
  have : CompleteSpace H := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace H
  have hH : IsUniformInducing H.subtype :=
    MonoidHom.isUniformInducing_of_isInducing_right IsInducing.subtypeVal
  exact CompleteSpace.complete (hH.cauchy_map_iff.1 (Filter.map_map (m := u) ▸ hu.cauchy_map))

/-- The intersection of a weakly locally compact subgroup with a closed compact subset of the
ambient topological group is compact, as a subset of the subgroup. -/
@[to_additive /-- The intersection of a weakly locally compact additive subgroup with a closed
compact subset of the ambient topological additive group is compact, as a subset of the additive
subgroup. -/]
theorem isCompact_preimage_coe {s : Set G} (hs : IsCompact s) (hsc : IsClosed s) :
    IsCompact ((↑) ⁻¹' s : Set H) := by
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun u hu ↦ ?_
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.1 hs (u.map ((↑) : H → G)) hu
  obtain ⟨y, hy⟩ := H.exists_tendsto_of_tendsto_coe (l := (u : Filter H)) (u := id) (x := x) hx
  exact ⟨y, (hsc.preimage continuous_subtypeVal).mem_of_tendsto hy hu, hy⟩

end Subgroup
