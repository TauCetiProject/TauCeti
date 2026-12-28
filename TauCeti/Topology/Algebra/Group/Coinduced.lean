/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.GroupTopology

/-!
# The universal property of the coinduced group topology

For a map `f : X → G` from a topological space to a group, Mathlib's `GroupTopology.coinduced f` is
the finest group topology on `G` for which `f` is continuous. It is in general strictly coarser
than the coinduced topology, for which multiplication need not be continuous. This file records its
universal property: a group topology on `G` makes `f` continuous exactly when it is coarser
(`GroupTopology.coinduced_le_iff`), and a homomorphism from `G` to a topological group is
continuous exactly when its composite with `f` is (`GroupTopology.continuous_coinduced_dom`).

Applied to the map out of a disjoint union `Σ i, S i` of subgroups of `G`, each with a topology,
this is the inductive limit of the `S i` in the category of topological groups.

## References

* N. Tatsuuma, H. Shimomura and T. Hirai, *On group topologies and unitary representations of
  inductive limits of topological groups and the case of the group of diffeomorphisms*, J. Math.
  Kyoto Univ. 38 (1998), 551–578.
-/

public section

open scoped Topology

namespace GroupTopology

variable {X G : Type*} [TopologicalSpace X] [Group G] {f : X → G}

/-- A group topology on `G` is coarser than the coinduced group topology exactly when it makes the
generating map continuous. Topologies are ordered in Lean by reverse fineness. -/
@[to_additive /-- An additive group topology on `G` is coarser than the coinduced additive group
topology exactly when it makes the generating map continuous. Topologies are ordered in Lean by
reverse fineness. -/]
theorem coinduced_le_iff {t : GroupTopology G} :
    coinduced f ≤ t ↔ Continuous[_, t.toTopologicalSpace] f :=
  ⟨fun h ↦ continuous_le_rng (toTopologicalSpace_le.2 h) (coinduced_continuous f),
    fun h ↦ sInf_le (continuous_iff_coinduced_le.1 h)⟩

/-- **The universal property of the coinduced group topology.** A homomorphism from `G` to a
topological group is continuous for the coinduced group topology exactly when its composite with
the generating map is continuous. -/
@[to_additive /-- **The universal property of the coinduced additive group topology.** A
homomorphism from `G` to a topological additive group is continuous for the coinduced additive
group topology exactly when its composite with the generating map is continuous. -/]
theorem continuous_coinduced_dom {A F : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [FunLike F G A] [MonoidHomClass F G A] (g : F) :
    Continuous[(coinduced f).toTopologicalSpace, _] g ↔ Continuous (g ∘ f) := by
  refine ⟨fun h ↦ by
    let := (coinduced f).toTopologicalSpace
    exact h.comp (coinduced_continuous f), fun h ↦ ?_⟩
  let t : GroupTopology G :=
    { toTopologicalSpace := .induced g inferInstance
      toIsTopologicalGroup := isTopologicalGroup_induced g }
  exact continuous_iff_le_induced.2 (toTopologicalSpace_le.2
    (coinduced_le_iff (t := t).2 (continuous_induced_rng.2 h)))

end GroupTopology
