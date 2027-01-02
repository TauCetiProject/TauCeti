/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact groups and compact subsets of topological groups

In a compact `T₁` group whose multiplication is jointly continuous, inversion is continuous, so the
group is a topological group. The graph of inversion is the preimage of `1` under multiplication,
which is closed because points are closed, and Mathlib's closed graph criterion
`continuous_of_isClosed_graph` turns a closed graph into a compact space into continuity.

So a compact, totally disconnected group with continuous multiplication, such as the total group of
a profinite extension, is a profinite group without asking separately that inversion be
continuous: a totally disconnected space is `T₁` (`TotallyDisconnectedSpace.t1Space`).

## Main results

* `IsTopologicalGroup.of_compactSpace` / `IsTopologicalAddGroup.of_compactSpace`: a compact `T₁`
  group with continuous multiplication is a topological group.
* `Subgroup.exists_subset_of_isCompact` / `AddSubgroup.exists_subset_of_isCompact`: a compact subset
  of a directed union of relatively open subgroups is contained in one of them.
-/

public section

/-- **A compact `T₁` group with continuous multiplication is a topological group.** The graph of
inversion is the preimage of the closed point `1` under multiplication, and a map into a compact
space with closed graph is continuous. -/
@[to_additive /-- **A compact `T₁` additive group with continuous addition is a topological
additive group.** The graph of negation is the preimage of the closed point `0` under addition, and
a map into a compact space with closed graph is continuous. -/]
theorem IsTopologicalGroup.of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G] [T1Space G] : IsTopologicalGroup G where
  continuous_inv := by
    refine continuous_of_isClosed_graph ?_
    have h : (Inv.inv : G → G).graph = (fun p : G × G => p.1 * p.2) ⁻¹' {1} := by
      ext ⟨x, y⟩
      simp only [Function.mem_graph, Set.mem_preimage, Set.mem_singleton_iff,
        inv_eq_iff_mul_eq_one]
    rw [h]
    exact isClosed_singleton.preimage continuous_mul

/-- If the subgroup `N` is the directed union of subgroups `K i` that are open in `N`, then every
compact subset of `N` is contained in some `K i`. -/
@[to_additive /-- If the additive subgroup `N` is the directed union of additive subgroups `K i`
that are open in `N`, then every compact subset of `N` is contained in some `K i`. -/]
theorem Subgroup.exists_subset_of_isCompact {G κ : Type*} [Group G] [TopologicalSpace G]
    [Nonempty κ] {K : κ → Subgroup G} (hK : Directed (· ≤ ·) K) {N : Subgroup G}
    (hN : N = ⨆ i, K i) (hKo : ∀ i, IsOpen ((K i).subgroupOf N : Set N)) {S : Set G}
    (hS : IsCompact S) (hSN : S ⊆ N) : ∃ i, S ⊆ K i := by
  have hS' : IsCompact ((↑) ⁻¹' S : Set N) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hS (by simpa using hSN)
  obtain ⟨i, hi⟩ := hS'.elim_directed_cover (fun i ↦ ((K i).subgroupOf N : Set N)) hKo
    (fun n _ ↦ by
      simpa [Subgroup.mem_subgroupOf] using
        (Subgroup.mem_iSup_of_directed hK).1 (hN ▸ n.property))
    (hK.mono_comp (· ≤ ·) (g := fun H : Subgroup G ↦ (H.subgroupOf N : Set N))
      fun _ _ hij _ hn ↦ Subgroup.mem_subgroupOf.2 (hij (Subgroup.mem_subgroupOf.1 hn)))
  exact ⟨i, fun n hn ↦ Subgroup.mem_subgroupOf.1 (hi (a := ⟨n, hSN hn⟩) hn)⟩
