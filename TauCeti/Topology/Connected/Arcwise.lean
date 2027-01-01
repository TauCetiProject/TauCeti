/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.Path.LoopCancellation

/-!
# Arcwise connectedness

In a Hausdorff space, any two distinct points that are joined by a path are joined by an *arc*, that
is, by an injective path. So a path-connected Hausdorff space is arcwise connected, and a locally
path-connected one has arbitrarily small arcwise connected neighbourhoods. As elsewhere, arcs are
given by injective paths and no predicate is introduced for them. Since no arc joins a point to
itself, the two points are always assumed to be distinct.

Each statement applies `Path.exists_injective_path_range_subset`, that a path in a Hausdorff space
contains an arc between its ends, to a path supplied by the hypothesis.

A separation hypothesis is needed: in the line with two origins, the two origins are joined by a
path but by no arc (`Path.not_injective_lineWithTwoOrigins`, in
`TauCeti.Examples.Topology.DoubledOrigin.Path`).

## Main declarations

* `Joined.exists_injective_path`, `JoinedIn.exists_injective_path`: points joined by a path, or by a
  path in a set, are joined by an arc, or by an arc in that set.
* `PathConnectedSpace.exists_injective_path`: a path-connected Hausdorff space is arcwise connected.
* `PathConnectedSpace.exists_injective_path_range_eq_univ`: a path-connected Hausdorff space in
  which no proper closed connected subset contains two given distinct points is an arc between them.
* `LocallyPathConnectedSpace.exists_isOpen_forall_exists_injective_path`: a locally path-connected
  Hausdorff space has arbitrarily small arcwise connected open neighbourhoods.
* `IsOpen.exists_injective_path_of_isConnected`: a connected open subset of a locally path-connected
  Hausdorff space is arcwise connected.

## References

* S. Willard, *General Topology*, Addison-Wesley, 1970, Corollary 31.6.
-/

public section

open Function Set Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

/-- Distinct points of a Hausdorff space that are joined by a path in a set `F` are joined by an
injective path in `F`. -/
theorem JoinedIn.exists_injective_path {F : Set X} (h : JoinedIn F x y) (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ ∧ range γ ⊆ F := by
  obtain ⟨γ, hγ, hγF⟩ := h.somePath.exists_injective_path_range_subset hxy
  exact ⟨γ, hγ, hγF.trans (range_subset_iff.2 h.somePath_mem)⟩

/-- Distinct points of a Hausdorff space that are joined by a path are joined by an injective
path. -/
theorem Joined.exists_injective_path (h : Joined x y) (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ :=
  (h.somePath.exists_injective_path_range_subset hxy).imp fun _ ↦ And.left

/-- **A path-connected Hausdorff space is arcwise connected.** -/
theorem PathConnectedSpace.exists_injective_path [PathConnectedSpace X] (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ :=
  (PathConnectedSpace.joined x y).exists_injective_path hxy

/-- A path-connected Hausdorff space that is irreducible between two distinct points, in the sense
that no proper closed preconnected subset contains both, is an arc with these ends. -/
theorem PathConnectedSpace.exists_injective_path_range_eq_univ [PathConnectedSpace X] (hxy : x ≠ y)
    (h : ∀ k : Set X, IsClosed k → IsPreconnected k → x ∈ k → y ∈ k → k = univ) :
    ∃ γ : Path x y, Injective γ ∧ range γ = univ := by
  obtain ⟨γ, hγ⟩ := PathConnectedSpace.exists_injective_path hxy
  exact ⟨γ, hγ, h _ (isCompact_range γ.continuous).isClosed (isPreconnected_range γ.continuous)
    γ.source_mem_range γ.target_mem_range⟩

/-- In a locally path-connected Hausdorff space every point has arbitrarily small open
neighbourhoods any two distinct points of which are joined by an injective path inside the
neighbourhood. -/
theorem LocallyPathConnectedSpace.exists_isOpen_forall_exists_injective_path
    [LocallyPathConnectedSpace X] {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, ∀ z ∈ V, y ≠ z →
      ∃ γ : Path y z, Injective γ ∧ range γ ⊆ V :=
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  ⟨pathComponentIn (interior U) x, isOpen_interior.pathComponentIn x, mem_pathComponentIn_self hx,
    pathComponentIn_subset.trans interior_subset, fun y hy z hz hyz ↦
      ((isPathConnected_pathComponentIn hx).joinedIn y hy z hz).exists_injective_path hyz⟩

/-- **A connected open subset of a locally path-connected Hausdorff space is arcwise connected**:
any two of its distinct points are joined by an injective path inside it. -/
theorem IsOpen.exists_injective_path_of_isConnected [LocallyPathConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ γ : Path x y, Injective γ ∧ range γ ⊆ U :=
  ((hU.isConnected_iff_isPathConnected.1 hc).joinedIn x hx y hy).exists_injective_path hxy
