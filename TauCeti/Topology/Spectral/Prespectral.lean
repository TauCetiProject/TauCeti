/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.InductiveDimension.Classes

/-!
# Locally compact zero-dimensional spaces are prespectral

A space is *prespectral* when its compact open sets form a basis of the topology. A locally compact
zero-dimensional space is prespectral: inside a compact neighbourhood of a point, the point has a
clopen neighbourhood, which is compact as a closed subset of a compact set. In particular this
applies to *l-spaces* (Hausdorff, locally compact and totally disconnected), the spaces of `p`-adic
representation theory.

## Main results

* `PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace`: locally compact
  zero-dimensional spaces are prespectral.
* `TopologicalSpace.CompactOpens.isBasis_range_toOpens`: in a prespectral space, the opens
  underlying compact open sets form a basis.
* `TopologicalSpace.CompactOpens.isBasis_range_toOpens_of_locallyCompactSpace`: the same basis
  statement for a locally compact zero-dimensional space.
-/

public section

open Set Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- A locally compact zero-dimensional space is prespectral: its compact open sets form a basis. -/
theorem PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] : PrespectralSpace X := by
  refine PrespectralSpace.of_isTopologicalBasis (B := {s : Set X | IsClopen s ∧ IsCompact s})
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.1.isOpen) fun x U hx hU => ?_)
    fun _ hs => hs.2
  obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU hx
  obtain ⟨s, hs, hxs, hsL⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxL
  exact ⟨s, ⟨hs, hL.of_isClosed_subset hs.isClosed (hsL.trans interior_subset)⟩, hxs,
    hsL.trans (interior_subset.trans hLU)⟩

namespace TopologicalSpace.CompactOpens

/-- In a prespectral space, the open sets underlying compact open sets form a basis of `Opens X`. -/
theorem isBasis_range_toOpens [PrespectralSpace X] :
    Opens.IsBasis (Set.range (CompactOpens.toOpens (α := X))) := by
  have hset : {U : Opens X | IsCompact (U : Set X)} =
      Set.range (CompactOpens.toOpens (α := X)) :=
    Set.ext fun W ↦ ⟨fun hW ↦ ⟨⟨⟨W, hW⟩, W.isOpen⟩, rfl⟩, fun ⟨U, hU⟩ ↦ hU ▸ U.isCompact⟩
  exact hset ▸ PrespectralSpace.isBasis_opens X

/-- In a locally compact zero-dimensional space, the open sets underlying compact open sets form a
basis of `Opens X`. -/
theorem isBasis_range_toOpens_of_locallyCompactSpace [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] :
    Opens.IsBasis (Set.range (CompactOpens.toOpens (α := X))) :=
  have := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace (X := X)
  isBasis_range_toOpens

/-- In a prespectral space, the compact open sets cover the whole space. -/
@[simp]
theorem iSup_toOpens_eq_top [PrespectralSpace X] :
    ⨆ U : CompactOpens X, U.toOpens = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨_, ⟨_, ⟨U, rfl⟩, rfl⟩, hxU, -⟩ :=
    isBasis_range_toOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact Opens.mem_iSup.mpr ⟨U, hxU⟩

end TopologicalSpace.CompactOpens
