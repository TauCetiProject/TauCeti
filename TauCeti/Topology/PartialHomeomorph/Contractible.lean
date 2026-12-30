/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Contractible sets in the source of a chart

A partial homeomorphism carries contractible subsets of its source to contractible sets
(`PartialHomeomorph.contractibleSpace_image`). For the inverse of a chart of a manifold this gives
contractible subsets of the manifold from convex subsets of the target, such as closed balls.
The analogous statement for simply connected sets is `PartialHomeomorph.isSimplyConnected_image`.
-/

public section

/-- The image under a partial homeomorphism `φ` of a contractible subset of the source of `φ` is
contractible. -/
theorem PartialHomeomorph.contractibleSpace_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : PartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source)
    [ContractibleSpace S] : ContractibleSpace (φ '' S) :=
  (φ.homeomorphOfImageSubsetSource hS rfl).symm.contractibleSpace
