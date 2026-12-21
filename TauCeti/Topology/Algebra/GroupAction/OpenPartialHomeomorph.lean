/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.GroupTheory.GroupAction.SubMulAction

/-!
# Partial homeomorphisms that are equivariant on an invariant source

Let a group `G` act on `X` and `Y`, and let `Φ` be an open partial homeomorphism from `X` to `Y`
whose source is `G`-invariant, as for the equivariant normal forms of the slice theorem. This file
reads such a `Φ` through orbit spaces.

* The invariant source of `Φ` is an open `G`-invariant subset of `X`
  (`OpenPartialHomeomorph.sourceSubMulAction`). Together with
  `SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf`, this identifies the part of
  the orbit space `Z / G` of an invariant subset `Z` that `Φ` sees with an open subset of `Z / G`.
* On an invariant subset `S` of its source on which `Φ` is equivariant, the restriction
  `SubMulAction.restrictMulActionHom` of `Φ` is a topological embedding
  (`OpenPartialHomeomorph.isEmbedding_restrictMulActionHom`), so it descends to an embedding of
  orbit spaces (`MulActionHom.isEmbedding_orbitRelQuotientMap`).
* If `Φ` is equivariant on its invariant source, then its target is invariant and its inverse is
  equivariant on the target (`PartialEquiv.smul_mem_target`, `PartialEquiv.symm_smul`). These
  only concern the underlying partial equivalence.
-/

public section

open Topology

namespace OpenPartialHomeomorph

variable {G X Y : Type*} [SMul G X] [TopologicalSpace X] [TopologicalSpace Y]
  (Φ : OpenPartialHomeomorph X Y)

/-- The source of an open partial homeomorphism `Φ`, when it is `G`-invariant, as a `G`-invariant
subset of `X`. -/
def sourceSubMulAction (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source) : SubMulAction G X where
  carrier := Φ.source
  smul_mem' g _ hx := h g _ hx

@[simp]
theorem coe_sourceSubMulAction (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source) :
    (Φ.sourceSubMulAction h : Set X) = Φ.source :=
  (rfl)

@[simp]
theorem mem_sourceSubMulAction {h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source} {x : X} :
    x ∈ Φ.sourceSubMulAction h ↔ x ∈ Φ.source :=
  Iff.rfl

/-- The source of `Φ` is open, as an invariant subset of `X`. -/
theorem isOpen_sourceSubMulAction (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source) :
    IsOpen (Φ.sourceSubMulAction h : Set X) :=
  Φ.open_source

/-- On an invariant subset `S` of its source on which it is equivariant, an open partial
homeomorphism restricts to an equivariant topological embedding `S →[G] Y`. -/
theorem isEmbedding_restrictMulActionHom [SMul G Y] {S : SubMulAction G X}
    (hS : (S : Set X) ⊆ Φ.source) (hΦ : ∀ g : G, ∀ x ∈ S, Φ (g • x) = g • Φ x) :
    IsEmbedding (S.restrictMulActionHom Φ hΦ) := by
  convert Φ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hS) using 1
  ext x
  exact S.restrictMulActionHom_apply Φ hΦ x

end OpenPartialHomeomorph

namespace PartialEquiv

variable {G X Y : Type*} [SMul G X] [SMul G Y] {Φ : PartialEquiv X Y}
  (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
include h

/-- The target of a partial equivalence which is equivariant on its invariant source is
invariant. -/
theorem smul_mem_target (g : G) {y : Y} (hy : y ∈ Φ.target) : g • y ∈ Φ.target := by
  rw [← Φ.right_inv hy, ← (h g _ (Φ.map_target hy)).2]
  exact Φ.map_source (h g _ (Φ.map_target hy)).1

/-- The inverse of a partial equivalence which is equivariant on its invariant source is
equivariant on the target. -/
theorem symm_smul (g : G) {y : Y} (hy : y ∈ Φ.target) : Φ.symm (g • y) = g • Φ.symm y := by
  rw [← Φ.right_inv hy, ← (h g _ (Φ.map_target hy)).2, Φ.left_inv (h g _ (Φ.map_target hy)).1,
    Φ.left_inv (Φ.map_target hy)]

end PartialEquiv
