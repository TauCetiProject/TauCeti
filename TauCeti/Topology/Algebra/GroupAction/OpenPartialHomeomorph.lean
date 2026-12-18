/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Partial homeomorphisms that are equivariant on an invariant source

Let a group `G` act on `X` and `Y`, and let `Φ` be an open partial homeomorphism from `X` to `Y`
whose source is `G`-invariant, as for the equivariant normal forms of the slice theorem. This file
reads such a `Φ` through orbit spaces.

* The invariant source of `Φ` is a `G`-invariant subset of `X`
  (`OpenPartialHomeomorph.sourceSubMulAction`).
* A map `f : X → Y` that is equivariant on an invariant subset `S` restricts to an equivariant map
  `S →[G] Y` (`SubMulAction.restrictMulActionHom`). For `f = Φ` and `S` inside the source of `Φ`
  this is a topological embedding (`OpenPartialHomeomorph.isEmbedding_restrictMulActionHom`), so
  it descends to an embedding of orbit spaces (`MulActionHom.isEmbedding_orbitRelQuotientMap`).
* For invariant subsets `Z` and `U` of `X` with `U` open, the orbits of `Z ∩ U` form an open subset
  of the orbit space of `Z` (`SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf`).
  This is `SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE` for a set that is only
  open relative to `Z`. For `U` the invariant source of `Φ`, it identifies the part of `Z / G` that
  `Φ` sees with an open subset of `Z / G`.
-/

public section

open Topology

namespace SubMulAction

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The restriction of a map `f : X → Y` to a `G`-invariant subset `S` of `X` on which `f` is
equivariant, as an equivariant map `S →[G] Y`. -/
def restrictMulActionHom (S : SubMulAction G X) (f : X → Y)
    (hf : ∀ g : G, ∀ x ∈ S, f (g • x) = g • f x) : S →[G] Y where
  toFun x := f x
  map_smul' g x := hf g x x.property

@[simp]
theorem restrictMulActionHom_apply (S : SubMulAction G X) (f : X → Y)
    (hf : ∀ g : G, ∀ x ∈ S, f (g • x) = g • f x) (x : S) :
    S.restrictMulActionHom f hf x = f x :=
  (rfl)

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- **Orbits of the part of an invariant set in an open invariant set.** For invariant subsets `Z`
and `U` of `X` with `U` open, the map `(Z ∩ U) / G → Z / G` of orbit spaces induced by the
inclusion is an open embedding. -/
theorem isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf (Z : SubMulAction G X)
    {U : SubMulAction G X} (hU : IsOpen (U : Set X)) :
    IsOpenEmbedding (inclusionOfLE (inf_le_left : Z ⊓ U ≤ Z)).orbitRelQuotientMap := by
  refine MulActionHom.isOpenEmbedding_orbitRelQuotientMap _ ?_ Function.surjective_id
  rw [coe_inclusionOfLE]
  refine IsOpenEmbedding.inclusion inf_le_left ?_
  -- Inside `Z`, the points of `Z ∩ U` are those lying in the open set `U`.
  convert hU.preimage continuous_subtypeVal using 1
  ext x
  exact and_iff_right x.property

end SubMulAction

namespace OpenPartialHomeomorph

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]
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
theorem isEmbedding_restrictMulActionHom [MulAction G Y] {S : SubMulAction G X}
    (hS : (S : Set X) ⊆ Φ.source) (hΦ : ∀ g : G, ∀ x ∈ S, Φ (g • x) = g • Φ x) :
    IsEmbedding (S.restrictMulActionHom Φ hΦ) :=
  Φ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hS)

end OpenPartialHomeomorph
