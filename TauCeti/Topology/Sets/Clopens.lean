/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sets.Closeds

/-!
# Clopen subsets: membership, compactness and preimages

This file describes membership in the complement of a clopen subset and in the open subset
underlying a clopen subset, supplies the compact-space instance on a clopen subset of a compact
space and defines the pullback `TopologicalSpace.Clopens.comap` of a clopen subset along a
continuous map.
-/

public section

open TopologicalSpace

namespace TopologicalSpace.Clopens

/-- The open subset underlying a clopen subset has the same points. -/
@[simp]
theorem mem_toOpens_iff {X : Type*} [TopologicalSpace X] {s : Clopens X} {x : X} :
    x ∈ s.toOpens ↔ x ∈ s :=
  Iff.rfl

/-- Membership in the complement of a clopen subset. -/
@[simp]
theorem mem_compl_iff {X : Type*} [TopologicalSpace X] {s : Clopens X} {x : X} :
    x ∈ sᶜ ↔ x ∉ s :=
  Iff.rfl

/-- Membership in the open subset underlying the complement of a clopen subset. -/
theorem mem_compl_toOpens_iff {X : Type*} [TopologicalSpace X] {s : Clopens X} {x : X} :
    x ∈ sᶜ.toOpens ↔ x ∉ s :=
  mem_toOpens_iff.trans mem_compl_iff

/-- A clopen subset of a compact space is compact. -/
instance instCompactSpace [TopologicalSpace X] [CompactSpace X] (s : Clopens X) : CompactSpace s :=
  isCompact_iff_compactSpace.mp s.isClosed.isCompact

/-- The preimage of a clopen subset along a continuous map, as a clopen subset. -/
def comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(Y, X)) (U : Clopens X) : Clopens Y :=
  ⟨g ⁻¹' U, U.isClopen.preimage g.continuous⟩

/-- The underlying set of `Clopens.comap g U` is `g ⁻¹' U`. -/
@[simp]
theorem coe_comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(Y, X)) (U : Clopens X) :
    (comap g U : Set Y) = g ⁻¹' U :=
  (rfl)

/-- Membership in `Clopens.comap g U` is membership of `g y` in `U`. -/
@[simp]
theorem mem_comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : C(Y, X)} {U : Clopens X} {y : Y} :
    y ∈ comap g U ↔ g y ∈ U :=
  Iff.rfl

@[simp]
theorem comap_id {X : Type*} [TopologicalSpace X] (U : Clopens X) :
    comap (ContinuousMap.id X) U = U :=
  Clopens.ext Set.preimage_id

@[simp]
theorem comap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, X)) (h : C(Z, Y)) (U : Clopens X) :
    comap (g.comp h) U = comap h (comap g U) :=
  Clopens.ext Set.preimage_comp

@[simp]
theorem comap_top {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y, X)) :
    comap g ⊤ = ⊤ :=
  Clopens.ext Set.preimage_univ

@[simp]
theorem comap_bot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y, X)) :
    comap g ⊥ = ⊥ :=
  Clopens.ext Set.preimage_empty

@[simp]
theorem comap_inf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y, X))
    (U V : Clopens X) :
    comap g (U ⊓ V) = comap g U ⊓ comap g V :=
  Clopens.ext Set.preimage_inter

@[simp]
theorem comap_sup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y, X))
    (U V : Clopens X) :
    comap g (U ⊔ V) = comap g U ⊔ comap g V :=
  Clopens.ext Set.preimage_union

@[simp]
theorem comap_compl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y, X))
    (U : Clopens X) :
    comap g Uᶜ = (comap g U)ᶜ :=
  Clopens.ext Set.preimage_compl

end TopologicalSpace.Clopens
