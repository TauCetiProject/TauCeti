/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sets.Closeds

/-!
# Clopen subsets: membership, compactness and preimages

This file describes membership in the Boolean combinations of clopen subsets and in the open subset
underlying a clopen subset, supplies the compact-space instance on a clopen subset of a compact
space and defines the pullback `TopologicalSpace.Clopens.comap` of a clopen subset along a
continuous map. Bijective pullback preserves and reflects connectedness.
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

/-- Every point lies in the clopen subset `⊤`. -/
@[simp]
theorem mem_top {X : Type*} [TopologicalSpace X] (x : X) : x ∈ (⊤ : Clopens X) :=
  Set.mem_univ x

/-- No point lies in the clopen subset `⊥`. -/
@[simp]
theorem mem_bot {X : Type*} [TopologicalSpace X] {x : X} : x ∈ (⊥ : Clopens X) ↔ False :=
  Iff.rfl

/-- Membership in the intersection of two clopen subsets. -/
@[simp]
theorem mem_inf {X : Type*} [TopologicalSpace X] {s t : Clopens X} {x : X} :
    x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t :=
  Iff.rfl

/-- Membership in the union of two clopen subsets. -/
@[simp]
theorem mem_sup {X : Type*} [TopologicalSpace X] {s t : Clopens X} {x : X} :
    x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t :=
  Iff.rfl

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

/-- A continuous map inducing a bijection on clopens preserves and reflects connectedness. -/
theorem connectedSpace_iff_of_comap_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : C(Y, X))
    (h : Function.Bijective (comap φ)) : ConnectedSpace Y ↔ ConnectedSpace X := by
  rw [connectedSpace_iff_clopen, connectedSpace_iff_clopen]
  refine ⟨fun ⟨⟨y⟩, hy⟩ ↦ ⟨⟨φ y⟩, fun U hU ↦ ?_⟩, fun ⟨⟨x⟩, hx⟩ ↦ ?_⟩
  · let W : Clopens X := ⟨U, hU⟩
    rcases hy _ (comap φ W).isClopen with e | e
    · have eq : W = ⊥ := h.1 (Clopens.ext (by rw [comap_bot, coe_bot]; exact e))
      left
      simpa only [W, coe_mk, coe_bot] using congrArg (fun V : Clopens X ↦ (V : Set X)) eq
    · have eq : W = ⊤ := h.1 (Clopens.ext (by rw [comap_top, coe_top]; exact e))
      right
      simpa only [W, coe_mk, coe_top] using congrArg (fun V : Clopens X ↦ (V : Set X)) eq
  · refine ⟨?_, fun U hU ↦ ?_⟩
    · by_contra hn
      have eq : (⊤ : Clopens X) = ⊥ := h.1 (Clopens.ext (Set.ext fun y ↦ (hn ⟨y⟩).elim))
      have he := congrArg (fun V : Clopens X ↦ (V : Set X)) eq
      rw [coe_top, coe_bot] at he
      exact Set.notMem_empty x (he ▸ Set.mem_univ x)
    · obtain ⟨V, e⟩ := h.2 ⟨U, hU⟩
      have he : φ ⁻¹' (V : Set X) = U :=
        (coe_comap φ V).symm.trans
          ((congrArg (fun W : Clopens Y ↦ (W : Set Y)) e).trans (coe_mk U hU))
      rcases hx _ V.isClopen with hv | hv
      · rw [hv, Set.preimage_empty] at he
        exact Or.inl he.symm
      · rw [hv, Set.preimage_univ] at he
        exact Or.inr he.symm

end TopologicalSpace.Clopens
