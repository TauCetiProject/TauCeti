/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Restricting an open partial homeomorphism to corresponding subsets

Let `e : X ⇀ Y` be an open partial homeomorphism, and let `s ⊆ X` and `t ⊆ Y` be nonempty subsets
which correspond under `e` (`OpenPartialHomeomorph.IsImage`): on the source of `e`, a point `x`
lies in `s` exactly when `e x` lies in `t`. Then `e` restricts to an open partial homeomorphism
`s ⇀ t` with source `s ∩ e.source` and target `t ∩ e.target` (`OpenPartialHomeomorph.subtypeMap`).

It is `OpenPartialHomeomorph.subtypeFst` without the second factor of the target.
-/

public section

noncomputable section

open Set

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)
  {s : Set X} {t : Set Y} [Nonempty s] [Nonempty t] (h : e.IsImage s t)

omit [Nonempty s] in
include h in
open Classical in
/-- On the source of `e`, a point of `s` is read in `t` without moving it. -/
private theorem coe_dite_eq {x : X} (hx : x ∈ e.source) (hxs : x ∈ s) :
    ((if hy : e x ∈ t then ⟨e x, hy⟩ else Classical.arbitrary t : t) : Y) = e x := by
  simp [(h.apply_mem_iff hx).2 hxs]

open Classical in
/-- The restriction `s ⇀ t` of an open partial homeomorphism `e : X ⇀ Y` to nonempty subsets
`s ⊆ X` and `t ⊆ Y` which correspond under `e` on its source. -/
def subtypeMap : OpenPartialHomeomorph s t :=
  e.subtypeCoord s inferInstance Subtype.val
    (fun y ↦ if hy : y ∈ t then ⟨y, hy⟩ else Classical.arbitrary t)
    (fun {y} hy ↦ (h.symm_apply_mem_iff hy).2 y.property) (e.coe_dite_eq h)
    -- The ascription keeps this hypothesis in `LeftInvOn` form, so the `subtypeCoord` lemmas apply.
    (show LeftInvOn _ _ _ from fun z _ ↦ by simp) continuous_subtypeVal
    (by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      refine continuousOn_id.congr fun y hy ↦ ?_
      obtain ⟨z, rfl⟩ := hy.2
      simp)

/- The `subtypeCoord` lemmas below are given the membership proof `hι` of `subtypeMap` explicitly:
unification does not recover it from the unfolded definition. -/

@[simp]
theorem subtypeMap_source : (e.subtypeMap h).source = Subtype.val ⁻¹' e.source :=
  subtypeCoord_source (hι := fun {y} hy ↦ (h.symm_apply_mem_iff hy).2 y.property) ..

@[simp]
theorem subtypeMap_target : (e.subtypeMap h).target = Subtype.val ⁻¹' e.target :=
  subtypeCoord_target (hι := fun {y} hy ↦ (h.symm_apply_mem_iff hy).2 y.property) ..

/-- On the source of `e`, the restriction `s ⇀ t` is `e`. -/
@[simp]
theorem coe_subtypeMap_apply {x : s} (hx : (x : X) ∈ e.source) :
    (e.subtypeMap h x : Y) = e x := by
  rw [subtypeMap, subtypeCoord_apply (hι := fun {y} hy ↦ (h.symm_apply_mem_iff hy).2 y.property)]
  exact e.coe_dite_eq h hx x.property

/-- On the target of `e`, the inverse of the restriction `s ⇀ t` is the inverse of `e`. -/
@[simp]
theorem coe_subtypeMap_symm_apply {y : t} (hy : (y : Y) ∈ e.target) :
    ((e.subtypeMap h).symm y : X) = e.symm y := by
  rw [subtypeMap]
  exact coe_subtypeCoord_symm_apply (hι := fun {y} hy ↦ (h.symm_apply_mem_iff hy).2 y.property)
    _ _ _ _ _ _ _ _ _ hy

end OpenPartialHomeomorph
