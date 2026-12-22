/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# The fibres of a subset of a total space

Let `S` be a set of points of the total space of a bundle `P` over `B`. Its points over `b` form
the subtype `TauCeti.SubsetFiber S b` of the fibre `P b`. For any model fibre `H`, the total space
`TotalSpace H (SubsetFiber S)` carries the topology induced from the total space of `P`, for which
it is homeomorphic to `S` (`TauCeti.SubsetFiber.totalSpaceHomeomorph`), and each of its fibres is
embedded in it when `P` is a fibre bundle (`TauCeti.SubsetFiber.isInducing_totalSpaceMk`).

These are the data that `TauCeti.MapFiber.Atlas.fiberBundleOfHomeomorph` needs to turn a locally
trivial reduction `S` of a principal bundle, with fibre `H`, into a fibre bundle whose fibres are
subtypes of those of `P` rather than `TauCeti.MapFiber` fibres.

## Main definitions

* `TauCeti.SubsetFiber S b`: the points of `S` over `b`.
* `TauCeti.SubsetFiber.totalSpaceHomeomorph`: the total space of the fibres of `S` is
  homeomorphic to `S`.

## Main results

* `TauCeti.SubsetFiber.isInducing_totalSpaceMk`: each fibre of `S` is embedded in the total space.
-/

public section

open Bundle Topology

namespace TauCeti

variable {B F : Type*} {P : B → Type*} (S : Set (TotalSpace F P))

/-- The points of `S` over `b`, as a subtype of the fibre `P b`. -/
abbrev SubsetFiber (b : B) : Type _ :=
  {p : P b // (⟨b, p⟩ : TotalSpace F P) ∈ S}

namespace SubsetFiber

variable (H : Type*)

/-- The total space of the fibres of `S`, with any model fibre, is `S`. -/
@[expose] def totalSpaceEquiv : TotalSpace H (SubsetFiber S) ≃ S where
  toFun p := ⟨⟨p.proj, p.snd.val⟩, p.snd.property⟩
  invFun p := ⟨p.val.proj, ⟨p.val.snd, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {S H}

@[simp]
theorem coe_totalSpaceEquiv_apply (p : TotalSpace H (SubsetFiber S)) :
    (totalSpaceEquiv S H p : TotalSpace F P) = ⟨p.proj, p.snd.val⟩ :=
  (rfl)

@[simp]
theorem totalSpaceEquiv_symm_apply (p : S) :
    (totalSpaceEquiv S H).symm p =
      ⟨(p : TotalSpace F P).proj, ⟨(p : TotalSpace F P).snd, p.property⟩⟩ :=
  (rfl)

variable [TopologicalSpace (TotalSpace F P)]

/-- The topology on the total space of the fibres of `S` induced from the total space of `P`. -/
instance instTopologicalSpaceTotalSpace : TopologicalSpace (TotalSpace H (SubsetFiber S)) :=
  .induced (fun p ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace F P)) inferInstance

/-- The inclusion of the total space of the fibres of `S` into the total space of `P` is
continuous. -/
theorem continuous_totalSpaceMk_val :
    Continuous fun p : TotalSpace H (SubsetFiber S) ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace F P) :=
  continuous_induced_dom

variable (S H) in
/-- **The total space of the fibres of `S` is homeomorphic to `S`.** -/
@[expose] def totalSpaceHomeomorph : TotalSpace H (SubsetFiber S) ≃ₜ S :=
  (totalSpaceEquiv S H).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.1 (IsInducing.induced _))

@[simp]
theorem coe_totalSpaceHomeomorph : ⇑(totalSpaceHomeomorph S H) = totalSpaceEquiv S H :=
  (rfl)

@[simp]
theorem coe_totalSpaceHomeomorph_symm :
    ⇑(totalSpaceHomeomorph S H).symm = (totalSpaceEquiv S H).symm :=
  (rfl)

/-- **Each fibre of `S` is embedded in the total space of the fibres of `S`**, since each fibre of
`P` is embedded in its total space. -/
theorem isInducing_totalSpaceMk [TopologicalSpace B] [TopologicalSpace F]
    [∀ b, TopologicalSpace (P b)] [FiberBundle F P] (b : B) :
    IsInducing (TotalSpace.mk b : SubsetFiber S b → TotalSpace H (SubsetFiber S)) :=
  (IsInducing.induced _).of_comp_iff.1
    ((FiberBundle.totalSpaceMk_isInducing F P b).comp IsEmbedding.subtypeVal.isInducing)

end SubsetFiber

end TauCeti
