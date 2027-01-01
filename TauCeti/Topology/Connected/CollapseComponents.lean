/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular

/-!
# Collapsing the connected components of a subset

The setoid `TauCeti.collapseComponents B` collapses each connected component of `B` to one point
and gives each point outside `B` a singleton class. The relation is closed when `B` is compact and
the ambient space is Hausdorff. The quotient image of `B` is finite if `B` has finitely many
connected components.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The setoid that identifies points in the same connected component of `B`. -/
def collapseComponents (B : Set X) : Setoid X where
  r x y := x = y ∨ y ∈ connectedComponentIn B x
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | hxy)
        · exact Or.inl rfl
        · right
          rw [← connectedComponentIn_eq hxy]
          exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩)
      trans := by
        rintro x y z (rfl | hxy) (rfl | hyz)
        · exact Or.inl rfl
        · exact Or.inr hyz
        · exact Or.inr hxy
        · exact Or.inr (connectedComponentIn_eq hxy ▸ hyz) }

/-- Related points are equal or belong to the same connected component of `B`. -/
theorem collapseComponents_iff {B : Set X} {x y : X} :
    collapseComponents B x y ↔ x = y ∨ y ∈ connectedComponentIn B x :=
  Iff.rfl

/-- The quotient class of a point of `B` is its connected component in `B`. -/
theorem collapseComponents_mk_eq_iff {B : Set X} (x : B) (y : X) :
    Quotient.mk (collapseComponents B) (x : X) = Quotient.mk (collapseComponents B) y ↔
      y ∈ Subtype.val '' connectedComponent x := by
  rw [Quotient.eq, collapseComponents_iff, connectedComponentIn_eq_image x.property]
  exact or_iff_right_of_imp fun h ↦ h ▸ mem_image_of_mem Subtype.val mem_connectedComponent

/-- In a Hausdorff space, collapsing the connected components of a compact subset is a closed
relation. -/
theorem isClosed_collapseComponents [T2Space X] (B : Set X) [CompactSpace B] :
    IsClosed {p : X × X | collapseComponents B p.1 p.2} := by
  let A : Set (B × B) := {p | (p.2 : ConnectedComponents B) = p.1}
  have hA : IsClosed A := isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_snd)
    (ConnectedComponents.continuous_coe.comp continuous_fst)
  let g : B × B → X × X := Prod.map Subtype.val Subtype.val
  have hEq : {p : X × X | collapseComponents B p.1 p.2} = diagonal X ∪ g '' A := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, collapseComponents_iff, mem_union, mem_diagonal_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · intro hy
      have hx : x ∈ B := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
      rw [connectedComponentIn_eq_image hx] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨(⟨x, hx⟩, z), ConnectedComponents.coe_eq_coe'.2 hz, rfl⟩
    · rintro ⟨⟨x', y'⟩, h, hp⟩
      simp only [g, Prod.map_apply, Prod.mk.injEq] at hp
      rw [← hp.1, ← hp.2, connectedComponentIn_eq_image x'.property]
      exact mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h)
  have hg : Continuous g := continuous_subtypeVal.prodMap continuous_subtypeVal
  exact hEq ▸ isClosed_diagonal.union (hg.isClosedMap _ hA)

/-- The image of `B` in the collapse quotient is finite if `B` has finitely many connected
components. -/
theorem finite_image_collapseComponents (B : Set X) [Finite (ConnectedComponents B)] :
    (Quotient.mk (collapseComponents B) '' B).Finite := by
  let f : ConnectedComponents B → Quotient (collapseComponents B) :=
    Quotient.lift (Quotient.mk (collapseComponents B) ∘ Subtype.val) fun x y h ↦ by
      have hxy : (x : ConnectedComponents B) = y := Quotient.sound h
      exact (collapseComponents_mk_eq_iff x y).2
        (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 hxy.symm))
  refine (finite_range f).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ConnectedComponents.mk (⟨x, hx⟩ : B), rfl⟩

end TauCeti
