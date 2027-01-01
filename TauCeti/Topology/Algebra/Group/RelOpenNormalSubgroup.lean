/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Basic
import Mathlib.Data.SetLike.Fintype
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Normal subgroups that are open in a given subgroup

Let `P` be a subgroup of a topological group `Γ`. The normal subgroups `N` of `Γ` that are contained
in `P` and open in `P` form a sublattice `Subgroup.relOpenNormal P` of the lattice of subgroups. For
`Γ` the Weil group of a local field and `P` its wild inertia subgroup, the image of `P` in `Γ ⧸ N`
is finite for all these `N`.

If `P` is compact, only finitely many subgroups lie between `N` and `P`, so every `N` in the lattice
has only finitely many elements above it.

## Main definitions

* `Subgroup.relOpenNormal`: the sublattice of the normal subgroups of `Γ` that are contained in `P`
  and open in `P`.

## Main results

* `Subgroup.isOpen_of_relOpenNormal`: for open `P`, the elements of the lattice are open in `Γ`.
* `Subgroup.exists_relOpenNormal_le_iff_isOpen`: for open `P`, a subgroup whose intersection with
  `P` is normal is open exactly when it contains an element of the lattice.
* `Subgroup.finite_Ici_relOpenNormal`: for compact `P`, every element has finitely many elements
  above it.
-/

public section

namespace Subgroup

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (P : Subgroup Γ)
  [SeparatelyContinuousMul P]

/-- The sublattice of the normal subgroups of `Γ` that are contained in `P` and open in `P`. -/
def relOpenNormal : Sublattice (Subgroup Γ) where
  carrier := {N | N.Normal ∧ N ≤ P ∧ IsOpen (N.subgroupOf P : Set P)}
  supClosed' := fun _ ⟨_, hNP, hN⟩ _ ⟨_, hMP, _⟩ ↦ ⟨inferInstance, sup_le hNP hMP,
    isOpen_mono (comap_mono le_sup_left) hN⟩
  infClosed' := fun _ ⟨_, hNP, hN⟩ _ ⟨_, _, hM⟩ ↦
    ⟨inferInstance, inf_le_left.trans hNP, hN.inter hM⟩

variable {P}

/-- Membership in `Subgroup.relOpenNormal`. -/
@[simp]
theorem mem_relOpenNormal {N : Subgroup Γ} :
    N ∈ P.relOpenNormal ↔ N.Normal ∧ N ≤ P ∧ IsOpen (N.subgroupOf P : Set P) :=
  Iff.rfl

/-- A normal subgroup `P` is open in itself. -/
instance [P.Normal] : Nonempty P.relOpenNormal :=
  ⟨P, inferInstance, le_rfl, by simp⟩

/-- The elements of `Subgroup.relOpenNormal P` are normal in the whole group. -/
instance (N : P.relOpenNormal) : (N : Subgroup Γ).Normal :=
  N.property.1

/-- The elements of `Subgroup.relOpenNormal P` are contained in `P`. -/
theorem relOpenNormal_le (N : P.relOpenNormal) : (N : Subgroup Γ) ≤ P :=
  N.property.2.1

/-- The elements of `Subgroup.relOpenNormal P` are open in `P`. -/
theorem isOpen_subgroupOf_relOpenNormal (N : P.relOpenNormal) :
    IsOpen ((N : Subgroup Γ).subgroupOf P : Set P) :=
  N.property.2.2

/-- If `P` is open, then the elements of `Subgroup.relOpenNormal P` are open in the whole group. -/
theorem isOpen_of_relOpenNormal (hP : IsOpen (P : Set Γ)) (N : P.relOpenNormal) :
    IsOpen ((N : Subgroup Γ) : Set Γ) := by
  rw [← map_subgroupOf_eq_of_le (relOpenNormal_le N)]
  exact isOpen_map_subtype hP (isOpen_subgroupOf_relOpenNormal N)

/-- Let `P` be an open subgroup of `Γ` and `U` a subgroup such that `P ⊓ U` is normal in `Γ`. Then
`U` is open exactly when it contains an open subgroup of `P` that is normal in `Γ`. -/
theorem exists_relOpenNormal_le_iff_isOpen {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] {P U : Subgroup Γ} [(P ⊓ U).Normal] (hP : IsOpen (P : Set Γ)) :
    (∃ N : P.relOpenNormal, (N : Subgroup Γ) ≤ U) ↔ IsOpen (U : Set Γ) :=
  ⟨fun ⟨N, hN⟩ ↦ isOpen_mono hN (isOpen_of_relOpenNormal hP N), fun hU ↦
    ⟨⟨P ⊓ U, mem_relOpenNormal.2 ⟨inferInstance, inf_le_left,
      (hP.inter hU).preimage continuous_subtypeVal⟩⟩, inf_le_right⟩⟩

/-- For compact `P`, every element of `Subgroup.relOpenNormal P` has only finitely many elements
above it. -/
theorem finite_Ici_relOpenNormal [CompactSpace P] (N : P.relOpenNormal) : (Set.Ici N).Finite := by
  have := quotient_finite_of_isOpen _ (isOpen_subgroupOf_relOpenNormal N)
  have : Finite (Set.Ici ((N : Subgroup Γ).subgroupOf P)) :=
    .of_equiv _ (QuotientGroup.comapMk'OrderIso ((N : Subgroup Γ).subgroupOf P)).toEquiv
  refine Set.Finite.of_finite_image (f := fun M ↦ (M : Subgroup Γ).subgroupOf P)
    ((Set.Ici ((N : Subgroup Γ).subgroupOf P)).toFinite.subset ?_) fun M _ M' _ h ↦ ?_
  · rintro _ ⟨M, hM, rfl⟩
    exact comap_mono hM
  · rw [subgroupOf_inj, inf_eq_left.2 (relOpenNormal_le M),
      inf_eq_left.2 (relOpenNormal_le M')] at h
    exact Subtype.ext h

/-- For compact `P`, the intervals `[N, ∞)` in the lattice are finite. -/
noncomputable instance [CompactSpace P] : LocallyFiniteOrderTop P.relOpenNormal := by
  classical
  exact .ofIci _ (fun N ↦ (finite_Ici_relOpenNormal N).toFinset) fun _ _ ↦ by simp

end Subgroup
