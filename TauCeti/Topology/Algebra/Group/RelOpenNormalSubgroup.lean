/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Sublattice
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.GroupTheory.Index.Basic

/-!
# Normal subgroups that are open in a given subgroup

Let `P` be a subgroup of a topological group `Γ`. The normal subgroups `N` of `Γ` that are contained
in `P` and open in `P` form a sublattice `Subgroup.relOpenNormal P` of the lattice of subgroups. For
`Γ` the Weil group of a local field and `P` its wild inertia subgroup, the image of `P` in `Γ ⧸ N`
is finite for all these `N`.

If `P` is compact, only finitely many subgroups lie between `N` and `P`, so every `N` in the lattice
has only finitely many elements above it. If `P` is also pro-`p`, then the relative
indices are powers of `p`.

## Main definitions

* `Subgroup.relOpenNormal`: the sublattice of the normal subgroups of `Γ` that are contained in `P`
  and open in `P`.

## Main results

* `Subgroup.finite_Ici_relOpenNormal`: for compact `P`, every element has finitely many elements
  above it.
* `TauCeti.IsProP.exists_relIndex_eq_pow`: for compact pro-`p` `P`, the relative indices are powers
  of `p`.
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

/-- For compact `P`, every element of `Subgroup.relOpenNormal P` has only finitely many elements
above it. -/
theorem finite_Ici_relOpenNormal [CompactSpace P] (N : P.relOpenNormal) : (Set.Ici N).Finite := by
  have := quotient_finite_of_isOpen _ (isOpen_subgroupOf_relOpenNormal N)
  have : Finite (Subgroup (P ⧸ (N : Subgroup Γ).subgroupOf P)) :=
    .of_injective _ SetLike.coe_injective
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

namespace TauCeti

/-- For a compact pro-`p` subgroup `P`, the relative index of `N` in `M`, for `N` and `M` in
`Subgroup.relOpenNormal P`, is a power of `p`. -/
theorem IsProP.exists_relIndex_eq_pow {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {P : Subgroup Γ} [SeparatelyContinuousMul P] [CompactSpace P] {p : ℕ} [Fact p.Prime]
    (hP : IsProP p P) (N M : P.relOpenNormal) :
    ∃ n, (N : Subgroup Γ).relIndex M = p ^ n := by
  let U : OpenNormalSubgroup P := ⟨⟨(N : Subgroup Γ).subgroupOf P,
    Subgroup.isOpen_subgroupOf_relOpenNormal N⟩, inferInstance⟩
  have : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen'
  obtain ⟨m, hm⟩ := (isProP_iff.1 hP U).exists_card_eq
  have hd : (N : Subgroup Γ).relIndex M ∣ p ^ m := by
    rw [← hm]
    exact Subgroup.relIndex_dvd_of_le_right (Subgroup.relOpenNormal_le M)
  exact ((Nat.dvd_prime_pow Fact.out).1 hd).imp fun _ ↦ And.right

end TauCeti
