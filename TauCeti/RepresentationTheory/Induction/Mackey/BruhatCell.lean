/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Induction.Mackey.OrbitUnion
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.BruhatCell
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Maps.OpenQuotient

/-!
# The double coset filtration of the flag variety of `GLₙ`

Let `F` be a topological field whose points are closed, and let `B` be the group of upper
triangular matrices in `G = GLₙ(F)`. The `B`-orbits on `G ⧸ B` are the images of the Bruhat cells
`B w B`, for the permutations `w`. This file transfers the topology of the cells to the orbits. Each
orbit is locally closed, and the permutations can be listed so that the union of the first `k`
orbits is open for every `k`. This is the hypothesis on the order of the double cosets in the Mackey
filtration `Representation.compactInductionMackeyFiltration` of a representation induced from `B`.

The file also describes the stabilizer `B ∩ w B w⁻¹` in `B` of the coset `w B`, for matrices over a
commutative ring with any finite ordered type of indices.

## Main results

* `TauCeti.mk_mem_range_mackeyCoset_permutationGL_iff`: the coset `g B` is in the orbit of `w B` if
  and only if the Bruhat permutation of `g` is `w`.
* `TauCeti.isLocallyClosed_range_mackeyCoset_permutationGL`: the orbits are locally closed.
* `TauCeti.exists_equiv_isOpen_mackeyOrbitUnion_permutationGL`: the order of the permutations.
* `TauCeti.mem_mackeySubgroup_permutationGL_subgroupOf_iff`: the stabilizer `B ∩ w B w⁻¹` of `w B`
  in `B` is given by the vanishing of the entries at the pairs `(i, j)` with `w⁻¹ j < w⁻¹ i`.
* `TauCeti.mem_mackeySubgroup_permutationGL_subgroupOf_inf_iff`: its unipotent part is
  `N ∩ w N w⁻¹`, for the group `N` of upper unitriangular matrices. This is the group
  `TauCeti.unitriangularStabilizerGroup R w`, by
  `TauCeti.unitriangularStabilizerGroup_eq_inf_unitriangularSubgroup`.
* `TauCeti.isClosed_mackeySubgroup_permutationGL_subgroupOf`: it is closed in `B`.
-/

public section

open Matrix

namespace TauCeti

section Stabilizers

variable {R m : Type*} [CommRing R] [Fintype m] [LinearOrder m] {w : Equiv.Perm m}

-- The Borel subgroup of upper triangular matrices.
local notation "B" => blockTriangularGroup R (id : m → m)

/-- A matrix `x` in `B` is in `B ∩ w B w⁻¹` if and only if its entries at the pairs `(i, j)` with
`w⁻¹ j < w⁻¹ i` are zero. -/
theorem mem_mackeySubgroup_permutationGL_subgroupOf_iff {x : B} :
    x ∈ (mackeySubgroup (permutationGL w) B B).subgroupOf B ↔
      ∀ i j, w.symm j < w.symm i → (x : GL m R) i j = 0 := by
  have h : (permutationGL w)⁻¹ * (x : GL m R) * permutationGL w ∈ B ↔
      _ ∈ upperTriangularGroup m R := Subgroup.ext_iff.1
    (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id) _
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, h,
    UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff]
  exact ⟨fun hx i j hij ↦ by simpa using hx.2 hij,
    fun hx ↦ ⟨x.property, fun i j hij ↦ hx _ _ (by simpa using hij)⟩⟩

/-- The diagonal matrices are in `B ∩ w B w⁻¹`. -/
theorem mem_mackeySubgroup_permutationGL_subgroupOf_of_mem_leviSubgroup {x : B}
    (hx : (x : GL m R) ∈ leviSubgroup (id : m → m) R) :
    x ∈ (mackeySubgroup (permutationGL w) B B).subgroupOf B :=
  mem_mackeySubgroup_permutationGL_subgroupOf_iff.2 fun i j hij ↦
    (mem_leviSubgroup _).1 hx i j fun h ↦ hij.ne' (congrArg w.symm h)

/-- The unipotent part of `B ∩ w B w⁻¹` is `N ∩ w N w⁻¹`, for the group `N` of upper unitriangular
matrices. Here `w N w⁻¹` is the group of block upper unitriangular matrices for the ranking `w⁻¹`
of the indices. This group is `TauCeti.unitriangularStabilizerGroup R w`. -/
theorem mem_mackeySubgroup_permutationGL_subgroupOf_inf_iff {x : B} :
    x ∈ (mackeySubgroup (permutationGL w) B B).subgroupOf B ⊓
        (unitriangularSubgroup id R).subgroupOf B ↔
      (x : GL m R) ∈ unitriangularSubgroup id R ⊓ unitriangularSubgroup w.symm R := by
  rw [← unitriangularStabilizerGroup_eq_inf_unitriangularSubgroup,
    mem_unitriangularStabilizerGroup_iff, Subgroup.mem_inf, and_comm, Subgroup.mem_subgroupOf,
    unitriangularSubgroup_eq_upperUnitriangularGroup strictMono_id, UpperUnitriangularGroup.mem_iff,
    mem_mackeySubgroup_permutationGL_subgroupOf_iff]
  refine and_congr_right fun hx ↦ ⟨fun h i j _ ↦ h i j, fun h i j hij ↦ ?_⟩
  obtain hlt | rfl | hgt := lt_trichotomy i j
  · exact h i j hlt hij
  · exact (hij.ne rfl).elim
  · exact hx.isUpperTriangular hgt

/-- If `x` in `B ∩ w B w⁻¹` is upper unitriangular, then so is `w⁻¹ x w`. -/
theorem mackeyToH_permutationGL_mem_unitriangularSubgroup
    (x : (mackeySubgroup (permutationGL w) B B).subgroupOf B)
    (hx : (x : GL m R) ∈ unitriangularSubgroup id R) :
    (mackeyToH (permutationGL w) B B x : GL m R) ∈ unitriangularSubgroup id R := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hx ⊢
  intro i j hij
  rw [coe_mackeyToH_apply, coe_permutationGL_inv_mul_mul_permutationGL_apply]
  obtain hij | rfl := (show j ≤ i from hij).lt_or_eq
  · rw [mem_mackeySubgroup_permutationGL_subgroupOf_iff.1 x.property _ _ (by simpa using hij),
      one_apply_ne hij.ne']
  · rw [hx _ _ le_rfl, one_apply_eq, one_apply_eq]

/-- The stabilizer `B ∩ w B w⁻¹` is closed in `B`, over a topological ring whose points are
closed. -/
theorem isClosed_mackeySubgroup_permutationGL_subgroupOf [TopologicalSpace R] [T1Space R]
    (w : Equiv.Perm m) :
    IsClosed ((mackeySubgroup (permutationGL w) B B).subgroupOf B : Set B) := by
  convert (isClosed_setOfPred_forall_apply_eq (fun i j ↦ w.symm j < w.symm i)
    (0 : Matrix m m R)).preimage
      (Units.continuous_val.comp (continuous_subtypeVal (p := (· ∈ B)))) using 1
  exact Set.ext fun _ ↦ mem_mackeySubgroup_permutationGL_subgroupOf_iff

end Stabilizers

section Orbits

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] {n : ℕ}

-- The Borel subgroup of upper triangular matrices.
local notation "B" => blockTriangularGroup F (id : Fin n → Fin n)

omit [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] in
/-- The coset `g B` is in the `B`-orbit of `w B` if and only if `g` is in the Bruhat cell of `w`. -/
theorem mk_mem_range_mackeyCoset_permutationGL_iff (w : Equiv.Perm (Fin n)) (g : GL (Fin n) F) :
    (g : GL (Fin n) F ⧸ B) ∈ Set.range (mackeyCoset (permutationGL w) B B) ↔
      GeneralLinearGroup.bruhatPerm g = w := by
  rw [GeneralLinearGroup.bruhatPerm_eq_iff,
    ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id,
    mem_doubleCoset_iff_mk_mem_orbit, range_eq_orbit (mackeyCoset_smul _ _ _), mackeyCoset_mk,
    Subgroup.coe_one, one_mul]

/-- **The `B`-orbits on `GLₙ(F) ⧸ B` are locally closed**, over a topological field whose points are
closed. -/
theorem isLocallyClosed_range_mackeyCoset_permutationGL (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed (Set.range (mackeyCoset (permutationGL (k := F) w) B B)) := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.isLocallyClosed_preimage_iff]
  convert GeneralLinearGroup.isLocallyClosed_setOf_bruhatPerm_eq (F := F) w using 1
  exact Set.ext fun g ↦ mk_mem_range_mackeyCoset_permutationGL_iff w g

/-- **The Bruhat cells can be listed with open initial unions**, over a topological field whose
points are closed. There is a list of the permutations such that the permutation matrices represent
each double coset of `B` in `GLₙ(F)` once, and such that the union of the first `k` of the
`B`-orbits on `GLₙ(F) ⧸ B` is open for every `k`. -/
theorem exists_equiv_isOpen_mackeyOrbitUnion_permutationGL :
    ∃ e : Fin (Nat.card (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n),
      (Function.Bijective fun i ↦ DoubleCoset.mk B B (permutationGL (k := F) (e i))) ∧
      ∀ k, IsOpen (mackeyOrbitUnion B B (fun i ↦ permutationGL (k := F) (e i)) k :
        Set (GL (Fin n) F ⧸ B)) := by
  have hbij : Function.Bijective fun w : Equiv.Perm (Fin n) ↦
      DoubleCoset.mk B B (permutationGL (k := F) w) := by
    refine (Function.bijective_iff_existsUnique _).2 fun D ↦ ?_
    obtain ⟨g, rfl⟩ : ∃ g, DoubleCoset.mk B B g = D := ⟨_, DoubleCoset.out_eq' D⟩
    simpa only [DoubleCoset.eq, DoubleCoset.mem_doubleCoset, SetLike.mem_coe,
      ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] using
        existsUnique_mem_doubleCoset_permutationGL g
  obtain ⟨e, he⟩ := exists_equiv_isOpen_mackeyOrbitUnion hbij.surjective
    isLocallyClosed_range_mackeyCoset_permutationGL
  exact ⟨e, hbij.comp e.bijective, he⟩

end Orbits

end TauCeti
