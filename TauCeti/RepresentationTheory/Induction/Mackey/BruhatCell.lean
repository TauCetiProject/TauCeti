/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Induction.Mackey.OrbitUnion
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.BruhatCell
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.Topology.LocallyClosed
import TauCeti.Topology.Maps.OpenQuotient

/-!
# The double coset filtration of the flag variety of `GLₙ`

Let `F` be a topological field and let `B` be the group of upper triangular matrices in
`G = GLₙ(F)`. The `B`-orbits on `G ⧸ B` are the images of the Bruhat cells `B w B`, for the
permutations `w`. This file transfers the topology of the cells to the orbits. Each orbit is locally
closed, and the permutations can be listed so that the union of the first `k` orbits is open for
every `k`. This is the hypothesis on the order of the double cosets in the Mackey filtration
`Representation.compactInductionMackeyFiltration` of a representation induced from `B`.

## Main results

* `TauCeti.mk_mem_range_mackeyCoset_permutationGL_iff`: the coset `g B` is in the orbit of `w B` if
  and only if the Bruhat permutation of `g` is `w`.
* `TauCeti.isLocallyClosed_range_mackeyCoset_permutationGL`: the orbits are locally closed.
* `TauCeti.exists_equiv_isOpen_mackeyOrbitUnion_permutationGL`: the order of the permutations.
-/

public section

open Matrix

namespace TauCeti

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
    DoubleCoset.mem_doubleCoset]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨u, hu, b, hb, h⟩ ↦ ⟨QuotientGroup.mk ⟨u, hu⟩, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    rw [mackeyCoset_mk] at hx
    exact ⟨u, u.property, _, QuotientGroup.eq.1 hx, by group⟩
  · rw [mackeyCoset_mk, h]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)

/-- **The `B`-orbits on `GLₙ(F) ⧸ B` are locally closed.** -/
theorem isLocallyClosed_range_mackeyCoset_permutationGL (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed (Set.range (mackeyCoset (permutationGL (k := F) w) B B)) := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.isLocallyClosed_preimage_iff]
  convert GeneralLinearGroup.isLocallyClosed_setOf_bruhatPerm_eq (F := F) w using 1
  exact Set.ext fun g ↦ mk_mem_range_mackeyCoset_permutationGL_iff w g

/-- **The Bruhat cells can be listed with open initial unions.** There is a list of the permutations
such that the permutation matrices represent each double coset of `B` in `GLₙ(F)` once, and such
that the union of the first `k` of the `B`-orbits on `GLₙ(F) ⧸ B` is open for every `k`. -/
theorem exists_equiv_isOpen_mackeyOrbitUnion_permutationGL :
    ∃ e : Fin (Nat.card (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n),
      (Function.Bijective fun i ↦ DoubleCoset.mk B B (permutationGL (k := F) (e i))) ∧
      ∀ k, IsOpen (mackeyOrbitUnion B B (fun i ↦ permutationGL (k := F) (e i)) k :
        Set (GL (Fin n) F ⧸ B)) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_isOpen_biUnion_of_isLocallyClosed
    (Z := fun w : Equiv.Perm (Fin n) ↦ Set.range (mackeyCoset (permutationGL (k := F) w) B B))
    (by
      convert isOpen_univ
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact Set.mem_iUnion.2 ⟨_, (mk_mem_range_mackeyCoset_permutationGL_iff _ g).2 rfl⟩)
    isLocallyClosed_range_mackeyCoset_permutationGL fun _ _ ↦ range_mackeyCoset_subset_closure
  refine ⟨e, ⟨fun i j h ↦ ?_, fun D ↦ ?_⟩, fun k ↦ ?_⟩
  · obtain ⟨b, hb, c, hc, hbc⟩ := DoubleCoset.eq.1 h
    rw [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] at hb hc
    have h' := congrArg GeneralLinearGroup.bruhatPerm hbc
    rw [GeneralLinearGroup.bruhatPerm_mul_mul hb hc, GeneralLinearGroup.bruhatPerm_permutationGL,
      GeneralLinearGroup.bruhatPerm_permutationGL] at h'
    exact e.injective h'.symm
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep D
    refine ⟨e.symm (GeneralLinearGroup.bruhatPerm g), DoubleCoset.eq.2 ?_⟩
    have h := DoubleCoset.mem_doubleCoset.1 (GeneralLinearGroup.mem_doubleCoset_bruhatPerm g)
    rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] at h
    simpa only [e.apply_symm_apply, SetLike.mem_coe] using h
  · rw [coe_mackeyOrbitUnion]
    exact he k
end Orbits
end TauCeti
