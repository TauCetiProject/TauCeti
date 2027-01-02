/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Bruhat
public import TauCeti.RepresentationTheory.Induction.Mackey.OrbitUnion
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Orbits and Mackey subgroups for two standard parabolic subgroups of `GL m F`

Let `F` be a topological field whose points are closed, such that `GL m F` is locally compact and
σ-compact, for instance a local field. Let `P_b` and `P_c` be the standard parabolic subgroups of
`GL m F` attached to two rankings `b` and `c` of the finite type `m`. By the Bruhat decomposition,
`P_b \ GL m F / P_c` is finite and is represented by permutation matrices. This file verifies, for
these representatives, two hypotheses of Mackey theory for representations induced from `P_c` and
restricted to `P_b`:

* they can be numbered as `w₀, …, wₖ₋₁` such that the union of the first `n` orbits of `P_b` on
  `GL m F ⧸ P_c` is open for every `n`;
* `P_b ∩ w P_c w⁻¹` is stable under the projection of `P_b` onto its Levi subgroup. This holds over
  any commutative ring with a topology.

## Main results

* `TauCeti.exists_perm_bijective_isOpen_mackeyOrbitUnion_blockTriangularGroup`: the numbering of the
  double cosets.
* `TauCeti.continuousLeviProjection_mem_mackeySubgroup_subgroupOf`: the stability of
  `P_b ∩ w P_c w⁻¹`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §2.11–2.12, p. 448.
-/

public section

open Function Matrix Set

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {α β : Type*} [LinearOrder α] [LinearOrder β]
  {b : m → α} {c : m → β}

/-- **The orbits of a standard parabolic subgroup on a partial flag variety can be numbered with
open initial unions.** Let `F` be a topological field whose points are closed, such that `GL m F` is
locally compact and σ-compact, for instance a local field. There are permutations `w₀, …, wₖ₋₁`
whose matrices represent each double coset in `P_b \ GL m F / P_c` exactly once, such that the union
of the first `n` orbits of `P_b` on `GL m F ⧸ P_c` is open for every `n`. -/
theorem exists_perm_bijective_isOpen_mackeyOrbitUnion_blockTriangularGroup (F : Type*) [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] [LocallyCompactSpace (GL m F)]
    [SigmaCompactSpace (GL m F)] (b : m → α) (c : m → β) :
    ∃ (k : ℕ) (w : Fin k → Equiv.Perm m),
      Bijective (fun i ↦ DoubleCoset.mk (blockTriangularGroup F b) (blockTriangularGroup F c)
        (permutationGL (w i))) ∧
      ∀ n, IsOpen (mackeyOrbitUnion (blockTriangularGroup F c) (blockTriangularGroup F b)
        (fun i ↦ permutationGL (w i)) n : Set (GL m F ⧸ blockTriangularGroup F c)) := by
  have h (D : DoubleCoset.Quotient (blockTriangularGroup F b : Set (GL m F))
      (blockTriangularGroup F c)) : ∃ w : Equiv.Perm m,
      DoubleCoset.mk (blockTriangularGroup F b) (blockTriangularGroup F c) (permutationGL w) = D :=
    exists_doubleCosetMk_blockTriangularGroup_permutationGL_eq b c D
  choose r hr using h
  obtain ⟨e, he⟩ := exists_equiv_isOpen_mackeyOrbitUnion
    (fun g ↦ isLocallyClosed_range_mackeyCoset isClosed_blockTriangularGroup g) _ hr
  exact ⟨_, r ∘ e, by simpa only [Function.comp_apply, hr] using e.bijective, he⟩

/-- For a permutation matrix `w`, the subgroup `P_b ∩ w P_c w⁻¹` of `P_b` is stable under the
projection of `P_b` onto its Levi subgroup. -/
theorem continuousLeviProjection_mem_mackeySubgroup_subgroupOf {R : Type*} [CommRing R]
    [TopologicalSpace R] (w : Equiv.Perm m) {q : blockTriangularGroup R b}
    (hq : q ∈ (mackeySubgroup (permutationGL w)
      (blockTriangularGroup R c) (blockTriangularGroup R b)).subgroupOf _) :
    ContinuousMonoidHom.subgroupInclusion leviSubgroup_le_blockTriangularGroup
        (continuousLeviProjection b R q) ∈
      (mackeySubgroup (permutationGL w) (blockTriangularGroup R c)
        (blockTriangularGroup R b)).subgroupOf _ := by
  rw [mem_mackeySubgroup_subgroupOf_iff] at hq ⊢
  rw [continuousLeviProjection_apply, ContinuousMonoidHom.subgroupInclusion_apply,
    Subgroup.coe_inclusion]
  exact permutationGL_inv_mul_leviProjection_mul_permutationGL_mem_blockTriangularGroup w hq

end TauCeti
