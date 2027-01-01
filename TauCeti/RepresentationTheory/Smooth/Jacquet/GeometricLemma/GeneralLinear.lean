/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Bruhat
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Smooth.Jacquet.GeometricLemma.Basic
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Nonarchimedean
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.Topology.Instances.Matrix
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# The geometric lemma for two standard parabolic subgroups of `GL m F`

Let `F` be a nonarchimedean local field whose residue characteristic is a unit in the commutative
ring `A`. Let `P_b = L N` and `P_c` be the standard parabolic subgroups of `G = GL m F` attached to
two rankings `b` and `c` of the finite type `m`, and let `σ` be a smooth representation of `P_c`
over `A`. This file verifies the hypotheses of the geometric lemma
(`TauCeti.SmoothRep.jacquetMackeyGradedEquiv`) for the Jacquet module `(c-Ind_{P_c}^G σ)_N`, a
representation of the Levi subgroup `L` of `P_b`.

* By the Bruhat decomposition, `P_b \ G / P_c` is finite and is represented by permutation matrices.
  They can be numbered as `w₀, …, wₖ₋₁` such that the union of the first `n` orbits of `P_b` on
  `G ⧸ P_c` is open for every `n`.
* The unipotent radical `N` is exhausted by compact open subgroups of pro-order invertible in `A`.
* `P_b ∩ w P_c w⁻¹` is stable under the projection of `P_b` onto `L`.

So `(c-Ind_{P_c}^G σ)_N` has a filtration whose `i`-th graded piece is the representation of `L`
compactly induced from `L ∩ wᵢ P_c wᵢ⁻¹` that `TauCeti.SmoothRep.orbitJacquetFunctor` attaches to
`σ` and `wᵢ`. Since `G ⧸ P_c` is compact, `c-Ind_{P_c}^G σ` is the smooth induction of `σ`
(`Representation.compactInduction_eq_smoothVectors`). For the unnormalised parabolic induction of a
representation of the Levi subgroup of `P_c`, take for `σ` its inflation to `P_c`.

The normalised form of the lemma, which writes the pieces as representations parabolically induced
from Jacquet modules of `σ`, is not proved here.

## Main definitions

* `TauCeti.SmoothRep.jacquetMackeyGradedEquivGL`: the graded pieces for `GL m F`.

## Main results

* `TauCeti.exists_perm_bijective_isOpen_mackeyOrbitUnion_blockTriangularGroup`: the numbering of the
  double cosets.
* `TauCeti.continuousLeviProjection_mem_mackeySubgroup_subgroupOf`: the stability of
  `P_b ∩ w P_c w⁻¹`.
* `TauCeti.exists_compactOpenSubgroup_hasUnitProOrder_subset_unitriangularSubgroup`: the exhaustion
  of the unipotent radical.
* `TauCeti.hasUnitProOrder_compactOpenSubgroup_unitriangularSubgroup`: all compact open subgroups of
  the unipotent radical have invertible pro-order.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §2.11–2.12, p. 448, and §5, pp. 459–461.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §6.3.
-/

public section

open Function Matrix Representation Set TauCeti.HaarMeasureWithValues ValuativeRel

namespace TauCeti

universe u v v' w

variable {m : Type v'} [Fintype m] [DecidableEq m] {α β : Type*} [LinearOrder α] [LinearOrder β]
  {b : m → α} {c : m → β}

/-- **The orbits of a standard parabolic subgroup on a partial flag variety can be numbered with
open initial unions.** Let `F` be a topological field for which `GL m F` is locally compact and
σ-compact, for instance a local field. There are permutations `w₀, …, wₖ₋₁` whose matrices represent
each double coset in `P_b \ GL m F / P_c` exactly once, such that the union of the first `n` orbits
of `P_b` on `GL m F ⧸ P_c` is open for every `n`. -/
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
    exists_doubleCosetMk_permutationGL_eq b c D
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
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff] at hq ⊢
  rw [continuousLeviProjection_apply]
  exact ⟨Subtype.property _, leviProjection_conj_permutationGL_mem w hq.2⟩

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {A : Type u} [CommRing A]

/-- **The unipotent radical is exhausted by compact open subgroups.** If the residue characteristic
of `F` is a unit in `A`, every compact subset of the unipotent radical of `P_b`, regarded as a
subgroup of `P_b`, lies in a compact open subgroup of pro-order invertible in `A`. -/
theorem exists_compactOpenSubgroup_hasUnitProOrder_subset_unitriangularSubgroup
    (hp : IsUnit (p : A))
    {C : Set ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))}
    (hC : IsCompact C) :
    ∃ U : CompactOpenSubgroup ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)),
      HasUnitProOrder A U.toSubgroup ∧ C ⊆ U := by
  obtain ⟨K, hK, hN, h⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F) b hp
  have hle := unitriangularSubgroup_le_blockTriangularGroup (n := m) (R := F) b
  have hKN (i : ℕ) : K i ≤ unitriangularSubgroup b F := hN ▸ le_iSup K i
  let U (i : ℕ) : CompactOpenSubgroup
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)) :=
    { toOpenSubgroup := ⟨((K i).subgroupOf _).subgroupOf _, (h i).1.preimage
        (f := fun x : (unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b) ↦
          (⟨x, x.property⟩ : unitriangularSubgroup b F)) (by fun_prop)⟩
      isCompact' := (isClosed_blockTriangularGroup.isClosedEmbedding_subtypeVal.comp
        ((isClosed_unitriangularSubgroup F b).preimage
          continuous_subtypeVal).isClosedEmbedding_subtypeVal).isCompact_preimage (h i).2.1 }
  have hU : C ⊆ ⋃ i, (U i : Set ((unitriangularSubgroup b F).subgroupOf
      (blockTriangularGroup F b))) := fun x _ ↦ mem_iUnion.2 <|
    (Subgroup.mem_iSup_of_directed hK.directed_le).1 (hN ▸ Subgroup.mem_subgroupOf.1 x.property)
  obtain ⟨i, hi⟩ := hC.elim_directed_cover _ (fun i ↦ (U i).isOpen) hU
    (Monotone.directed_le fun i j hij x hx ↦ hK hij hx)
  refine ⟨U i, ?_, hi⟩
  exact (Subgroup.hasUnitProOrder_subgroupOf_iff (Subgroup.comap_mono (hKN i))).2
    ((Subgroup.hasUnitProOrder_subgroupOf_iff ((hKN i).trans hle)).2 (h i).2.2)

/-- If the residue characteristic of `F` is a unit in `A`, every compact open subgroup of the
unipotent radical of `P_b`, regarded as a subgroup of `P_b`, has pro-order invertible in `A`. -/
theorem hasUnitProOrder_compactOpenSubgroup_unitriangularSubgroup (hp : IsUnit (p : A))
    (U : CompactOpenSubgroup
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))) :
    HasUnitProOrder A U.toSubgroup :=
  let ⟨_, hV, h⟩ :=
    exists_compactOpenSubgroup_hasUnitProOrder_subset_unitriangularSubgroup hp U.isCompact
  hV.of_le_of_isOpen_subgroupOf h (U.isOpen.preimage continuous_subtypeVal)

namespace SmoothRep

noncomputable section

variable {k : ℕ} {w : Fin k → Equiv.Perm m}

/-- **The geometric lemma for `GL m F`.** Let the matrices of `w₀, …, wₖ₋₁` represent different
double cosets in `P_b \ GL m F / P_c`, numbered such that the unions of their first `n` orbits on
`GL m F ⧸ P_c` are open; by
`TauCeti.exists_perm_bijective_isOpen_mackeyOrbitUnion_blockTriangularGroup` there are such `wᵢ`
that represent all double cosets. Then the `i`-th graded piece of the filtration
`TauCeti.SmoothRep.jacquetMackeyFiltration` of the Jacquet module of `c-Ind_{P_c}^G X` with respect
to `P_b` is the value at `X` of `TauCeti.SmoothRep.orbitJacquetFunctor` for `wᵢ`.
The compact open subgroup `U₀` of the unipotent radical of `P_b` normalises the measures.

This abbreviates `TauCeti.SmoothRep.jacquetMackeyGradedEquiv`, so that the lemmas
`TauCeti.SmoothRep.jacquetMackeyGradedEquiv_mk` and `TauCeti.SmoothRep.jacquetMackeyGradedEquiv_map`
apply to it. -/
abbrev jacquetMackeyGradedEquivGL (hp : IsUnit (p : A)) (U₀ : CompactOpenSubgroup
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)))
    (hw : Injective fun i ↦ DoubleCoset.mk (blockTriangularGroup F b) (blockTriangularGroup F c)
      (permutationGL (w i)))
    (hopen : ∀ n, IsOpen (mackeyOrbitUnion (blockTriangularGroup F c) (blockTriangularGroup F b)
      (fun i ↦ permutationGL (w i)) n : Set (GL m F ⧸ blockTriangularGroup F c)))
    (i : Fin k) (X : SmoothRep.{max v v' w} A (blockTriangularGroup F c)) :
    ((jacquetMackeyFiltration.{u, max v v', max v v', max v v' w}
        ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))
        (ContinuousMonoidHom.subgroupInclusion leviSubgroup_le_blockTriangularGroup) X
        (fun i ↦ permutationGL (w i)) i).comap
      (jacquetMackeyFiltration.{u, max v v', max v v', max v v' w}
        ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))
        (ContinuousMonoidHom.subgroupInclusion leviSubgroup_le_blockTriangularGroup) X
        (fun i ↦ permutationGL (w i)) (i + 1)).subtype).quotient.Equiv
      ((orbitJacquetFunctor.{u, max v v', max v v', w}
        (hasUnitProOrder_compactOpenSubgroup_unitriangularSubgroup hp U₀)
        isClosed_blockTriangularGroup
        (ContinuousMonoidHom.subgroupInclusion leviSubgroup_le_blockTriangularGroup)
        (permutationGL (w i))).obj X).obj.ρ :=
  jacquetMackeyGradedEquiv.{u, max v v', max v v', w} (φ := continuousLeviProjection b F)
    (ι := ContinuousMonoidHom.subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    (fun _ ↦ by simp)
    (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection])
    (fun _ hC ↦ exists_compactOpenSubgroup_hasUnitProOrder_subset_unitriangularSubgroup hp hC)
    (hasUnitProOrder_compactOpenSubgroup_unitriangularSubgroup hp U₀)
    isClosed_blockTriangularGroup hw hopen i
    (fun _ ↦ continuousLeviProjection_mem_mackeySubgroup_subgroupOf (w i)) X

end

end SmoothRep

end TauCeti
