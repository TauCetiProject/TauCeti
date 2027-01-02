/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.UpperUnitriangular
public import TauCeti.RepresentationTheory.Induction.Mackey.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Jacquet.GeometricLemma.Basic
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Nonarchimedean
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# The geometric lemma for two standard parabolic subgroups of `GL m F`

Let `F` be a nonarchimedean local field whose residue characteristic is a unit in the commutative
ring `A`. Let `P_b = L N` and `P_c` be the standard parabolic subgroups of `G = GL m F` attached to
two rankings `b` and `c` of the finite type `m`, and let `σ` be a smooth representation of `P_c`
over `A`. This file applies the geometric lemma
(`TauCeti.SmoothRep.jacquetMackeyGradedEquiv`) for the Jacquet module `(c-Ind_{P_c}^G σ)_N`, a
representation of the Levi subgroup `L` of `P_b`. Its hypotheses hold for the following reasons.

* By the Bruhat decomposition, `P_b \ G / P_c` is finite and is represented by permutation matrices.
  They can be numbered as `w₀, …, wₖ₋₁` such that the union of the first `n` orbits of `P_b` on
  `G ⧸ P_c` is open for every `n`
  (`TauCeti.exists_perm_bijective_isOpen_mackeyOrbitUnion_blockTriangularGroup`).
* The unipotent radical `N` is exhausted by compact open subgroups of pro-order invertible in `A`
  (`TauCeti.exists_compactOpenSubgroup_unitriangularSubgroup_hasUnitProOrder_superset`).
* `P_b ∩ w P_c w⁻¹` is stable under the projection of `P_b` onto `L`
  (`TauCeti.continuousLeviProjection_mem_mackeySubgroup_subgroupOf`).

So `(c-Ind_{P_c}^G σ)_N` has a filtration whose `i`-th graded piece is the representation of `L`
compactly induced from `L ∩ wᵢ P_c wᵢ⁻¹` that `TauCeti.SmoothRep.orbitJacquetFunctor` attaches to
`σ` and `wᵢ`. Since `G ⧸ P_c` is compact, `c-Ind_{P_c}^G σ` is the smooth induction of `σ`
(`Representation.compactInduction_eq_smoothVectors`). For the unnormalised parabolic induction of a
representation of the Levi subgroup of `P_c`, take for `σ` its inflation to `P_c`.

The normalised form of the lemma, which writes the pieces as representations parabolically induced
from Jacquet modules of `σ`, is not proved here.

## Main definitions

* `TauCeti.SmoothRep.jacquetMackeyGradedEquivGL`: the graded pieces for `GL m F`.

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

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {A : Type u} [CommRing A]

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
    (fun _ ↦ exists_compactOpenSubgroup_unitriangularSubgroup_hasUnitProOrder_superset hp) U₀
    isClosed_blockTriangularGroup hw hopen i
    (fun _ ↦ continuousLeviProjection_mem_mackeySubgroup_subgroupOf (w i)) X

end

end SmoothRep

end TauCeti
