/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.Generation.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.PGroup
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.GroupTheory.Divisible.FiniteCotype
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Finiteness of `H¹` over a topologically finitely generated group

A continuous `1`-cocycle into a `T1` module is determined by its values on a topological generating
set (`TauCeti.ContCohomology.eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top`). Over a
topologically finitely generated group, restriction to a finite topological generating set is
therefore an injection of the continuous `1`-cocycles with values in `M` into a finite power of `M`.

If `M` is finite and discrete (for a finite module this is the `T1` condition), the cocycles thus
form a finite group, and so does `H¹(G, M)`. If `M` is a `p`-group with finite `p`-torsion, that
is, algebraically, a finite sum of copies of `ℚ_p/ℤ_p` and a finite group, then the cocycles, and
hence `H¹(G, M)`, are again such a group. Finite generation cannot be dropped: for an infinite
product `G` of copies of `ℤ/p` and the trivial action on `ℚ_p/ℤ_p`, the group `H¹(G, ℚ_p/ℤ_p)` is
an infinite group killed by `p`.

## Main results

* `TauCeti.IsTopologicallyFinitelyGenerated.finite_Z1` and
  `TauCeti.IsTopologicallyFinitelyGenerated.finite_H1`: over a topologically finitely generated
  group, `Z¹(G, M)` and `H¹(G, M)` are finite for every finite discrete `G`-module `M`.
* `TauCeti.IsTopologicallyFinitelyGenerated.isAddPGroup_H1` and
  `TauCeti.IsTopologicallyFinitelyGenerated.finite_torsionBy_H1`: over a topologically finitely
  generated group, `H¹(G, M)` is a `p`-group with finite `p`-torsion for every `T1` topological
  `G`-module `M` which is a `p`-group with finite `p`-torsion.
-/

public section

open scoped AddSubgroup

namespace TauCeti

open ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction G M]

variable (M) in
/-- Over a topologically finitely generated group `G`, restriction to some finite subset of `G` is
injective on the continuous `1`-cocycles with values in a `T1` topological module. -/
theorem IsTopologicallyFinitelyGenerated.exists_injective_restrict_Z1
    (hG : IsTopologicallyFinitelyGenerated G) :
    ∃ s : Finset G, Function.Injective fun (f : Z1 G M) (x : s) ↦ (f : G → M) x := by
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.1 hG
  exact ⟨s, fun f f' h ↦ Subtype.ext (eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top
    f.property f'.property hs fun x hx ↦ congrFun h ⟨x, hx⟩)⟩

/-- **Finiteness of the continuous `1`-cocycles.** Over a topologically finitely generated group,
the continuous `1`-cocycles with values in a finite discrete module form a finite group: restriction
to a finite topological generating set is injective. -/
theorem IsTopologicallyFinitelyGenerated.finite_Z1 (hG : IsTopologicallyFinitelyGenerated G)
    [Finite M] : Finite (Z1 G M) := by
  obtain ⟨s, hs⟩ := hG.exists_injective_restrict_Z1 M
  exact Finite.of_injective _ hs

/-- **Finiteness of `H¹`.** Over a topologically finitely generated group, `H¹(G, M)` is finite for
every finite discrete `G`-module `M`. -/
theorem IsTopologicallyFinitelyGenerated.finite_H1 (hG : IsTopologicallyFinitelyGenerated G)
    [ContinuousSMul G M] [Finite M] : Finite (H1 G M) :=
  have := hG.finite_Z1 (M := M)
  Finite.of_surjective _ (QuotientAddGroup.mk'_surjective ((B1 G M).addSubgroupOf (Z1 G M)))

variable {p : ℕ}

/-- Over a topologically finitely generated group, the continuous `1`-cocycles with values in a
`T1` topological module which is a `p`-group form a `p`-group. -/
theorem IsTopologicallyFinitelyGenerated.isAddPGroup_Z1 (hG : IsTopologicallyFinitelyGenerated G)
    (hM : IsAddPGroup p M) : IsAddPGroup p (Z1 G M) := by
  obtain ⟨s, hs⟩ := hG.exists_injective_restrict_Z1 M
  exact (IsAddPGroup.pi fun _ : s ↦ hM).of_injective
    (AddMonoidHom.pi fun x : s ↦ (Pi.evalAddMonoidHom _ (x : G)).comp (Z1 G M).subtype) hs

/-- Over a topologically finitely generated group, `H¹(G, M)` is a `p`-group for every `T1`
topological `G`-module `M` which is a `p`-group. -/
theorem IsTopologicallyFinitelyGenerated.isAddPGroup_H1 (hG : IsTopologicallyFinitelyGenerated G)
    [ContinuousSMul G M] (hM : IsAddPGroup p M) : IsAddPGroup p (H1 G M) :=
  (hG.isAddPGroup_Z1 hM).to_quotient _

/-- Over a topologically finitely generated group, the continuous `1`-cocycles with values in a
`T1` topological module with finite `p`-torsion have finite `p`-torsion. -/
theorem IsTopologicallyFinitelyGenerated.finite_torsionBy_Z1
    (hG : IsTopologicallyFinitelyGenerated G) [Finite M[p]] : Finite (Z1 G M)[p] := by
  obtain ⟨s, hs⟩ := hG.exists_injective_restrict_Z1 M
  have : Finite (s → M)[p] :=
    Finite.of_equiv _ (AddSubgroup.torsionByPiEquiv (fun _ : s ↦ M) p).symm.toEquiv
  exact AddMonoidHom.finite_torsionBy_of_injective
    (AddMonoidHom.pi fun x : s ↦ (Pi.evalAddMonoidHom _ (x : G)).comp (Z1 G M).subtype) hs

/-- **Finite cotype of `H¹`.** Over a topologically finitely generated group, `H¹(G, M)` has finite
`p`-torsion for every `T1` topological `G`-module `M` which is a `p`-group with finite
`p`-torsion. -/
theorem IsTopologicallyFinitelyGenerated.finite_torsionBy_H1 [NeZero p]
    (hG : IsTopologicallyFinitelyGenerated G) [ContinuousSMul G M] (hM : IsAddPGroup p M)
    [Finite M[p]] : Finite (H1 G M)[p] :=
  have := hG.finite_torsionBy_Z1 (M := M) (p := p)
  (H1pi G M).finite_torsionBy_of_surjective (QuotientAddGroup.mk'_surjective _)
    ((hG.isAddPGroup_Z1 hM).to_addSubgroup _)

end TauCeti
