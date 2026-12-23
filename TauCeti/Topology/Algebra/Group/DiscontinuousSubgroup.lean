/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Discrete subgroups act properly discontinuously and have infinite index

A discrete subgroup `S` of a topological group `G` meets every compact set of `G` in a finite set:
its inclusion tends to the cocompact filter along the cofinite filter
(`Subgroup.tendsto_coe_cofinite_of_isDiscrete`). Hence `S` acts properly discontinuously on `G` by
left multiplication.
Mathlib proves this from the hypothesis that the inclusion `S → G` tends to the cocompact filter
along the cofinite filter (`Subgroup.properlyDiscontinuousSMul_of_tendsto_cofinite`); this file
records it as an instance for subgroups carrying the discrete topology, and for discrete
submodules of a topological module acting by translation, such as a lattice in a real or complex
vector space.

Conversely, in a Hausdorff group, a subgroup meeting some compact neighbourhood of the identity
in a finite set is discrete (`Subgroup.discreteTopology_iff_finite_inter_of_isCompact`). For a group
with a compact open subgroup `U`, such as the finite adele ring of a number field with its integral
adeles, a subgroup `Γ` is therefore discrete exactly when `Γ ∩ U` is finite.

When a Hausdorff group `G` acts properly on a weakly locally compact space `X`, such as a Lie
group acting on a homogeneous space with compact stabilizers, a subgroup `Γ` of `G` acts properly
discontinuously on `X` exactly when it is discrete
(`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`). A discrete subgroup is closed, so it
acts properly; conversely the elements of `Γ` carrying a point `x` into a compact neighbourhood of
`x` are finitely many, and they are the points of `Γ` in a compact neighbourhood of the identity,
the preimage of that neighbourhood under the proper orbit map.

A discrete subgroup of finite index in a Hausdorff topological group makes the whole group
discrete (`Subgroup.discreteTopology_iff_of_finiteIndex`). So when the group has no isolated
points, for instance a nonzero real or complex vector space, every discrete subgroup has infinite
index. In particular the orbit space of translation by a discrete submodule, such as a complex
torus `E / L` with `E ≠ 0`, is infinite.

## Main results

* `Subgroup.properlyDiscontinuousSMul_of_discreteTopology`,
  `AddSubgroup.properlyDiscontinuousVAdd_of_discreteTopology`: a discrete subgroup acts properly
  discontinuously on the ambient group.
* `Submodule.properlyDiscontinuousVAdd_of_discreteTopology`: a discrete submodule acts properly
  discontinuously on the ambient module by translation.
* `Subgroup.discreteTopology_iff_finite_inter_of_isCompact`,
  `AddSubgroup.discreteTopology_iff_finite_inter_of_isCompact`: a subgroup of a Hausdorff group is
  discrete exactly when it meets a given compact neighbourhood of the identity in a finite set.
* `Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`: for a proper action of a Hausdorff
  group on a weakly locally compact space, a subgroup acts properly discontinuously exactly when
  it is discrete.
* `Subgroup.infinite_quotient_of_discreteTopology`,
  `AddSubgroup.infinite_quotient_of_discreteTopology`: a discrete subgroup of a Hausdorff group
  without isolated points has infinite index.
* `Submodule.instInfiniteOrbitRelQuotient`: the orbit space of translation by a discrete
  submodule of a Hausdorff topological module without isolated points is infinite.
-/

public section

/-- A discrete subgroup of a topological group acts properly discontinuously on the group by left
multiplication. -/
@[to_additive /-- A discrete additive subgroup of an additive topological group acts properly
discontinuously on the group by translation. -/]
instance Subgroup.properlyDiscontinuousSMul_of_discreteTopology {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (S : Subgroup G) [DiscreteTopology S] :
    ProperlyDiscontinuousSMul S G :=
  S.properlyDiscontinuousSMul_of_tendsto_cofinite <|
    S.tendsto_coe_cofinite_of_isDiscrete <| isDiscrete_iff_discreteTopology.2 ‹_›

/-- A discrete submodule of a topological module acts properly discontinuously on the module by
translation. -/
instance Submodule.properlyDiscontinuousVAdd_of_discreteTopology {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (p : Submodule R M) [DiscreteTopology p] : ProperlyDiscontinuousVAdd p M :=
  AddSubgroup.properlyDiscontinuousVAdd_of_discreteTopology p.toAddSubgroup

open scoped Topology in
/-- **Discreteness by a compact neighbourhood of the identity.** A subgroup `Γ` of a Hausdorff
topological group is discrete exactly when it meets a compact neighbourhood `U` of the identity in
a finite set. A discrete `Γ` meets every compact set in a finite set
(`Subgroup.finite_preimage_coe_of_isCompact`); conversely, a finite `Γ ∩ U` makes `Γ`, the range
of its inclusion, discrete (`MonoidHom.discreteTopology_range_of_finite_preimage`). -/
@[to_additive /-- **Discreteness by a compact neighbourhood of zero.** An additive subgroup `Γ` of a
Hausdorff additive topological group is discrete exactly when it meets a compact neighbourhood `U`
of zero in a finite set. -/]
theorem Subgroup.discreteTopology_iff_finite_inter_of_isCompact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Γ : Subgroup G) {U : Set G}
    (hU : IsCompact U) (hU1 : U ∈ 𝓝 (1 : G)) :
    DiscreteTopology Γ ↔ ((Γ : Set G) ∩ U).Finite := by
  have hfin : ((Γ : Set G) ∩ U).Finite ↔ (((↑) : Γ → G) ⁻¹' U).Finite := by
    rw [← Subtype.image_preimage_coe]
    exact ⟨fun h ↦ h.of_finite_image Subtype.val_injective.injOn, fun h ↦ h.image _⟩
  rw [hfin]
  refine ⟨fun _ ↦ Γ.finite_preimage_coe_of_isCompact hU, fun h ↦ ?_⟩
  exact Γ.range_subtype ▸ Γ.subtype.discreteTopology_range_of_finite_preimage hU1 h

open scoped Topology in
/-- **Discrete subgroups are those acting properly discontinuously.** Let a Hausdorff topological
group `G` act properly on a nonempty weakly locally compact space `X`. Then a subgroup `Γ` of `G`
acts properly discontinuously on `X` exactly when it is discrete. A discrete subgroup is closed,
hence acts properly, and a proper action of a discrete group is properly discontinuous. Conversely,
for a compact neighbourhood `N` of a point `x`, the elements `g` with `g • x ∈ N` form a compact
neighbourhood of the identity, which a properly discontinuous `Γ` meets in a finite set. -/
theorem Subgroup.properlyDiscontinuousSMul_iff_discreteTopology {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TopologicalSpace X] [MulAction G X]
    [ProperSMul G X] [WeaklyLocallyCompactSpace X] [Nonempty X] (Γ : Subgroup G) :
    ProperlyDiscontinuousSMul Γ X ↔ DiscreteTopology Γ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨N, hN, hNx⟩ := exists_compact_mem_nhds x
    have hU1 : ((· • x) ⁻¹' N : Set G) ∈ 𝓝 (1 : G) :=
      (ProperSMul.isProperMap_smul_const (G := G) x).continuous.continuousAt.preimage_mem_nhds
        (by simpa using hNx)
    rw [Γ.discreteTopology_iff_finite_inter_of_isCompact
      ((ProperSMul.isProperMap_smul_const x).isCompact_preimage hN) hU1]
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
      (isCompact_singleton (x := x)) hN).image Subtype.val).subset ?_
    rintro _ ⟨hg, hgx⟩
    exact ⟨⟨_, hg⟩, ⟨_, ⟨x, rfl, rfl⟩, hgx⟩, rfl⟩
  · have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
    have : T2Space X := t2Space_of_properSMul_of_t1Group (G := G)
    rw [properlyDiscontinuousSMul_iff_properSMul]
    infer_instance

open scoped Topology in
/-- **A discrete subgroup of a group without isolated points has infinite index.** A discrete
subgroup of finite index in a Hausdorff topological group makes the group itself discrete
(`Subgroup.discreteTopology_iff_of_finiteIndex`). -/
@[to_additive /-- **A discrete subgroup of an additive group without isolated points has infinite
index.** A discrete subgroup of finite index in a Hausdorff additive topological group makes the
group itself discrete (`AddSubgroup.discreteTopology_iff_of_finiteIndex`). -/]
theorem Subgroup.infinite_quotient_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [(𝓝[≠] (1 : G)).NeBot] (H : Subgroup G)
    [DiscreteTopology H] : Infinite (G ⧸ H) := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := H.finiteIndex_of_finite_quotient
  have := H.discreteTopology_iff_of_finiteIndex.mp ‹_›
  exact not_isOpen_singleton (1 : G) (isOpen_discrete _)

open scoped Topology in
/-- The orbit space of translation by a discrete submodule of a Hausdorff topological module
without isolated points is infinite, since the submodule has infinite index
(`AddSubgroup.infinite_quotient_of_discreteTopology`). For instance, a complex torus `E / L` with
`E ≠ 0` is infinite. -/
instance Submodule.instInfiniteOrbitRelQuotient {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    [(𝓝[≠] (0 : M)).NeBot] (p : Submodule R M) [DiscreteTopology p] :
    Infinite (AddAction.orbitRel.Quotient p M) :=
  -- `M ⧸ p` is by definition `M ⧸ p.toAddSubgroup`, as in Mathlib's instances on `M ⧸ p`.
  have : Infinite (M ⧸ p) := p.toAddSubgroup.infinite_quotient_of_discreteTopology
  p.orbitRelQuotientAddEquiv.toEquiv.infinite_iff.mpr this
