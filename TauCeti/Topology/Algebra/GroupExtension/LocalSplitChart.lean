/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

/-!
# Existence of local split charts

A topological extension of a nonarchimedean group by a discrete group, with a topological group as
total group, has a local split chart.

The structure `TauCeti.TopologicalGroupExtension` bundles its total group, and it has a commutative
kernel with a prescribed action, as continuous cohomology requires. In
`TauCeti.TopologicalExtension` the total group is a parameter, the kernel is arbitrary and no
action is prescribed. `TauCeti.TopologicalGroupExtension.toTopologicalExtension` compares the two.

## Main definitions

* `TauCeti.TopologicalGroupExtension.toTopologicalExtension`: the underlying topological
  extension.

## Main results

* `TauCeti.TopologicalExtension.nonempty_localSplitChart`: a topological extension of a
  nonarchimedean group by a discrete group, with a topological group as total group, has a local
  split chart.

## References

* M. Kisin, *mod `p` points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  819–914, §3.1.1.
-/

public section

open Topology

namespace TauCeti

namespace TopologicalExtension

variable {N E G : Type*} [Group N] [TopologicalSpace N] [Group E] [TopologicalSpace E] [Group G]
  [TopologicalSpace G] (T : TopologicalExtension N E G)

/-- **A topological extension of a nonarchimedean group by a discrete group, with a topological
group as total group, has a local split chart.** -/
theorem nonempty_localSplitChart [IsTopologicalGroup E] [NonarchimedeanGroup G]
    [DiscreteTopology N] : Nonempty T.LocalSplitChart := by
  -- A continuous normalized section fails to be multiplicative by a kernel element that depends
  -- continuously on the two arguments. The kernel is discrete, so this element is `1` on the
  -- square of an open subgroup.
  obtain ⟨σ, hσ, hσ1⟩ := GroupExtension.exists_continuous_section_of_isOpenMap T.isEmbedding_inl
    T.isOpenQuotientMap_rightHom.isOpenMap
  obtain ⟨W, hW, h1W, hinj⟩ := GroupExtension.exists_isOpen_injOn_rightHom T.isEmbedding_inl
  have hc : Continuous fun p : G × G ↦ σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹ := by fun_prop
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.prod_self_subset
    (hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa [hσ1] using h1W)))
  have hmul (u v : V) : σ (u * v) = σ u * σ v := by
    have h : σ u * σ v * (σ (u * v))⁻¹ ∈ W := hV (Set.mk_mem_prod u.property v.property)
    exact (mul_inv_eq_one.1 (hinj h h1W (by simp))).symm
  exact ⟨{
    domain := V
    localSection :=
      { toFun u := σ u
        map_one' := by simpa using hσ1
        map_mul' u v := by simpa using hmul u v
        continuous_toFun := hσ.comp continuous_subtypeVal }
    rightHom_localSection u := σ.rightHom_section u }⟩

end TopologicalExtension

namespace TopologicalGroupExtension

variable {G M : Type*} [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
  [MulDistribMulAction G M]

/-- An extension of topological groups with a commutative kernel and a prescribed action is a
topological extension. -/
def toTopologicalExtension (X : TopologicalGroupExtension G M) : TopologicalExtension M X.E G where
  toGroupExtension := X.toGroupExtension
  isEmbedding_inl := X.isEmbedding_inl
  isQuotientMap_rightHom := X.isOpenMap_rightHom.isQuotientMap X.continuous_rightHom
    X.toGroupExtension.rightHom_surjective

/-- Forgetting the prescribed action does not change the underlying extension of groups. -/
@[simp]
theorem toTopologicalExtension_toGroupExtension (X : TopologicalGroupExtension G M) :
    X.toTopologicalExtension.toGroupExtension = X.toGroupExtension :=
  (rfl)

end TopologicalGroupExtension

end TauCeti
