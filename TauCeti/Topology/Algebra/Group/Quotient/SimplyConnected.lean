/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.CoveringLift
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# Simply connected groups over discrete quotients

Let `D` be a discrete normal subgroup of a topological group `G`, and let `P` be a simply
connected, locally path connected group. If a continuous homomorphism `P → G ⧸ D` is a local
homeomorphism, then it has a lift `P → G` that is again a local homeomorphism, and the range of
this lift is the identity component of `G`. In particular that component is open. Uniqueness of
the lift is `IsCoveringMap.existsUnique_continuousMonoidHom_lifts`, and discreteness of its kernel
follows from `MonoidHom.discreteTopology_ker_of_isLocalHomeomorph`. The additive version is
`AddSubgroup.exists_lift_isLocalHomeomorph`.

Taking `P` to be a real vector group gives the covering presentation used to classify groups
locally isomorphic to a vector group, before classifying discrete subgroups of that vector group.

## References

* C. Chevalley, *Theory of Lie Groups I*, Princeton University Press (1946), Chapter II,
  § VII (covering groups).
-/

public section

open Topology

namespace Subgroup

variable {G P : Type*} [Group G] [Group P] [TopologicalSpace G] [TopologicalSpace P]
  [IsTopologicalGroup G] [IsTopologicalGroup P]
  [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]

/-- A local-homeomorphism homomorphism from a simply connected, locally path connected group
to a quotient by a discrete normal subgroup lifts to a local-homeomorphism homomorphism.
The lifted homomorphism is onto the identity component, which is therefore open. -/
@[to_additive /-- A local-homeomorphism additive homomorphism from a simply connected, locally
path connected additive group to a quotient by a discrete subgroup lifts to a local-homeomorphism
additive homomorphism. The lifted homomorphism is onto the identity component, which is therefore
open. -/]
theorem exists_lift_isLocalHomeomorph (D : Subgroup G) [D.Normal] [DiscreteTopology D]
    (f : P →ₜ* G ⧸ D) (hf : IsLocalHomeomorph f) :
    ∃ F : P →ₜ* G, (QuotientTopGroup.mk D).comp F = f ∧ IsLocalHomeomorph F ∧
      F.range = connectedComponentOfOne G := by
  have hp : IsCoveringMap (QuotientTopGroup.mk D) :=
    (D.isQuotientCoveringMap
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap
  obtain ⟨F, hF, -⟩ := hp.existsUnique_continuousMonoidHom_lifts f
  have hcomp : (QuotientTopGroup.mk D) ∘ F = f := congrArg DFunLike.coe hF
  have hlocal : IsLocalHomeomorph F :=
    (hcomp.symm ▸ hf).of_comp hp.isLocalHomeomorph F.continuous
  refine ⟨F, hF, hlocal, MonoidHom.range_eq_connectedComponentOfOne F.continuous
    hlocal.isOpenMap.isOpen_range ?_⟩
  simp [connectedComponentOfOne_eq_top]

end Subgroup
