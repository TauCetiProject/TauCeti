/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Commutator
public import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Closed commutator subgroups in profinite groups

In a profinite group `G`, the closed commutator subgroup of two subgroups `A` and `B` is
determined by the finite quotients of `G`:
`closure ⁅A, B⁆ = ⋂_U closure ⁅A·U, B·U⁆`, the intersection over the open normal subgroups `U` of
`G` (`Subgroup.topologicalClosure_commutator_eq_iInf`). One inclusion is monotonicity. For the
other, `⁅A·U, B·U⁆ ≤ ⁅A, B⁆·U` because `U` is normal, and `⁅A, B⁆·U` is open, hence closed; the
intersection of the `⁅A, B⁆·U` is `closure ⁅A, B⁆`.

For a normal subgroup `N` each `N·U` is itself an open normal subgroup containing `N`, so
`closure ⁅N, N⁆` is the intersection of the closed commutator subgroups of the
open normal subgroups `H ⊇ N`
(`Subgroup.topologicalClosure_commutator_self_eq_iInf_le`). Equivalently, the topological
abelianization of `N` is the inverse limit of those of the open normal `H ⊇ N`. Applied to an
absolute Galois group `G_K` and `N = G_K^[m]`, the `H` are the absolute Galois groups of the finite
Galois extensions of `K` inside the fixed field of `G_K^[m]`, which is how the centre of the
solvable quotient `G_K^{m+1}` is controlled through finite extensions [Hyeon 2025, Prop. A.1].

## Main results

* `Subgroup.topologicalClosure_commutator_eq_iInf`:
  `closure ⁅A, B⁆ = ⨅ U, closure ⁅A ⊔ U, B ⊔ U⁆` over the open normal subgroups `U`.
* `Subgroup.topologicalClosure_commutator_self_eq_iInf_le`: for `N` normal,
  `closure ⁅N, N⁆ = ⨅ H, closure ⁅H, H⁆` over the open normal subgroups `H ≥ N`.

## References

* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, proof of Prop. A.1.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **The closed commutator subgroup through the finite quotients.** In a profinite group, the
closure of `⁅A, B⁆` is the intersection of the closures of `⁅A ⊔ U, B ⊔ U⁆` over the open normal
subgroups `U`. -/
theorem topologicalClosure_commutator_eq_iInf (A B : Subgroup G) :
    ⁅A, B⁆.topologicalClosure =
      ⨅ U : OpenNormalSubgroup G, ⁅A ⊔ U.toSubgroup, B ⊔ U.toSubgroup⁆.topologicalClosure := by
  refine le_antisymm (le_iInf fun U => topologicalClosure_mono
    (commutator_mono le_sup_left le_sup_left)) ?_
  rw [topologicalClosure_eq_iInf_sup_openNormalSubgroup]
  -- `⁅A, B⁆ ⊔ U` is open, hence closed, and contains `⁅A ⊔ U, B ⊔ U⁆`
  exact iInf_mono fun U => topologicalClosure_minimal _ (commutator_sup_sup_le A B)
    (isClosed_of_isOpen _ (isOpen_mono le_sup_right U.toOpenSubgroup.isOpen))

/-- In a profinite group, the closure of the commutator subgroup `⁅N, N⁆` of a normal subgroup `N`
is the intersection of the closed commutator subgroups `closure ⁅H, H⁆` of the open normal
subgroups `H` containing `N`. -/
theorem topologicalClosure_commutator_self_eq_iInf_le (N : Subgroup G) [N.Normal] :
    ⁅N, N⁆.topologicalClosure = ⨅ (H : OpenNormalSubgroup G) (_ : N ≤ H.toSubgroup),
      ⁅H.toSubgroup, H.toSubgroup⁆.topologicalClosure := by
  refine le_antisymm (le_iInf₂ fun H hH => topologicalClosure_mono (commutator_mono hH hH)) ?_
  rw [topologicalClosure_commutator_eq_iInf]
  -- the subgroup `N ⊔ U` is itself an open normal subgroup containing `N`
  refine le_iInf fun U => iInf₂_le_of_le
    ⟨⟨N ⊔ U.toSubgroup, isOpen_mono le_sup_right U.toOpenSubgroup.isOpen⟩, inferInstance⟩
    le_sup_left le_rfl

end Subgroup
