/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Fixed points of endomorphisms of topological groups

An isomorphism `e : G ≃ₜ* H` of topological groups which intertwines an endomorphism `F` of `G` with
an endomorphism `F'` of `H` restricts to an isomorphism of topological groups between the subgroups
of fixed points. This is the topological form of `TauCeti.fixedSubgroupCongr`.

## Main definitions

* `ContinuousMulEquiv.fixedSubgroupCongr`: the isomorphism of the subgroups of fixed points.
-/

public section

open TauCeti

namespace ContinuousMulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {F : G →* G} {F' : H →* H}

/-- The isomorphism of topological groups between the subgroups of fixed points induced by an
isomorphism of topological groups intertwining the two endomorphisms. -/
def fixedSubgroupCongr (e : G ≃ₜ* H)
    (he : ((e : G ≃* H) : G →* H).comp F = F'.comp ((e : G ≃* H) : G →* H)) :
    fixedSubgroup F ≃ₜ* fixedSubgroup F' :=
  e.ofSubgroups _ _ (map_fixedSubgroup_eq (e : G ≃* H) he)

@[simp]
theorem coe_fixedSubgroupCongr_apply (e : G ≃ₜ* H)
    (he : ((e : G ≃* H) : G →* H).comp F = F'.comp ((e : G ≃* H) : G →* H))
    (x : fixedSubgroup F) : (e.fixedSubgroupCongr he x : H) = e x :=
  e.coe_ofSubgroups_apply _ x

@[simp]
theorem coe_fixedSubgroupCongr_symm_apply (e : G ≃ₜ* H)
    (he : ((e : G ≃* H) : G →* H).comp F = F'.comp ((e : G ≃* H) : G →* H))
    (y : fixedSubgroup F') : ((e.fixedSubgroupCongr he).symm y : G) = e.symm y :=
  e.coe_ofSubgroups_symm_apply _ y

/-- Forgetting the topology gives `TauCeti.fixedSubgroupCongr`. -/
@[simp]
theorem toMulEquiv_fixedSubgroupCongr (e : G ≃ₜ* H)
    (he : ((e : G ≃* H) : G →* H).comp F = F'.comp ((e : G ≃* H) : G →* H)) :
    (e.fixedSubgroupCongr he : fixedSubgroup F ≃* fixedSubgroup F') =
      TauCeti.fixedSubgroupCongr (e : G ≃* H) he :=
  MulEquiv.ext fun x ↦ Subtype.ext <|
    (e.coe_fixedSubgroupCongr_apply he x).trans
      (TauCeti.coe_fixedSubgroupCongr_apply (e : G ≃* H) he x).symm

end ContinuousMulEquiv
