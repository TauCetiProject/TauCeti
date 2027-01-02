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

## Main results

* `ContinuousMulEquiv.map_trans_fixedSubgroupCongr_symm_eq`: if a group is identified with the
  fixed points of `F'`, and a subgroup of it with the fixed points in `V`, then the identification
  with the fixed points of `F` carries this subgroup to the fixed points in the preimage of `V`.
-/

public section

open TauCeti

namespace ContinuousMulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {F : G →* G} {F' : H →* H}

/-- The isomorphism of topological groups between the subgroups of fixed points induced by an
isomorphism of topological groups intertwining the two endomorphisms. -/
def fixedSubgroupCongr (e : G ≃ₜ* H)
    (he : (e.toMulEquiv : G →* H).comp F = F'.comp (e.toMulEquiv : G →* H)) :
    fixedSubgroup F ≃ₜ* fixedSubgroup F' :=
  e.ofSubgroups _ _ (map_fixedSubgroup_eq e.toMulEquiv he)

@[simp]
theorem coe_fixedSubgroupCongr_apply (e : G ≃ₜ* H)
    (he : (e.toMulEquiv : G →* H).comp F = F'.comp (e.toMulEquiv : G →* H))
    (x : fixedSubgroup F) : (e.fixedSubgroupCongr he x : H) = e x :=
  e.coe_ofSubgroups_apply _ x

@[simp]
theorem coe_fixedSubgroupCongr_symm_apply (e : G ≃ₜ* H)
    (he : (e.toMulEquiv : G →* H).comp F = F'.comp (e.toMulEquiv : G →* H))
    (y : fixedSubgroup F') : ((e.fixedSubgroupCongr he).symm y : G) = e.symm y :=
  e.coe_ofSubgroups_symm_apply _ y

/-- The inverse of `fixedSubgroupCongr`, followed by the ambient isomorphism, is the inclusion. -/
-- Not `@[simp]`: `coe_fixedSubgroupCongr_symm_apply` already rewrites the left side.
theorem apply_coe_fixedSubgroupCongr_symm_apply (e : G ≃ₜ* H)
    (he : (e.toMulEquiv : G →* H).comp F = F'.comp (e.toMulEquiv : G →* H))
    (y : fixedSubgroup F') : e ((e.fixedSubgroupCongr he).symm y) = y := by
  rw [coe_fixedSubgroupCongr_symm_apply, apply_symm_apply]

/-- Forgetting the topology gives `TauCeti.fixedSubgroupCongr`. -/
@[simp]
theorem toMulEquiv_fixedSubgroupCongr (e : G ≃ₜ* H)
    (he : (e.toMulEquiv : G →* H).comp F = F'.comp (e.toMulEquiv : G →* H)) :
    (e.fixedSubgroupCongr he).toMulEquiv = TauCeti.fixedSubgroupCongr e.toMulEquiv he :=
  MulEquiv.ext fun x ↦ Subtype.ext <|
    (e.coe_fixedSubgroupCongr_apply he x).trans
      (TauCeti.coe_fixedSubgroupCongr_apply e.toMulEquiv he x).symm

/-- Let `e : G ≃ₜ* H` intertwine `F` and `F'`, and let `Φ` identify a group `P` with the fixed
points of `F'`. If `Φ` carries the subgroup `U` of `P` onto the fixed points in `V`, then the
induced identification of `P` with the fixed points of `F` carries `U` onto the fixed points in the
preimage of `V`. -/
theorem map_trans_fixedSubgroupCongr_symm_eq {P : Type*} [Group P] [TopologicalSpace P]
    (e : G ≃ₜ* H) (he : (e.toMulEquiv : G →* H).comp F = F'.comp (e.toMulEquiv : G →* H))
    (Φ : P ≃ₜ* fixedSubgroup F') {U : Subgroup P} {V : Subgroup H}
    (hU : U.map ((fixedSubgroup F').subtype.comp Φ.toMonoidHom) = fixedSubgroup F' ⊓ V) :
    U.map ((fixedSubgroup F).subtype.comp (Φ.trans (e.fixedSubgroupCongr he).symm).toMonoidHom) =
      fixedSubgroup F ⊓ V.comap (e.toMulEquiv : G →* H) := by
  refine Subgroup.map_injective (f := (e.toMulEquiv : G →* H)) e.injective ?_
  have h : (e.toMulEquiv : G →* H).comp ((fixedSubgroup F).subtype.comp
      (Φ.trans (e.fixedSubgroupCongr he).symm).toMonoidHom) =
        (fixedSubgroup F').subtype.comp Φ.toMonoidHom := MonoidHom.ext fun x ↦
    e.apply_coe_fixedSubgroupCongr_symm_apply he (Φ x)
  rw [Subgroup.map_map, h, hU, Subgroup.map_inf _ _ _ e.injective,
    map_fixedSubgroup_eq e.toMulEquiv he,
    Subgroup.map_comap_eq_self_of_surjective e.surjective]

end ContinuousMulEquiv
