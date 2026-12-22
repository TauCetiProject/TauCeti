/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.CategoryTheory.Groupoid.Bibundle.Morita

/-!
# Coarse spaces of a biprincipal bibundle

The coarse space of a groupoid `C` with a topology on its objects is the quotient
`Quotient (isIsomorphicSetoid C)` of its objects by isomorphism, with the quotient topology. Let
`C` and `D` act on maps `p : X → C` and `q : X → D` from a topological space `X` by commuting
actions, a bibundle (`TauCeti.GroupoidAction.IsBibundle p q`).

If the action of the groupoid `D` is principal over `p`, the bibundle induces the map of coarse
spaces `[p x] ↦ [q x]` (`TauCeti.GroupoidAction.IsBibundle.isomorphismClassesMap`). This file shows
that it is continuous when `p` is a quotient map and `q` is continuous
(`TauCeti.GroupoidAction.IsBibundle.continuous_isomorphismClassesMap`): the projection of `X` to
the coarse space of `C` through `p` is then a quotient map, and the map of coarse spaces composed
with it is the continuous projection of `X` to the coarse space of `D` through `q`. For a
biprincipal bibundle whose anchors are both quotient maps, the bijection of coarse spaces is
therefore a homeomorphism
(`TauCeti.GroupoidAction.IsBibundle.isomorphismClassesHomeomorph`): Morita equivalent groupoids
have homeomorphic coarse spaces. No topology on the arrows is used.

The anchors of a principal bundle are quotient maps in the cases of interest. For a smooth
principal action of a Lie groupoid the base map is a surjective submersion, hence an open quotient
map (`TauCeti.IsPrincipalLieGroupoidAction.isOpenQuotientMap`).

## Main definitions

* `TauCeti.GroupoidAction.IsBibundle.isomorphismClassesHomeomorph`: the homeomorphism of coarse
  spaces of a biprincipal bibundle whose anchors are quotient maps.

## Main results

* `TauCeti.GroupoidAction.IsBibundle.continuous_isomorphismClassesMap`: the map of coarse spaces of
  a right principal bibundle is continuous.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalent
  groupoids have homeomorphic orbit spaces).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Contemp. Math. 310 (2002), Section 2
  (the coarse space of an orbifold groupoid and its invariance under Morita equivalence).
-/

public section

noncomputable section

open CategoryTheory Topology

namespace TauCeti

namespace GroupoidAction

namespace IsBibundle

variable {C : Type*} [Category C] {D : Type*} [Category D] {X : Type*} {p : X → C} {q : X → D}
  [GroupoidAction C p] [GroupoidAction D q] (hb : IsBibundle p q)
  [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace D]
include hb

/-- **The map of coarse spaces of a right principal bibundle is continuous** when the anchor `p`
is a quotient map and `q` is continuous. -/
theorem continuous_isomorphismClassesMap [IsGroupoid D] (hD : IsPrincipal q p)
    (hp : IsQuotientMap p) (hq : Continuous q) :
    Continuous (hb.isomorphismClassesMap hD hp.surjective) := by
  rw [(isQuotientMap_quotient_mk'.comp hp).continuous_iff]
  exact (hb.isomorphismClassesMap_comp_mk hD hp.surjective).symm ▸
    continuous_quotient_mk'.comp hq

variable [IsGroupoid C] [IsGroupoid D] (hC : IsPrincipal p q) (hD : IsPrincipal q p)
  (hp : IsQuotientMap p) (hq : IsQuotientMap q)

/-- **A biprincipal bibundle identifies the coarse spaces.** For a bibundle between groupoids
whose actions are principal over the anchors `q` and `p`, both quotient maps, the bijection of
coarse spaces sending the isomorphism class of `p x` to that of `q x` is a homeomorphism. -/
def isomorphismClassesHomeomorph :
    Quotient (isIsomorphicSetoid C) ≃ₜ Quotient (isIsomorphicSetoid D) where
  toEquiv := hb.isomorphismClassesEquiv hC hD hp.surjective hq.surjective
  continuous_toFun := by
    rw [Equiv.toFun_as_coe, coe_isomorphismClassesEquiv]
    exact hb.continuous_isomorphismClassesMap hD hp hq.continuous
  continuous_invFun := by
    rw [Equiv.invFun_as_coe, coe_isomorphismClassesEquiv_symm]
    exact hb.symm.continuous_isomorphismClassesMap hC hq hp.continuous

@[simp]
theorem coe_isomorphismClassesHomeomorph :
    ⇑(hb.isomorphismClassesHomeomorph hC hD hp hq) =
      hb.isomorphismClassesMap hD hp.surjective :=
  hb.coe_isomorphismClassesEquiv hC hD hp.surjective hq.surjective

@[simp]
theorem coe_isomorphismClassesHomeomorph_symm :
    ⇑(hb.isomorphismClassesHomeomorph hC hD hp hq).symm =
      hb.symm.isomorphismClassesMap hC hq.surjective :=
  hb.coe_isomorphismClassesEquiv_symm hC hD hp.surjective hq.surjective

end IsBibundle

end GroupoidAction

end TauCeti
