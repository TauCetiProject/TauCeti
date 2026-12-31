/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Homeomorph
public import TauCeti.Topology.Sheaves.Stalks

/-!
# Sheaves on the open range of an open embedding

An open embedding `k : Y ⟶ Z` is a homeomorphism of `Y` onto its open range
(`Topology.IsOpenEmbedding.toOpensRange`), followed by the inclusion of an open subset of `Z`.
This file provides the resulting comparisons of sheaves, by which constructions for open subsets
carry over to open embeddings. Sheaves are transported along the homeomorphism by the equivalence
`CategoryTheory.Equivalence.sheafCongr` of `Homeomorph.opensCongr`.

* Restriction of sheaves along `k` is restriction to the open range of `k` followed by transport
  back along the homeomorphism onto it
  (`Topology.IsOpenEmbedding.sheafRestrictCompSheafCongrInverseIso`).
* Equivalently, the restriction of a presheaf to the open range is the direct image of its
  restriction along `k` (`Topology.IsOpenEmbedding.restrictOpensRangeIso`).
* A morphism of sheaves whose restriction along `k` is an isomorphism induces isomorphisms of stalks
  at the points of the range of `k`
  (`Topology.IsOpenEmbedding.isIso_stalkFunctor_map_of_isIso_sheafPullback_map`).

## Main definitions

* `Topology.IsOpenEmbedding.restrictOpensRangeIso`,
  `Topology.IsOpenEmbedding.sheafRestrictCompSheafCongrInverseIso`: the two comparisons above.

## Main results

* `Topology.IsOpenEmbedding.isIso_stalkFunctor_map_of_isIso_sheafPullback_map`: the stalk criterion
  above.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u

namespace Topology.IsOpenEmbedding

variable {Y Z : TopCat.{u}} {k : Y ⟶ Z} (hk : IsOpenEmbedding k)

/-- The restriction of a presheaf `P` on `Z` to the open range of `k`, viewed on that open subset,
is the direct image of the restriction of `P` along `k`, under the homeomorphism of `Y` onto the
range of `k`. -/
def restrictOpensRangeIso {A : Type*} [Category* A] (P : Z.Presheaf A) :
    hk.opensRange.isOpenEmbedding.isOpenMap.functor.op ⋙ P ≅
      (TopCat.Presheaf.pushforward A hk.toOpensRange).obj (hk.functor.op ⋙ P) :=
  Functor.isoWhiskerRight (NatIso.op hk.opensMapCompFunctorIso) P

/-- The components of `Topology.IsOpenEmbedding.restrictOpensRangeIso` are restriction maps of
`P`. -/
@[simp]
theorem restrictOpensRangeIso_hom_app {A : Type*} [Category* A] (P : Z.Presheaf A)
    (V : (Opens ((Opens.toTopCat Z).obj hk.opensRange))ᵒᵖ) :
    (hk.restrictOpensRangeIso P).hom.app V = P.map (hk.opensMapCompFunctorIso.hom.app V.unop).op :=
  (rfl)

/-- The components of the inverse of `Topology.IsOpenEmbedding.restrictOpensRangeIso` are
restriction maps of `P`. -/
@[simp]
theorem restrictOpensRangeIso_inv_app {A : Type*} [Category* A] (P : Z.Presheaf A)
    (V : (Opens ((Opens.toTopCat Z).obj hk.opensRange))ᵒᵖ) :
    (hk.restrictOpensRangeIso P).inv.app V = P.map (hk.opensMapCompFunctorIso.inv.app V.unop).op :=
  (rfl)

-- instance search does not identify the open range as a subspace with the corresponding object
-- of `TopCat`, so the continuity instances used below are stated for the former
private instance isContinuous_functor_opensRange :
    hk.opensRange.isOpenEmbedding.isOpenMap.functor.IsContinuous
      (Opens.grothendieckTopology hk.opensRange) (Opens.grothendieckTopology Z) :=
  hk.opensRange.isOpenEmbedding.functor_isContinuous

private instance isContinuous_opensCongr_functor_opensRange :
    (hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.functor.IsContinuous
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology hk.opensRange) :=
  inferInstanceAs
    ((hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.functor.IsContinuous
      (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology ((Opens.toTopCat Z).obj hk.opensRange)))

/-- Restriction of sheaves along an open embedding `k` is restriction to the open range of `k`
followed by transport back along the homeomorphism onto it. -/
def sheafRestrictCompSheafCongrInverseIso (A : Type*) [Category.{u} A] :
    hk.opensRange.sheafRestrict ⋙
        ((hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.sheafCongr
          (Opens.grothendieckTopology Y)
          (Opens.grothendieckTopology ((Opens.toTopCat Z).obj hk.opensRange)) A).inverse ≅
      hk.sheafPullback A :=
  have := hk.functor_isContinuous
  Functor.sheafPushforwardContinuousComp' hk.functorOpensRangeIso A _ _ _

/-- The components of `Topology.IsOpenEmbedding.sheafRestrictCompSheafCongrInverseIso` are
restriction maps between equal open subsets of `Z`. -/
theorem sheafRestrictCompSheafCongrInverseIso_hom_app_hom_app (A : Type*) [Category.{u} A]
    (F : Z.Sheaf A) (V : (Opens Y)ᵒᵖ) :
    ((hk.sheafRestrictCompSheafCongrInverseIso A).hom.app F).hom.app V =
      F.obj.map (hk.functorOpensRangeIso.inv.app V.unop).op :=
  have := hk.functor_isContinuous
  -- the statement reads the open range as an object of `TopCat`, which `rw` and `simp` do not
  -- identify with the subspace of the continuity instances, so the `simps` lemma is used as a term
  Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ _ _

/-- A morphism of sheaves on `Z` whose restriction along the open embedding `k` is an isomorphism
induces an isomorphism of stalks at each point `k y` of the range of `k`. -/
theorem isIso_stalkFunctor_map_of_isIso_sheafPullback_map {A : Type*} [Category.{u} A]
    [HasColimits A] {F G : Z.Sheaf A} (c : F ⟶ G) [IsIso ((hk.sheafPullback A).map c)] (y : Y) :
    IsIso ((TopCat.Presheaf.stalkFunctor A (k y)).map c.hom) :=
  -- restriction along `k` is restriction to the open range followed by an equivalence, so `c` is an
  -- isomorphism over the open range
  have h := (NatIso.isIso_map_iff (hk.sheafRestrictCompSheafCongrInverseIso A) c).2 inferInstance
  have : IsIso (hk.opensRange.sheafRestrict.map c) :=
    (isIso_iff_of_reflects_iso _
      ((hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.sheafCongr
        (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology ((Opens.toTopCat Z).obj hk.opensRange)) A).inverse).1 h
  hk.opensRange.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map c ⟨y, rfl⟩

end Topology.IsOpenEmbedding
