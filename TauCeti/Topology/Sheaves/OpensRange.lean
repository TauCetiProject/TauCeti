/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Category.TopCat.Opens

/-!
# Sheaves on the open range of an open embedding

An open embedding `k : Y ⟶ Z` is a homeomorphism of `Y` onto its open range, followed by the
inclusion of an open subset of `Z`. This file provides this factorization and the resulting
comparisons of sheaves, by which constructions for open subsets carry over to open embeddings.

* The direct image of sheaves along a homeomorphism is left adjoint to restriction along it
  (`IsHomeomorph.sheafPushforwardAdjunction`), and the unit of this adjunction is an isomorphism.
* Restriction of sheaves along `k` is restriction to the open range of `k` followed by restriction
  along the homeomorphism onto it (`Topology.IsOpenEmbedding.sheafRestrictCompSheafPullbackIso`).
* Equivalently, the restriction of a presheaf to the open range is the direct image of its
  restriction along `k` (`Topology.IsOpenEmbedding.restrictOpensRangeIso`).

## Main definitions

* `Topology.IsOpenEmbedding.opensRange`, `Topology.IsOpenEmbedding.toOpensRange`: the range of an
  open embedding as an open set, and the map of the source onto it.
* `IsHomeomorph.opensMapAdjunction`: for a homeomorphism, the preimage functor on opens is left
  adjoint to the image functor.
* `IsHomeomorph.sheafPushforwardAdjunction`: the adjunction between direct image and restriction
  along a homeomorphism.
* `Topology.IsOpenEmbedding.restrictOpensRangeIso`,
  `Topology.IsOpenEmbedding.sheafRestrictCompSheafPullbackIso`: the two comparisons above.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace IsHomeomorph

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsHomeomorph f)

/-- For a homeomorphism `f`, the preimage functor on open sets is left adjoint to the image functor:
`f⁻¹ V ≤ U` exactly when `V ≤ f(U)`. -/
def opensMapAdjunction : Opens.map f ⊣ hf.isOpenMap.functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv V U :=
        { toFun g := homOfLE fun y hy ↦ by
            obtain ⟨x, rfl⟩ := hf.surjective y
            exact ⟨x, g.le hy, rfl⟩
          invFun g := homOfLE fun x hx ↦ by
            obtain ⟨x', hx', h⟩ := g.le hx
            exact hf.injective h ▸ hx'
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ } }

variable (A : Type*) [Category.{u} A]

/-- Direct image of sheaves along a homeomorphism is left adjoint to restriction along it. -/
def sheafPushforwardAdjunction :
    TopCat.Sheaf.pushforward A f ⊣ hf.isOpenEmbedding.sheafPullback A :=
  have := hf.isOpenEmbedding.functor_isContinuous
  hf.opensMapAdjunction.sheafPushforwardContinuous _ _

/-- The unit `F ⟶ (f_* F)|_X` of the adjunction between direct image and restriction along a
homeomorphism `f` is an isomorphism. -/
instance isIso_sheafPushforwardAdjunction_unit : IsIso (hf.sheafPushforwardAdjunction A).unit := by
  have h (F : X.Sheaf A) (U : (Opens X)ᵒᵖ) :
      IsIso (((hf.sheafPushforwardAdjunction A).unit.app F).hom.app U) := by
    -- the component is a restriction map of `F` between equal open sets
    have : IsIso (hf.opensMapAdjunction.counit.app U.unop) :=
      ⟨homOfLE fun x hx ↦ ⟨x, hx, rfl⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have e : ((hf.sheafPushforwardAdjunction A).unit.app F).hom.app U =
        F.obj.map (hf.opensMapAdjunction.counit.app U.unop).op := by
      have := hf.isOpenEmbedding.functor_isContinuous
      -- `simp` leaves the two sides equal up to unfolding the composites of functors on opens
      simp only [sheafPushforwardAdjunction,
        Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
      rfl
    rw [e]
    exact Functor.map_isIso F.obj _
  have (F : X.Sheaf A) : IsIso ((hf.sheafPushforwardAdjunction A).unit.app F) :=
    have : IsIso ((sheafToPresheaf _ A).map ((hf.sheafPushforwardAdjunction A).unit.app F)) :=
      (NatTrans.isIso_iff_isIso_app _).2 (h F)
    isIso_of_reflects_iso _ (sheafToPresheaf _ A)
  exact NatIso.isIso_of_isIso_app _

end IsHomeomorph

namespace Topology.IsOpenEmbedding

variable {Y Z : TopCat.{u}} {k : Y ⟶ Z} (hk : IsOpenEmbedding k)

/-- The range of an open embedding, as an open set. -/
abbrev opensRange : Opens Z := ⟨Set.range k, hk.isOpen_range⟩

/-- The source of an open embedding, mapped onto its open range. -/
abbrev toOpensRange : Y ⟶ (Opens.toTopCat Z).obj hk.opensRange :=
  TopCat.ofHom hk.isEmbedding.toHomeomorph.toContinuousMap

/-- An open embedding is a homeomorphism onto its open range. -/
theorem isHomeomorph_toOpensRange : IsHomeomorph hk.toOpensRange :=
  hk.isEmbedding.toHomeomorph.isHomeomorph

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

/-- For an open embedding `k : Y ⟶ Z`, the image in `Z` of an open subset of `Y`, computed through
the open range of `k`, is its image under `k`. -/
def functorOpensRangeIso :
    hk.isHomeomorph_toOpensRange.isOpenMap.functor ⋙
        hk.opensRange.isOpenEmbedding.isOpenMap.functor ≅ hk.isOpenMap.functor :=
  NatIso.ofComponents fun _ ↦ eqToIso <| Opens.ext <| Set.image_image _ _ _

/-- Restriction of sheaves along an open embedding `k` is restriction to the open range of `k`
followed by restriction along the homeomorphism onto it. -/
def sheafRestrictCompSheafPullbackIso (A : Type*) [Category.{u} A] :
    hk.opensRange.sheafRestrict ⋙
        hk.isHomeomorph_toOpensRange.isOpenEmbedding.sheafPullback A ≅ hk.sheafPullback A :=
  have := hk.functor_isContinuous
  -- instance search does not identify the open range as a subspace with the corresponding object
  -- of `TopCat`, so the two continuity instances are stated for the former
  have : hk.opensRange.isOpenEmbedding.isOpenMap.functor.IsContinuous
      (Opens.grothendieckTopology hk.opensRange) (Opens.grothendieckTopology Z) :=
    hk.opensRange.isOpenEmbedding.functor_isContinuous
  have : hk.isHomeomorph_toOpensRange.isOpenMap.functor.IsContinuous
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology hk.opensRange) :=
    hk.isHomeomorph_toOpensRange.isOpenEmbedding.functor_isContinuous
  Functor.sheafPushforwardContinuousComp' hk.functorOpensRangeIso A _ _ _

/-- The components of `Topology.IsOpenEmbedding.sheafRestrictCompSheafPullbackIso` are restriction
maps between equal open subsets of `Z`. -/
theorem sheafRestrictCompSheafPullbackIso_hom_app_hom_app (A : Type*) [Category.{u} A]
    (F : Z.Sheaf A) (V : (Opens Y)ᵒᵖ) :
    ((hk.sheafRestrictCompSheafPullbackIso A).hom.app F).hom.app V =
      F.obj.map (hk.functorOpensRangeIso.inv.app V.unop).op :=
  Category.id_comp (F.obj.map _)

end Topology.IsOpenEmbedding
