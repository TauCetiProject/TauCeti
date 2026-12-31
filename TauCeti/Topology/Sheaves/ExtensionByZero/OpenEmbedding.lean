/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero
public import TauCeti.Topology.Sheaves.OpensRange
public import TauCeti.Topology.Sheaves.Stalks

/-!
# Extension by zero along an open embedding

For an open subset `U` of a space, `TopologicalSpace.Opens.extendByZero` extends sheaves on `U` by
zero. This file extends sheaves by zero along an arbitrary open embedding `k : Y ⟶ Z`: transport a
sheaf on `Y` along the homeomorphism of `Y` onto the open range of `k`, then extend by zero from
that open subset. The resulting functor `k_!` is left adjoint to restriction along `k`, and `k_! F`
restricts to `F` on `Y`. If the coefficient category has colimits, the stalk of `k_! F` at `k y` is
the stalk of `F` at `y`, and if it also has a zero object, the stalks of `k_! F` off the range of
`k` are zero.

## Main definitions

* `Topology.IsOpenEmbedding.extendByZero`: extension by zero of sheaves along `k`, which is
  transport to the open range followed by extension by zero from it
  (`Topology.IsOpenEmbedding.extendByZeroIso`).
* `Topology.IsOpenEmbedding.extendByZeroAdjunction`: extension by zero along `k` is left adjoint to
  restriction along `k`.
* `Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso`: the restriction of `k_! F` to `Y`
  is `F`, naturally in `F`, by the inverse of the unit of the adjunction.
* `Topology.IsOpenEmbedding.extendByZeroCompStalkFunctorIso`: the stalk of `k_! F` at `k y` is the
  stalk of `F` at `y`, naturally in `F`.

## Main results

* `Topology.IsOpenEmbedding.isIso_extendByZeroAdjunction_unit`: the unit of the adjunction is an
  isomorphism.
* `Topology.IsOpenEmbedding.isZero_stalk_extendByZero_obj`: for coefficients with colimits and a
  zero object, the stalks of `k_! F` off the range of `k` are zero.
* `Topology.IsOpenEmbedding.isIso_extendByZeroAdjunction_counit_app_iff`: the counit
  `k_! (F|_Y) ⟶ F` is an isomorphism exactly when the stalks of `F` off the range of `k` vanish.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Exercise II.1.19.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology

universe u

namespace Topology.IsOpenEmbedding

variable {Y Z : TopCat.{u}} {k : Y ⟶ Z} (hk : IsOpenEmbedding k)

section Functor

variable (A : Type*) [Category* A]
  [((Opens.grothendieckTopology Z).overPullback A hk.opensRange).IsRightAdjoint]

/-- Extension by zero of sheaves along an open embedding `k : Y ⟶ Z`: transport to the
range of `k`, followed by extension by zero from this open subset of `Z`. -/
def extendByZero : Y.Sheaf A ⥤ Z.Sheaf A :=
  TopCat.Sheaf.pushforward _ hk.toOpensRange ⋙ hk.opensRange.extendByZero _

/-- Extension by zero along `k` is transport to the open range of `k` followed by extension by zero
from that open subset. -/
def extendByZeroIso :
    hk.extendByZero A ≅ TopCat.Sheaf.pushforward _ hk.toOpensRange ⋙ hk.opensRange.extendByZero _ :=
  Iso.refl _

end Functor

section Adjunction

variable (A : Type*) [Category.{u} A]
  [((Opens.grothendieckTopology Z).overPullback A hk.opensRange).IsRightAdjoint]

/-- Extension by zero along an open embedding `k` is left adjoint to restriction along `k`. -/
def extendByZeroAdjunction : hk.extendByZero A ⊣ hk.sheafPullback A :=
  -- direct image along the homeomorphism onto the open range is, definitionally, the functor of
  -- the equivalence of sheaf categories `CategoryTheory.Equivalence.sheafCongr`
  (((hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.sheafCongr
      (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology ((Opens.toTopCat Z).obj hk.opensRange)) A).toAdjunction.comp
    (hk.opensRange.extendByZeroAdjunction A)).ofNatIsoRight (hk.sheafRestrictCompSheafPullbackIso A)

/-- Extension by zero along `k` is additive because its right adjoint is additive. -/
instance extendByZero_additive [Preadditive A] : (hk.extendByZero A).Additive :=
  have := hk.functor_isContinuous
  have : (hk.sheafPullback A).Additive :=
    inferInstanceAs (hk.functor.sheafPushforwardContinuous A _ _).Additive
  (hk.extendByZeroAdjunction A).left_adjoint_additive

/-- Extension by zero along `k` is a left adjoint, so it preserves all colimits. -/
instance isLeftAdjoint_extendByZero : (hk.extendByZero A).IsLeftAdjoint :=
  (hk.extendByZeroAdjunction A).isLeftAdjoint

/-- The unit `F ⟶ (k_! F)|_Y` of the adjunction between extension by zero and restriction along `k`
is an isomorphism: extension by zero is fully faithful. -/
instance isIso_extendByZeroAdjunction_unit : IsIso (hk.extendByZeroAdjunction A).unit :=
  -- extension by zero along `k` is an equivalence followed by a left adjoint with invertible unit
  have h : (hk.extendByZero A).FullyFaithful :=
    ((hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.sheafCongr
        (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology ((Opens.toTopCat Z).obj hk.opensRange))
        A).fullyFaithfulFunctor.comp
      (hk.opensRange.extendByZeroAdjunction A).fullyFaithfulLOfIsIsoUnit
  have := h.full
  have := h.faithful
  inferInstance

/-- The restriction to `Y` of the extension by zero of a sheaf along `k : Y ⟶ Z` is the sheaf
itself, by the inverse of the unit of `Topology.IsOpenEmbedding.extendByZeroAdjunction`. -/
def extendByZeroCompSheafPullbackIso : hk.extendByZero A ⋙ hk.sheafPullback A ≅ 𝟭 _ :=
  (asIso (hk.extendByZeroAdjunction A).unit).symm

/-- The inverse of `Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso` is the unit of
`Topology.IsOpenEmbedding.extendByZeroAdjunction`. -/
@[simp]
theorem extendByZeroCompSheafPullbackIso_inv_app (F : Y.Sheaf A) :
    (hk.extendByZeroCompSheafPullbackIso A).inv.app F =
      (hk.extendByZeroAdjunction A).unit.app F := by
  simp [extendByZeroCompSheafPullbackIso]

end Adjunction

section Stalks

variable {A : Type*} [Category.{u} A] [HasColimits A]
  [((Opens.grothendieckTopology Z).overPullback A hk.opensRange).IsRightAdjoint]

/-- At a point `k y` of the range of `k`, the stalk of the extension by zero along `k` of a sheaf
`F` on `Y` is the stalk of `F` at `y`, naturally in `F`: the stalk of the extension by zero from
the open range (`TopologicalSpace.Opens.extendByZeroCompStalkFunctorIso`), followed by the
comparison of stalks along the homeomorphism onto the range. -/
def extendByZeroCompStalkFunctorIso (y : Y) :
    hk.extendByZero A ⋙ TopCat.Sheaf.forget A Z ⋙ TopCat.Presheaf.stalkFunctor A (k y) ≅
      TopCat.Sheaf.forget A Y ⋙ TopCat.Presheaf.stalkFunctor A y :=
  Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward A hk.toOpensRange)
      (hk.opensRange.extendByZeroCompStalkFunctorIso (hk.toOpensRange y)) ≪≫
    NatIso.ofComponents
      -- the `IsIso` instance is passed by hand: its statement agrees with this component only up
      -- to unfolding the direct image of sheaves, so instance search does not find it
      (fun F ↦ @asIso _ _ _ _ (F.presheaf.stalkPushforward A hk.toOpensRange y)
        (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
          A hk.isHomeomorph_toOpensRange.isInducing F.presheaf y))
      fun φ ↦ TopCat.Presheaf.stalkPushforward_naturality hk.toOpensRange φ.hom y

/-- For coefficients with a zero object, the stalks of an extension by zero along `k` off the range
of `k` are zero. -/
theorem isZero_stalk_extendByZero_obj [HasZeroObject A] (F : Y.Sheaf A) {z : Z}
    (hz : z ∉ Set.range k) : IsZero (((hk.extendByZero A).obj F).presheaf.stalk z) :=
  hk.opensRange.isZero_stalk_extendByZero_obj _ hz

omit [((Opens.grothendieckTopology Z).overPullback A hk.opensRange).IsRightAdjoint] in
/-- A morphism of sheaves on `Z` whose restriction along the open embedding `k` is an isomorphism
induces an isomorphism of stalks at each point `k y` of the range of `k`. -/
theorem isIso_stalkFunctor_map_of_isIso_sheafPullback_map {F G : Z.Sheaf A} (c : F ⟶ G)
    [IsIso ((hk.sheafPullback A).map c)] (y : Y) :
    IsIso ((TopCat.Presheaf.stalkFunctor A (k y)).map c.hom) :=
  -- restriction along `k` is restriction to the open range followed by an equivalence, so `c` is an
  -- isomorphism over the open range
  have h := (NatIso.isIso_map_iff (hk.sheafRestrictCompSheafPullbackIso A) c).2 inferInstance
  have : IsIso (hk.opensRange.sheafRestrict.map c) :=
    (isIso_iff_of_reflects_iso _
      ((hk.isHomeomorph_toOpensRange.homeomorph _).opensCongr.equivalence.sheafCongr
        (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology ((Opens.toTopCat Z).obj hk.opensRange)) A).inverse).1 h
  hk.opensRange.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map c ⟨y, rfl⟩

open TopCat.Presheaf in
variable [HasLimits A] [HasZeroObject A]
  {FC : A → A → Type*} {CC : A → Type u} [∀ B D, FunLike (FC B D) (CC B) (CC D)]
  [instCC : ConcreteCategory.{u} A FC] [PreservesFilteredColimits (forget A)]
  [PreservesLimits (forget A)] [(forget A).ReflectsIsomorphisms] in
include instCC in
/-- The counit `k_! (F|_Y) ⟶ F` of extension by zero along `k` is an isomorphism exactly when the
stalks of `F` off the range of `k` vanish. -/
theorem isIso_extendByZeroAdjunction_counit_app_iff (F : Z.Sheaf A) :
    IsIso ((hk.extendByZeroAdjunction A).counit.app F) ↔
      ∀ z ∉ Set.range k, IsZero (F.presheaf.stalk z) := by
  rw [isIso_iff_stalkFunctor_map_iso]
  constructor
  · intro h z hz
    have := h z
    exact (hk.isZero_stalk_extendByZero_obj ((hk.sheafPullback A).obj F) hz).of_iso
      (asIso ((stalkFunctor _ z).map ((hk.extendByZeroAdjunction A).counit.app F).hom)).symm
  · intro h z
    by_cases hz : z ∈ Set.range k
    · obtain ⟨y, rfl⟩ := hz
      -- the restriction of the counit along `k` is inverse to the unit
      have : IsIso ((hk.sheafPullback A).map ((hk.extendByZeroAdjunction A).counit.app F)) :=
        IsIso.of_isIso_fac_left ((hk.extendByZeroAdjunction A).right_triangle_components F)
      exact hk.isIso_stalkFunctor_map_of_isIso_sheafPullback_map _ y
    · exact (hk.isZero_stalk_extendByZero_obj _ hz).isIso (h z hz) _

end Stalks

end Topology.IsOpenEmbedding
