/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.CategoryTheory.Comma.Over.KanExtension
public import TauCeti.CategoryTheory.Sites.CoverLifting
public import TauCeti.CategoryTheory.Sites.ExtensionByZero.Basic
public import TauCeti.Topology.Sheaves.Over
public import TauCeti.Topology.Sheaves.Skyscraper
public import TauCeti.Topology.Sheaves.Stalks
import TauCeti.CategoryTheory.Adjunction.EpiMono

/-!
# Extension by zero along an open subset

Let `U` be an open subset of a topological space `X`. Extension by zero `j_!` is the left adjoint
of restriction to `U`. It exists whenever the coefficients have an initial object and admit
sheafification on `X`, for example for sheaves of sets. For sheaves of modules, its stalks
agree with the original stalks at points of `U` and are zero elsewhere.

Mathlib's `TopologicalSpace.Opens.sheafEquivOver` identifies sheaves on `U` with sheaves on the
slice `Over U` of the site of open subsets of `X`, and `TopologicalSpace.Opens.extendByZero`
is this identification followed by the canonical sheaf pullback along `Over.forget U`.
With a zero object and zero morphisms it is also the sheafification of the presheaf extension
`TauCeti.CategoryTheory.PresheafExtensionByZero.functor`
(`TopologicalSpace.Opens.extendByZeroIsoSheafify`). With a zero object, finite limits and
left exact sheafification, extension by zero preserves finite limits.

## Main declarations

* `TopologicalSpace.Opens.extendByZero`: extension by zero of sheaves from `U` to `X`.
* `TopologicalSpace.Opens.extendByZeroIsoSheafPullback`: extension by zero is the sheaf pullback
  along `Over.forget U` after the identification `TopologicalSpace.Opens.sheafEquivOver`.
* `TopologicalSpace.Opens.extendByZeroAdjunction`: extension by zero is left adjoint to
  `TopologicalSpace.Opens.sheafRestrict`. In particular it preserves all colimits.
* `TopologicalSpace.Opens.extendByZeroIsoSheafify`: extension by zero is the sheafification of the
  presheaf extension by zero.
* `TopologicalSpace.Opens.preservesFiniteLimits_extendByZero`: left exactness transfers from
  the extension on the slice site.
* `TopologicalSpace.Opens.isIso_extendByZeroAdjunction_unit`,
  `TopologicalSpace.Opens.extendByZeroCompSheafRestrictIso`: the unit of
  `TopologicalSpace.Opens.extendByZeroAdjunction` is an isomorphism, so restricting the extension by
  zero of `F` back to `U` recovers `F`.
* `TopologicalSpace.Opens.extendByZeroCompStalkFunctorIso`: at a point of `U`, the stalk of the
  extension by zero of `F` is naturally the stalk of `F`.
* `TopologicalSpace.Opens.isZero_stalk_extendByZero_obj`: for coefficients with a zero object,
  the stalk outside `U` is zero.
* `TopologicalSpace.Opens.mono_extendByZeroAdjunction_counit_app`: the counit `j_! j^* F ⟶ F` is a
  monomorphism.
* `TopologicalSpace.Opens.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app`: the counit
  induces isomorphisms of stalks at the points of `U`.
* `TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app_iff`: a sheaf whose stalks
  vanish on a closed subset is the extension by zero of its restriction to the open complement.
  In Scholze's Lemma 19.4 the closed subset is the special fibre.


## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19.
* P. Scholze, *Étale cohomology of diamonds*, proof of Theorem 16.1 and Lemmas 19.4 and 20.4.

The two results on the counit are the topological form of those for modules on a scheme in
`TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u
namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X)

section Extension

variable (A : Type*) [Category* A]

section Adjunction

variable [((Opens.grothendieckTopology X).overPullback A U).IsRightAdjoint]

/-- Extension by zero of sheaves with values in `A` along the inclusion of an open subset `U`.
It is the identification of sheaves on `U` with sheaves on the slice site `Over U`, followed by the
sheaf pullback along `Over.forget U`. -/
noncomputable def extendByZero :
    Sheaf (Opens.grothendieckTopology U) A ⥤ X.Sheaf A :=
  U.sheafEquivOver.inverse ⋙ (Over.forget U).sheafPullback A
    ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology X)

/-- Extension by zero is the identification of sheaves on `U` with sheaves on the slice site
`Over U`, followed by the sheaf pullback along `Over.forget U`. -/
noncomputable def extendByZeroIsoSheafPullback :
    U.extendByZero A ≅ U.sheafEquivOver.inverse ⋙ (Over.forget U).sheafPullback A
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology X) :=
  Iso.refl _

/-- Extension by zero is left adjoint to restriction to the open subset `U`. -/
noncomputable def extendByZeroAdjunction : U.extendByZero A ⊣ U.sheafRestrict :=
  (U.sheafEquivOver.symm.toAdjunction.comp
    ((Over.forget U).sheafAdjunctionContinuous A _ _)).ofNatIsoRight
    U.overPullbackSheafEquivOver

/-- Extension by zero is additive because its right adjoint is additive. -/
instance extendByZero_additive [Preadditive A] : (U.extendByZero A).Additive :=
  (U.extendByZeroAdjunction A).left_adjoint_additive

/-- Extension by zero is a left adjoint, so it preserves all colimits. -/
instance isLeftAdjoint_extendByZero : (U.extendByZero A).IsLeftAdjoint :=
  (U.extendByZeroAdjunction A).isLeftAdjoint

/-- Extension by zero preserves finite limits when the corresponding extension from the
slice site does. -/
instance preservesFiniteLimits_extendByZero
    [PreservesFiniteLimits ((Over.forget U).sheafPullback A
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology X))] :
    PreservesFiniteLimits (U.extendByZero A) :=
  preservesFiniteLimits_of_natIso (U.extendByZeroIsoSheafPullback A).symm

/-- The unit `F ⟶ (j_! F)|_U` of the adjunction between extension by zero and restriction is an
isomorphism: extension by zero is fully faithful. -/
instance isIso_extendByZeroAdjunction_unit : IsIso (U.extendByZeroAdjunction A).unit :=
  -- extension by zero is an equivalence followed by a sheaf pullback with invertible unit
  have hU : (U.extendByZero A).FullyFaithful := U.sheafEquivOver.fullyFaithfulInverse.comp
    ((Over.forget U).sheafAdjunctionContinuous A _ _).fullyFaithfulLOfIsIsoUnit
  have := hU.full
  have := hU.faithful
  inferInstance

/-- **Restricting the extension by zero recovers the sheaf.** The restriction to `U` of the
extension by zero of a sheaf `F` on `U` is naturally isomorphic to `F`, by the inverse of the unit
of `TopologicalSpace.Opens.extendByZeroAdjunction`. -/
noncomputable def extendByZeroCompSheafRestrictIso : U.extendByZero A ⋙ U.sheafRestrict ≅ 𝟭 _ :=
  (asIso (U.extendByZeroAdjunction A).unit).symm

/-- The inverse of `TopologicalSpace.Opens.extendByZeroCompSheafRestrictIso` is the unit of
`TopologicalSpace.Opens.extendByZeroAdjunction`. -/
@[simp]
theorem extendByZeroCompSheafRestrictIso_inv_app (F : Sheaf (Opens.grothendieckTopology U) A) :
    (U.extendByZeroCompSheafRestrictIso A).inv.app F = (U.extendByZeroAdjunction A).unit.app F := by
  simp [extendByZeroCompSheafRestrictIso]

end Adjunction

/-- Extension by zero is the sheafification of the presheaf extension by zero outside the lower
interval of `U`. -/
noncomputable def extendByZeroIsoSheafify [HasZeroObject A] [HasZeroMorphisms A]
    [HasWeakSheafify (Opens.grothendieckTopology X) A] :
    U.extendByZero A ≅ U.sheafEquivOver.inverse ⋙ sheafToPresheaf _ A ⋙
      TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙ presheafToSheaf _ A :=
  U.extendByZeroIsoSheafPullback A ≪≫ U.sheafEquivOver.inverse.isoWhiskerLeft
    (TauCeti.CategoryTheory.SheafExtensionByZero.sheafPullbackIsoSheafify U _)

/-- The counit `j_! j^* F ⟶ F` of extension by zero from an open subset is a monomorphism. -/
instance mono_extendByZeroAdjunction_counit_app [HasInitial A] [InitialMonoClass A]
    [HasSheafify (Opens.grothendieckTopology X) A] (F : X.Sheaf A) :
    Mono ((U.extendByZeroAdjunction A).counit.app F) := by
  -- the counit on the slice site, composed with an equivalence and transported along an isomorphism
  have := Adjunction.mono_comp_counit_app_of_equivalence
    ((Over.forget U).sheafAdjunctionContinuous A ((Opens.grothendieckTopology X).over U)
      (Opens.grothendieckTopology X)) U.sheafEquivOver.symm F
  rw [extendByZeroAdjunction, Adjunction.ofNatIsoRight_counit]
  rw [NatTrans.comp_app, Functor.whiskerRight_app]
  refine mono_comp' ?_ this
  -- The left adjoint of the composite maps the inverse of the restriction comparison.
  change Mono ((U.sheafEquivOver.symm.functor ⋙ (Over.forget U).sheafPullback A
    ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology X)).map
      (U.overPullbackSheafEquivOver.inv.app F))
  infer_instance

end Extension

section Stalks

variable {A : Type*} [Category.{u} A] [HasColimits A]
  [((Opens.grothendieckTopology X).overPullback A U).IsRightAdjoint]

/-- At a point `x` of `U`, the stalk of the extension by zero of a sheaf `F` on `U` is the stalk
of `F` at `x`, naturally in `F`. -/
noncomputable def extendByZeroCompStalkFunctorIso (x : U) :
    U.extendByZero A ⋙ TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A (x : X) ≅
      TopCat.Sheaf.forget A (TopCat.of U) ⋙
        TopCat.Presheaf.stalkFunctor (X := TopCat.of U) A x := by
  classical
  -- Sections of a sheaf over the empty open provide the terminal object for skyscrapers.
  by_cases h : Nonempty (Sheaf (Opens.grothendieckTopology U) A)
  · have := (TopCat.Sheaf.isTerminalOfEmpty (X := TopCat.of U) h.some).hasTerminal
    exact ((U.extendByZeroAdjunction A).comp
      (stalkSkyscraperSheafAdjunction (x : X))).leftAdjointUniq
      ((stalkSkyscraperSheafAdjunction (X := TopCat.of U) x).ofNatIsoRight
        (U.skyscraperSheafFunctorCompSheafRestrictIso A x).symm)
  · have := not_nonempty_iff.mp h
    exact Functor.isEmptyExt _ _

/-- At a point outside `U`, the stalk of the extension by zero of any sheaf on `U` is zero. -/
theorem isZero_stalk_extendByZero_obj [HasZeroObject A]
    (F : Sheaf (Opens.grothendieckTopology U) A) {x : X}
    (hx : x ∉ U) : IsZero (((U.extendByZero A).obj F).presheaf.stalk x) := by
  classical
  let adj := (U.extendByZeroAdjunction A).comp (stalkSkyscraperSheafAdjunction x)
  -- Maps from the stalk to `M` correspond to maps from `F` to the restriction of the skyscraper
  -- sheaf at `x`, whose sections over every open subset of `U` form a terminal object.
  have (M : A) : Subsingleton (F ⟶ (skyscraperSheafFunctor x ⋙ U.sheafRestrict).obj M) :=
    ⟨fun f g ↦ by
      ext V
      refine (isTerminalSkyscraperSheafObjObjOfNotMem fun h ↦ hx ?_).hom_ext _ _
      obtain ⟨y, -, rfl⟩ := h
      exact y.property⟩
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := A)
  exact (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv F _).injective (Subsingleton.elim _ _))

/-- At a point of `U`, the counit of extension by zero induces an isomorphism of stalks. -/
theorem isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app (F : X.Sheaf A) {x : X}
    (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor A x).map
      ((U.extendByZeroAdjunction A).counit.app F).hom) := by
  -- the restriction of the counit to `U` is inverse to the unit
  have : IsIso (U.sheafRestrict.map ((U.extendByZeroAdjunction A).counit.app F)) :=
    IsIso.of_isIso_fac_left ((U.extendByZeroAdjunction A).right_triangle_components F)
  exact U.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ hx

open TopCat.Presheaf

variable [HasLimits A] [HasZeroObject A]
  {FC : A → A → Type*} {CC : A → Type u} [∀ B D, FunLike (FC B D) (CC B) (CC D)]
  [instCC : ConcreteCategory.{u} A FC] [PreservesFilteredColimits (forget A)]
  [PreservesLimits (forget A)] [(forget A).ReflectsIsomorphisms]

include instCC in
/-- The extension-by-zero counit at a sheaf is invertible exactly when its stalks
outside the open vanish. -/
lemma isIso_extendByZeroAdjunction_counit_app_iff (F : X.Sheaf A) :
    IsIso ((U.extendByZeroAdjunction _).counit.app F) ↔
      ∀ x : X, x ∉ U → IsZero (F.presheaf.stalk x) := by
  rw [isIso_iff_stalkFunctor_map_iso]
  constructor
  · intro h x hx
    let _ := h x
    exact (U.isZero_stalk_extendByZero_obj (U.sheafRestrict.obj F) hx).of_iso
      (asIso ((stalkFunctor _ x).map ((U.extendByZeroAdjunction _).counit.app F).hom)).symm
  · intro h x
    by_cases hx : x ∈ U
    · -- The counit becomes invertible on restriction, hence on stalks in the open.
      let adj := U.extendByZeroAdjunction A
      have := adj.fullyFaithfulLOfIsIsoUnit.full
      have := adj.fullyFaithfulLOfIsIsoUnit.faithful
      let y : U := ⟨x, hx⟩
      exact (NatIso.isIso_map_iff (U.sheafRestrictCompStalkFunctorIso y)
        (adj.counit.app F)).mp
          (Functor.map_isIso (TopCat.Sheaf.forget A (TopCat.of U) ⋙
            stalkFunctor (X := TopCat.of U) A y) (U.sheafRestrict.map (adj.counit.app F)))
    · exact (U.isZero_stalk_extendByZero_obj (U.sheafRestrict.obj F) hx).isIso (h x hx) _

end Stalks

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens
open CategoryTheory CategoryTheory.Limits
variable {A : Type*} [Category* A] [Abelian A]
/-- Restriction preserves injective sheaves by its exact extension-by-zero adjunction. -/
instance sheafRestrict_preservesInjectiveObjects {Y : Type u} [TopologicalSpace Y] (V : Opens Y)
    [HasSheafify (Opens.grothendieckTopology (TopCat.of Y)) A] :
    (V.sheafRestrict (X := TopCat.of Y) (C := A)).PreservesInjectiveObjects := by
  let := preservesFiniteLimits_extendByZero (X := TopCat.of Y) V A
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (V.extendByZeroAdjunction (X := TopCat.of Y) A)
/-- Open restriction is exact when restriction to the over site is a left adjoint. -/
instance sheafRestrict_preservesHomology {Y : Type u} [TopologicalSpace Y] (V : Opens Y)
    [HasSheafify (Opens.grothendieckTopology (TopCat.of Y)) A]
    [((Opens.grothendieckTopology (TopCat.of Y)).overPullback A V).IsLeftAdjoint] :
    (V.sheafRestrict (X := TopCat.of Y) (C := A)).PreservesHomology := by
  let := (V.extendByZeroAdjunction (X := TopCat.of Y) A).isRightAdjoint
  let := isLeftAdjoint_sheafRestrict (X := TopCat.of Y) (A := A) V
  infer_instance

end TopologicalSpace.Opens
