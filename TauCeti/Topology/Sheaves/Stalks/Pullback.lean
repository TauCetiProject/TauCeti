/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Stalks

/-!
# Stalks of inverse images of sheaves

Let `f : X ⟶ Y` be a continuous map and `F` a sheaf on `Y` valued in a concrete category admitting
sheafification on `X`. The stalk at `x` of the inverse image sheaf `f⁻¹ F` is the stalk of `F` at
`f x` (`TopCat.Sheaf.stalkPullbackIso`). Mathlib's `TopCat.Presheaf.stalkPullbackIso` gives this for
the presheaf inverse image, and `TopCat.Sheaf.pullback` is the sheafification of that presheaf
(`TopCat.Sheaf.pullbackIso`), which does not change stalks
(`TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify`). In particular the stalks of the restriction
of a sheaf to a subspace are its stalks at the points of the subspace, and every germ of a section
of `f⁻¹ F` is defined by a section of `F` (`TopCat.Sheaf.exists_germ_pullback_eq`).

The unit `F ⟶ f_* f⁻¹ F` of the adjunction between inverse and direct images of sheaves is the unit
of the presheaf adjunction followed by the sheafification of the presheaf inverse image
(`TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom`). So on stalks, the unit followed by the
canonical map `(f_* f⁻¹ F)_(f x) ⟶ (f⁻¹ F)_x` is the identification `TopCat.Sheaf.stalkPullbackIso`
(`TopCat.Sheaf.stalkFunctor_map_unit_comp_stalkPushforward`): the germ at `x` of the image of a
section `s` under the unit is the germ of `s` at `f x`
(`TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom_app_germ`). So the points at which a
section of `f⁻¹ F` has the germ defined by a section of `F` form an open set
(`TopCat.Sheaf.isOpen_setOf_germ_pullback_eq`). In particular the unit is a
monomorphism if `f` is surjective (`TopCat.Sheaf.mono_pullbackPushforwardAdjunction_unit_app`).

A morphism of sheaves on `Y` that is an isomorphism on the stalks at the points of `f(X)` becomes an
isomorphism after inverse image along `f`
(`TopCat.Sheaf.isIso_pullback_map_of_isIso_stalkFunctor_map`).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable (A : Type*) [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y : TopCat.{u}}

/-- The stalk at `x` of the inverse image `f⁻¹ F` of a sheaf is the stalk of `F` at `f x`. This is
Mathlib's `TopCat.Presheaf.stalkPullbackIso` for the presheaf inverse image, followed by the
invariance of stalks under sheafification. -/
def stalkPullbackIso (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) :
    F.presheaf.stalk (f x) ≅ ((pullback A f).obj F).presheaf.stalk x :=
  -- The instance is passed explicitly: `isIso_stalkFunctor_map_toSheafify` is stated for a map in
  -- `X.Presheaf A`, and instance search does not find it for the same map elaborated here.
  Presheaf.stalkPullbackIso A f F.presheaf x ≪≫
    @asIso _ _ _ _ _
      (isIso_stalkFunctor_map_toSheafify x ((Presheaf.pullback A f).obj F.presheaf)) ≪≫
    (stalkFunctor A x).mapIso ((sheafToPresheaf _ A).mapIso ((pullbackIso A f).app F)).symm

/-- Every germ of a section of `f⁻¹ F` is the germ that a section of `F` defines. -/
theorem exists_germ_pullback_eq (f : X ⟶ Y) (F : Y.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {x : X} (hx : x ∈ M) :
    ∃ (W : Opens Y) (hW : f x ∈ W) (σ : ToType (F.presheaf.obj (op W))),
      ((pullback A f).obj F).presheaf.germ M x hx s =
        (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ) := by
  obtain ⟨W, hW, σ, hσ⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf
    ((stalkPullbackIso A f F x).inv (((pullback A f).obj F).presheaf.germ M x hx s))
  exact ⟨W, hW, σ, by rw [hσ, Iso.inv_hom_id_apply]⟩

/-- `TopCat.Sheaf.stalkPullbackIso` is Mathlib's stalk map `TopCat.Presheaf.stalkPullbackHom` for
the presheaf inverse image, followed by the stalk maps of the sheafification unit and of the
identification `TopCat.Sheaf.pullbackIso` of the sheaf inverse image with the sheafified presheaf
inverse image. -/
theorem stalkPullbackIso_hom (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) :
    (stalkPullbackIso A f F x).hom = Presheaf.stalkPullbackHom A f F.presheaf x ≫
      (stalkFunctor A x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((Presheaf.pullback A f).obj F.presheaf)) ≫
      (stalkFunctor A x).map ((pullbackIso A f).inv.app F).hom :=
  (rfl)

/-- The unit `F ⟶ f_* f⁻¹ F` of the adjunction between inverse and direct images of sheaves is the
unit of the adjunction for presheaves, followed by the direct image of the sheafification of the
presheaf inverse image and of the identification `TopCat.Sheaf.pullbackIso`. -/
theorem pullbackPushforwardAdjunction_unit_app_hom (f : X ⟶ Y) (F : Y.Sheaf A) :
    ((pullbackPushforwardAdjunction A f).unit.app F).hom =
      (Presheaf.pullbackPushforwardAdjunction A f).unit.app F.presheaf ≫
        (Presheaf.pushforward A f).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback A f).obj F.presheaf)) ≫
        (Presheaf.pushforward A f).map ((pullbackIso A f).inv.app F).hom := by
  -- `pullbackIso` compares the abstract left adjoint with Mathlib's construction of it
  -- (`Functor.sheafPullbackConstruction`), whose unit is the presheaf unit and sheafification.
  have h : (pullbackPushforwardAdjunction A f).unit.app F =
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ A _ _).unit.app F ≫
        (pushforward A f).map ((pullbackIso A f).inv.app F) := by
    rw [← Adjunction.unit_leftAdjointUniq_hom_app (pullbackPushforwardAdjunction A f)
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ A _ _) F]
    simp only [pullbackIso, Functor.sheafPullbackConstruction.sheafPullbackIso]
    -- the category instances of `TopCat.Sheaf` and `Sheaf` agree only after unfolding
    erw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have hc := Adjunction.map_restrictFullyFaithful_unit_app
    (((Opens.map f).op.lanAdjunction A).comp
      (sheafificationAdjunction (Opens.grothendieckTopology X) A))
    (fullyFaithfulSheafToPresheaf _ A) (Functor.FullyFaithful.id _)
    (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) A _ _)
    (R := (Opens.map f).sheafPushforwardContinuous A _ _) (Iso.refl _) (Iso.refl _) F
  simp only [ObjectProperty.ι_map, Adjunction.comp_unit_app, Functor.lanAdjunction_unit,
    sheafificationAdjunction_unit_app, Iso.refl_hom, NatTrans.id_app] at hc
  -- the identities come from `Iso.refl` at objects that agree only after unfolding
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hc
  rw [h]
  refine (ObjectProperty.FullSubcategory.comp_hom
    (P := CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology Y) (A := A)) _ _).trans ?_
  -- `hc` is about the composite in `Sheaf`, the goal about the composite in `TopCat.Sheaf`, whose
  -- objects (`pullback A f` and the left adjoint of `hc`) agree only after unfolding
  erw [hc]
  rw [Presheaf.pullbackPushforwardAdjunction, Functor.lanAdjunction_unit]
  refine NatTrans.ext (funext fun U ↦ ?_)
  -- the components of composites of presheaf morphisms are the composites of the components; the
  -- middle objects (Mathlib's `lan` along `Opens.map f` and `Presheaf.pullback A f`) agree only
  -- after unfolding, so `erw` splits them and `rfl` matches the components of the direct images
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc]
  rfl

/-- The germ at `x` of the image of a section `s` of `F` over `V` under the unit
`F ⟶ f_* f⁻¹ F` is the germ of `s` at `f x`, carried to `(f⁻¹ F)_x` by
`TopCat.Sheaf.stalkPullbackIso`. -/
@[simp, reassoc, elementwise (attr := simp)]
theorem pullbackPushforwardAdjunction_unit_app_hom_app_germ (f : X ⟶ Y) (F : Y.Sheaf A)
    (V : Opens Y) (x : X) (hx : f x ∈ V) :
    ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op V) ≫
        ((pullback A f).obj F).presheaf.germ ((Opens.map f).obj V) x hx =
      F.presheaf.germ V (f x) hx ≫ (stalkPullbackIso A f F x).hom := by
  -- the components of the unit at `V`, from `pullbackPushforwardAdjunction_unit_app_hom`
  have h : ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op V) =
      ((Presheaf.pullbackPushforwardAdjunction A f).unit.app F.presheaf).app (op V) ≫
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback A f).obj F.presheaf)).app (op ((Opens.map f).obj V)) ≫
        ((pullbackIso A f).inv.app F).hom.app (op ((Opens.map f).obj V)) := by
    rw [pullbackPushforwardAdjunction_unit_app_hom, NatTrans.comp_app, NatTrans.comp_app]
    -- the components over `V` of direct images are those over `f⁻¹ V`
    -- (`Presheaf.pushforward_map_app`), but the source of `pullbackIso` is the sheafified presheaf
    -- inverse image only after unfolding, so `rw` cannot apply that lemma and `rfl` is used
    rfl
  rw [h, stalkPullbackIso_hom, germ_stalkPullbackHom_assoc]
  -- the sheafification and `pullbackIso` agree on their common object only after unfolding, so
  -- `rw [Category.assoc]` cannot match; the germs are moved past them by a chain of terms
  exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (stalkFunctor_map_germ _ x hx _).symm).trans
      (stalkFunctor_map_germ_assoc _ x hx _ _).symm

/-- The set of points `x` at which a section `s` of `f⁻¹ F` has the germ defined by a given section
`σ` of `F`, through the identification `TopCat.Sheaf.stalkPullbackIso` of the stalk of `f⁻¹ F` at
`x` with that of `F` at `f x`, is open. -/
theorem isOpen_setOf_germ_pullback_eq (f : X ⟶ Y) (F : Y.Sheaf A) {M : Opens X}
    (s : ToType (((pullback A f).obj F).presheaf.obj (op M))) {W : Opens Y}
    (σ : ToType (F.presheaf.obj (op W))) :
    IsOpen {x : X | ∃ (hx : x ∈ M) (hW : f x ∈ W), ((pullback A f).obj F).presheaf.germ M x hx s =
      (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ)} := by
  let G := ((pullback A f).obj F).presheaf
  let σ' : ToType (G.obj (op ((Opens.map f).obj W))) :=
    ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op W) σ
  have hσ' (x : X) (hW : f x ∈ W) : G.germ ((Opens.map f).obj W) x hW σ' =
      (stalkPullbackIso A f F x).hom (F.presheaf.germ W (f x) hW σ) :=
    pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply A f F W x hW σ
  convert isOpen_setOf_germ_eq G (U := M ⊓ (Opens.map f).obj W)
    (G.map (homOfLE inf_le_left).op s) (G.map (homOfLE inf_le_right).op σ') using 1
  ext x
  have hs (hx : x ∈ M ⊓ (Opens.map f).obj W) :=
    G.germ_res_apply (homOfLE inf_le_left : M ⊓ (Opens.map f).obj W ⟶ M) x hx s
  have ht (hx : x ∈ M ⊓ (Opens.map f).obj W) :=
    (G.germ_res_apply (homOfLE inf_le_right : M ⊓ (Opens.map f).obj W ⟶ _) x hx σ').trans
      (hσ' x hx.2)
  exact ⟨fun ⟨hx, hW, h⟩ ↦ ⟨⟨hx, hW⟩, (hs ⟨hx, hW⟩).trans (h.trans (ht ⟨hx, hW⟩).symm)⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx.1, hx.2, (hs hx).symm.trans (h.trans (ht hx))⟩⟩

/-- On stalks, the unit `F ⟶ f_* f⁻¹ F` followed by the canonical map
`(f_* f⁻¹ F)_(f x) ⟶ (f⁻¹ F)_x` is the identification `F_(f x) ≅ (f⁻¹ F)_x` of
`TopCat.Sheaf.stalkPullbackIso`. -/
@[simp, reassoc]
theorem stalkFunctor_map_unit_comp_stalkPushforward (f : X ⟶ Y) (F : Y.Sheaf A) (x : X) :
    (stalkFunctor A (f x)).map ((pullbackPushforwardAdjunction A f).unit.app F).hom ≫
        ((pullback A f).obj F).presheaf.stalkPushforward A f x =
      (stalkPullbackIso A f F x).hom :=
  stalk_hom_ext _ fun V hx ↦
    (stalkFunctor_map_germ_assoc V (f x) hx _ _).trans
      (((congrArg (_ ≫ ·) (stalkPushforward_germ A f _ V x hx))).trans
        (pullbackPushforwardAdjunction_unit_app_hom_app_germ A f F V x hx))

/-- `TopCat.Sheaf.stalkPullbackIso` is natural in the sheaf. -/
@[reassoc]
theorem stalkPullbackIso_hom_naturality (f : X ⟶ Y) {F G : Y.Sheaf A} (φ : F ⟶ G) (x : X) :
    (stalkFunctor A (f x)).map φ.hom ≫ (stalkPullbackIso A f G x).hom =
      (stalkPullbackIso A f F x).hom ≫ (stalkFunctor A x).map ((pullback A f).map φ).hom := by
  rw [← stalkFunctor_map_unit_comp_stalkPushforward, ← stalkFunctor_map_unit_comp_stalkPushforward]
  -- the stalk of the naturality square of the unit, above that of `stalkPushforward`
  have h : CommSq φ.hom ((pullbackPushforwardAdjunction A f).unit.app F).hom
      ((pullbackPushforwardAdjunction A f).unit.app G).hom
      ((Presheaf.pushforward A f).map ((pullback A f).map φ).hom) :=
    ⟨congr(($((pullbackPushforwardAdjunction A f).unit.naturality φ)).hom)⟩
  exact ((h.map (stalkFunctor A (f x))).vert_comp
    ⟨stalkPushforward_naturality f ((pullback A f).map φ).hom x⟩).w

/-- The inverse image along `f` of a morphism of sheaves is an isomorphism as soon as that morphism
is an isomorphism on the stalks at the points of the image of `f`. -/
theorem isIso_pullback_map_of_isIso_stalkFunctor_map (f : X ⟶ Y) {F G : Y.Sheaf A} (φ : F ⟶ G)
    (h : ∀ x, IsIso ((stalkFunctor A (f x)).map φ.hom)) : IsIso ((pullback A f).map φ) := by
  rw [isIso_iff_stalkFunctor_map_iso]
  intro x
  have := h x
  exact IsIso.of_isIso_fac_left (stalkPullbackIso_hom_naturality A f φ x).symm

/-- Taking the stalk at `x` of the inverse image along `f` is taking the stalk at `f x`: the
isomorphisms `TopCat.Sheaf.stalkPullbackIso` as a natural isomorphism. -/
def pullbackCompStalkFunctorIso (f : X ⟶ Y) (x : X) :
    pullback A f ⋙ forget A X ⋙ stalkFunctor A x ≅ forget A Y ⋙ stalkFunctor A (f x) :=
  (NatIso.ofComponents (fun F ↦ stalkPullbackIso A f F x)
    fun φ ↦ stalkPullbackIso_hom_naturality A f φ x).symm

@[simp]
theorem pullbackCompStalkFunctorIso_hom_app (f : X ⟶ Y) (x : X) (F : Y.Sheaf A) :
    (pullbackCompStalkFunctorIso A f x).hom.app F = (stalkPullbackIso A f F x).inv :=
  (rfl)

@[simp]
theorem pullbackCompStalkFunctorIso_inv_app (f : X ⟶ Y) (x : X) (F : Y.Sheaf A) :
    (pullbackCompStalkFunctorIso A f x).inv.app F = (stalkPullbackIso A f F x).hom :=
  (rfl)

/-- If `f` is surjective, the unit `F ⟶ f_* f⁻¹ F` of the adjunction between inverse and direct
images of sheaves is a monomorphism. -/
theorem mono_pullbackPushforwardAdjunction_unit_app (f : X ⟶ Y) (hf : Function.Surjective f)
    (F : Y.Sheaf A) : Mono ((pullbackPushforwardAdjunction A f).unit.app F) := by
  have (y : Y) : Mono ((stalkFunctor A y).map
      ((pullbackPushforwardAdjunction A f).unit.app F).hom) := by
    obtain ⟨x, rfl⟩ := hf y
    exact mono_of_mono_fac (stalkFunctor_map_unit_comp_stalkPushforward A f F x)
  exact mono_of_stalk_mono _

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

open CategoryTheory CategoryTheory.Limits TopologicalSpace

variable (C : Type*) [Category.{u} C] [HasColimits C] {X Y : TopCat.{u}} {f : Y ⟶ X}
  (hf : IsOpenEmbedding f)

/-- The stalk at `y` of the restriction of a sheaf along an open embedding `f` is its stalk at
`f y`, naturally in the sheaf. -/
noncomputable def sheafPullbackCompStalkFunctorIso (y : Y) :
    hf.sheafPullback C ⋙ TopCat.Sheaf.forget C Y ⋙ TopCat.Presheaf.stalkFunctor C y ≅
      TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C (f y) :=
  (TopCat.Sheaf.forget C X).isoWhiskerLeft
    (hf.isOpenMap.whiskeringLeftCompStalkFunctorIso y)

/-- `sheafPullbackCompStalkFunctorIso` sends the germ at `y` of a section over `V` to its germ at
`f y` as a section over `f '' V`. -/
@[reassoc (attr := simp)]
theorem germ_comp_sheafPullbackCompStalkFunctorIso_hom_app (y : Y) (F : X.Sheaf C) (V : Opens Y)
    (hy : y ∈ V) :
    ((hf.sheafPullback C).obj F).presheaf.germ V y hy ≫
        (hf.sheafPullbackCompStalkFunctorIso C y).hom.app F =
      F.presheaf.germ (hf.functor.obj V) (f y) ⟨y, hy, rfl⟩ :=
  TopCat.Presheaf.germ_whiskeringLeftCompStalkFunctorIso_hom_app hf.isOpenMap y F.presheaf V hy

/-- The inverse of `sheafPullbackCompStalkFunctorIso` sends the germ at `f y` of a section over
`f '' V` to its germ at `y` as a section of the restriction over `V`. -/
@[reassoc (attr := simp)]
theorem germ_comp_sheafPullbackCompStalkFunctorIso_inv_app (y : Y) (F : X.Sheaf C) (V : Opens Y)
    (hy : y ∈ V) :
    F.presheaf.germ (hf.functor.obj V) (f y) ⟨y, hy, rfl⟩ ≫
        (hf.sheafPullbackCompStalkFunctorIso C y).inv.app F =
      ((hf.sheafPullback C).obj F).presheaf.germ V y hy :=
  TopCat.Presheaf.germ_whiskeringLeftCompStalkFunctorIso_inv_app hf.isOpenMap y F.presheaf V hy

end Topology.IsOpenEmbedding
