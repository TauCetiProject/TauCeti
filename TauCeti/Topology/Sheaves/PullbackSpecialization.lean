/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Stalks.Pullback
public import TauCeti.Topology.Sheaves.Stalks.Support

/-!
# Specialization maps between inverse images of sheaves

Let `p : Y ⟶ Z`, `f : Y ⟶ X` and `g : Z ⟶ X` be continuous maps such that `f y ⤳ g (p y)` for every
point `y` of `Y`. The triangle need not commute. Every open subset `U` of `X` still satisfies
`p⁻¹ (g⁻¹ U) ⊆ f⁻¹ U`, so for a sheaf `F` on `X` a section of `f⁻¹ F` over `f⁻¹ U` restricts to
`p⁻¹ (g⁻¹ U)`. This gives a map `g⁻¹ F ⟶ p_* f⁻¹ F`, natural in `F`. On stalks it is the
specialization map `F_(g (p y)) ⟶ F_(f y)`. It is functorial for composable triangles of this kind.

These maps are the coefficient transition maps for sheaf cohomology on a quasi-augmented simplicial
space, where the augmentation commutes with the simplicial operators only up to specialization.

## Main declarations

* `TopCat.Sheaf.pushforwardSpecializes`: the restriction map `f_* G ⟶ g_* p_* G`.
* `TopCat.Sheaf.pullbackToPushforwardOfSpecializes`: the natural map `g⁻¹ F ⟶ p_* f⁻¹ F`.
* `TopCat.Sheaf.pullbackToPushforwardOfSpecializes_app_of_comp_eq`: for a commutative triangle
  this is the canonical map `TopCat.Sheaf.pullbackToPushforwardOfCompEq`.
* `TopCat.Sheaf.pullbackToPushforwardOfSpecializes_id_app`,
  `TopCat.Sheaf.pullbackToPushforwardOfSpecializes_comp_app`: the maps of an identity triangle and
  of a composite of two triangles.
* `TopCat.Sheaf.germ_pullbackToPushforwardOfSpecializes_apply`: on germs the map is
  `TopCat.Presheaf.stalkSpecializes`.
* `TopCat.Sheaf.sectionSupport_pullbackToPushforwardOfSpecializes`: if `f y` and
  `g (p y)` are inseparable for every `y`, the support of the image of a section is the preimage
  of its support.

## References

* C. Scheiderer, *Quasi-augmented simplicial spaces, with an application to cohomological
  dimension*, J. Pure Appl. Algebra 81 (1992), §2.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable (A : Type*) [Category.{u} A]
variable {W X Y Z : TopCat.{u}} (p : Y ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}

/-- If `f y ⤳ g (p y)` for every `y`, then `p⁻¹ (g⁻¹ U)` is contained in `f⁻¹ U` for every open
`U`, and the restriction of sections is a map `f_* G ⟶ g_* p_* G`, natural in the sheaf `G`. -/
def pushforwardSpecializes (h : ∀ y, f y ⤳ g (p y)) :
    pushforward A f ⟶ pushforward A p ⋙ pushforward A g where
  app G := ⟨{
    app U := G.presheaf.map
      (homOfLE fun y hy ↦ (h y).mem_open U.unop.isOpen hy :
        (Opens.map p).obj ((Opens.map g).obj U.unop) ⟶ (Opens.map f).obj U.unop).op
    naturality _ _ i := (G.presheaf.map_comp _ _).symm.trans
      (G.presheaf.map_comp _ ((Opens.map p).op.map ((Opens.map g).op.map i))) }⟩
  naturality _ _ φ :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ (φ.hom.naturality _).symm))

/-- Over an open subset, `TopCat.Sheaf.pushforwardSpecializes` is a restriction map. -/
theorem pushforwardSpecializes_app_hom_app (h : ∀ y, f y ⤳ g (p y)) (G : Y.Sheaf A)
    (U : Opens X) :
    ((pushforwardSpecializes A p h).app G).hom.app (op U) =
      G.presheaf.map (homOfLE fun y hy ↦ (h y).mem_open U.isOpen hy :
        (Opens.map p).obj ((Opens.map g).obj U) ⟶ (Opens.map f).obj U).op :=
  (rfl)

section Concrete

variable {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- If `f y ⤳ g (p y)` for every `y`, the specialization map `g⁻¹ F ⟶ p_* f⁻¹ F`, natural in the
sheaf `F`. It corresponds under the adjunction between inverse and direct images along `g` to the
unit `F ⟶ f_* f⁻¹ F` followed by the restriction `TopCat.Sheaf.pushforwardSpecializes`. -/
def pullbackToPushforwardOfSpecializes (h : ∀ y, f y ⤳ g (p y)) :
    pullback A g ⟶ pullback A f ⋙ pushforward A p where
  app F := ((pullbackPushforwardAdjunction A g).homEquiv _ _).symm
    ((pullbackPushforwardAdjunction A f).unit.app F ≫
      (pushforwardSpecializes A p h).app ((pullback A f).obj F))
  naturality F F' φ := by
    refine ((pullbackPushforwardAdjunction A g).homEquiv_naturality_left_symm _ _).symm.trans
      (Eq.trans ?_ ((pullbackPushforwardAdjunction A g).homEquiv_naturality_right_symm _ _))
    refine congrArg _ ?_
    have h₁ := (pullbackPushforwardAdjunction A f).unit.naturality φ
    have h₂ := (pushforwardSpecializes A p h).naturality ((pullback A f).map φ)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

variable {A}

/-- The adjoint of `TopCat.Sheaf.pullbackToPushforwardOfSpecializes` is the unit for `f` followed by
restriction. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_pushforward_map_ofSpecializes (h : ∀ y, f y ⤳ g (p y))
    (F : X.Sheaf A) :
    (pullbackPushforwardAdjunction A g).unit.app F ≫
        (pushforward A g).map ((pullbackToPushforwardOfSpecializes A p h).app F) =
      (pullbackPushforwardAdjunction A f).unit.app F ≫
        (pushforwardSpecializes A p h).app ((pullback A f).obj F) :=
  ((pullbackPushforwardAdjunction A g).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The specialization map sends the section of `g⁻¹ F` that comes from a section of `F` over `U`
to the restriction of the section of `f⁻¹ F` that comes from the same section. -/
theorem unit_app_hom_app_comp_ofSpecializes (h : ∀ y, f y ⤳ g (p y)) (F : X.Sheaf A)
    (U : Opens X) :
    ((pullbackPushforwardAdjunction A g).unit.app F).hom.app (op U) ≫
        ((pullbackToPushforwardOfSpecializes A p h).app F).hom.app (op ((Opens.map g).obj U)) =
      ((pullbackPushforwardAdjunction A f).unit.app F).hom.app (op U) ≫
        ((pullback A f).obj F).presheaf.map (homOfLE fun y hy ↦ (h y).mem_open U.isOpen hy :
          (Opens.map p).obj ((Opens.map g).obj U) ⟶ (Opens.map f).obj U).op :=
  congr(($(unit_app_comp_pushforward_map_ofSpecializes p h F)).hom.app (op U))

/-- If `p ≫ g = f`, the specialization map is the canonical map
`TopCat.Sheaf.pullbackToPushforwardOfCompEq` of the commutative triangle. -/
theorem pullbackToPushforwardOfSpecializes_app_of_comp_eq (h : p ≫ g = f) (F : X.Sheaf A) :
    (pullbackToPushforwardOfSpecializes A p fun y ↦ specializes_of_eq congr($h.symm y)).app F =
      pullbackToPushforwardOfCompEq h F :=
  pullback_hom_ext g F <| NatTrans.ext <| funext fun U ↦
    (unit_app_hom_app_comp_ofSpecializes p _ F U.unop).trans
      (unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app h F U.unop).symm

/-- The specialization map of the identity triangle is the identity. -/
@[simp]
theorem pullbackToPushforwardOfSpecializes_id_app (h : ∀ z, g z ⤳ g ((𝟙 Z : Z ⟶ Z) z))
    (F : X.Sheaf A) :
    (pullbackToPushforwardOfSpecializes A (𝟙 Z) h).app F = 𝟙 _ :=
  (pullbackToPushforwardOfSpecializes_app_of_comp_eq (𝟙 Z) (Category.id_comp g) F).trans
    (pullbackToPushforwardOfCompEq_id g F)

/-- The specialization map of a composite triangle is the composite of the specialization maps. -/
theorem pullbackToPushforwardOfSpecializes_comp_app (q : W ⟶ Y) {k : W ⟶ X}
    (hq : ∀ w, k w ⤳ f (q w)) (hp : ∀ y, f y ⤳ g (p y)) (F : X.Sheaf A) :
    (pullbackToPushforwardOfSpecializes A (q ≫ p) fun w ↦ (hq w).trans (hp (q w))).app F =
      (pullbackToPushforwardOfSpecializes A p hp).app F ≫
        (pushforward A p).map ((pullbackToPushforwardOfSpecializes A q hq).app F) := by
  refine pullback_hom_ext g F (NatTrans.ext (funext fun U ↦ ?_))
  refine (unit_app_hom_app_comp_ofSpecializes (q ≫ p) _ F U.unop).trans ?_
  -- The objects agree only after unfolding the direct images, so `rw` cannot match: move the
  -- components of the maps for `p` and `q` past the units in turn, then merge the restrictions.
  have h₁ := ((pullbackToPushforwardOfSpecializes A q hq).app F).hom.naturality
    (homOfLE fun y hy ↦ (hp y).mem_open U.unop.isOpen hy :
      (Opens.map p).obj ((Opens.map g).obj U.unop) ⟶ (Opens.map f).obj U.unop).op
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (unit_app_hom_app_comp_ofSpecializes p hp F U.unop)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.symm)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (unit_app_hom_app_comp_ofSpecializes q hq F U.unop)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (((pullback A k).obj F).presheaf.map_comp _ _)

omit [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] in
/-- The germ at `y` of the image of a section under a map `φ : G ⟶ p_* H`, through the stalk of
`G` at `p y`. -/
private theorem germ_comp_stalkFunctor_map_comp_stalkPushforward {G : Z.Presheaf A}
    {H : Y.Presheaf A} (φ : G ⟶ (Presheaf.pushforward A p).obj H) {V : Opens Z} {y : Y}
    (hy : p y ∈ V) :
    G.germ V (p y) hy ≫ (stalkFunctor A (p y)).map φ ≫ H.stalkPushforward A p y =
      φ.app (op V) ≫ H.germ ((Opens.map p).obj V) y hy :=
  (stalkFunctor_map_germ_assoc _ _ _ _ _).trans
    (congrArg (_ ≫ ·) (stalkPushforward_germ A p _ _ y hy))

/-- **Specialization maps on stalks.** Under the identifications of the stalks of inverse images,
the map of stalks `(g⁻¹ F)_(p y) ⟶ (f⁻¹ F)_y` induced by the specialization map is the map
`F_(g (p y)) ⟶ F_(f y)` of the specialization `f y ⤳ g (p y)`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_ofSpecializes
    (h : ∀ y, f y ⤳ g (p y)) (F : X.Sheaf A) (y : Y) :
    (stalkPullbackIso A g F (p y)).hom ≫
        (stalkFunctor A (p y)).map ((pullbackToPushforwardOfSpecializes A p h).app F).hom ≫
          ((pullback A f).obj F).presheaf.stalkPushforward A p y =
      F.presheaf.stalkSpecializes (h y) ≫ (stalkPullbackIso A f F y).hom := by
  refine stalk_hom_ext _ fun U hU ↦ ?_
  have hU' : f y ∈ U := (h y).mem_open U.isOpen hU
  rw [germ_stalkSpecializes_assoc,
    ← pullbackPushforwardAdjunction_unit_app_hom_app_germ A f F U y hU', ← Category.assoc,
    ← pullbackPushforwardAdjunction_unit_app_hom_app_germ A g F U (p y) hU]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (germ_comp_stalkFunctor_map_comp_stalkPushforward p _ hU)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (unit_app_hom_app_comp_ofSpecializes p h F U)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (germ_res _ _ y hU))

/-- The germ at `y` of the image of a section `s` under the specialization map is the image of the
germ of `s` at `p y`. -/
theorem germ_pullbackToPushforwardOfSpecializes_apply (h : ∀ y, f y ⤳ g (p y)) (F : X.Sheaf A)
    {V : Opens Z} (y : Y) (hy : p y ∈ V) (s : ToType (((pullback A g).obj F).presheaf.obj (op V))) :
    ((pullback A f).obj F).presheaf.germ ((Opens.map p).obj V) y hy
        (((pullbackToPushforwardOfSpecializes A p h).app F).hom.app (op V) s) =
      (stalkPullbackIso A f F y).hom (F.presheaf.stalkSpecializes (h y)
        ((stalkPullbackIso A g F (p y)).inv
          (((pullback A g).obj F).presheaf.germ V (p y) hy s))) := by
  have key : ((pullbackToPushforwardOfSpecializes A p h).app F).hom.app (op V) ≫
      ((pullback A f).obj F).presheaf.germ ((Opens.map p).obj V) y hy =
      ((pullback A g).obj F).presheaf.germ V (p y) hy ≫ (stalkPullbackIso A g F (p y)).inv ≫
        F.presheaf.stalkSpecializes (h y) ≫ (stalkPullbackIso A f F y).hom := by
    rw [← stalkPullbackIso_hom_comp_stalkFunctor_map_ofSpecializes, Iso.inv_hom_id_assoc]
    exact (germ_comp_stalkFunctor_map_comp_stalkPushforward p _ hy).symm
  refine (ConcreteCategory.comp_apply _ _ s).symm.trans
    ((ConcreteCategory.congr_hom key s).trans ?_)
  simp only [ConcreteCategory.comp_apply]

end Concrete

section Support

variable {A}
variable {FA : A → A → Type u} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable [∀ B, Zero (CA B)] [∀ B C, ZeroHomClass (FA B C) (CA B) (CA C)]

/-- If `f y` and `g (p y)` are inseparable for every `y`, the support of the image of a section
under the specialization map is the preimage of the support of the section. -/
theorem sectionSupport_pullbackToPushforwardOfSpecializes
    (h : ∀ y, Inseparable (f y) (g (p y))) (F : X.Sheaf A) {V : Opens Z}
    (s : ToType (((pullback A g).obj F).presheaf.obj (op V))) :
    ((pullback A f).obj F).presheaf.sectionSupport (U := (Opens.map p).obj V)
        (((pullbackToPushforwardOfSpecializes A p fun y ↦ (h y).specializes).app F).hom.app
          (op V) s) =
      p ⁻¹' ((pullback A g).obj F).presheaf.sectionSupport s := by
  ext y
  refine mem_sectionSupport_iff.trans
    (Iff.trans (exists_congr fun hy ↦ not_congr ?_)
      (mem_sectionSupport_iff (x := p y)).symm)
  let e := (stalkPullbackIso A g F (p y)).symm ≪≫ F.presheaf.stalkCongr (h y).symm ≪≫
    stalkPullbackIso A f F y
  have he := (ConcreteCategory.bijective_of_isIso e.hom).1
  refine (Eq.congr_left (germ_pullbackToPushforwardOfSpecializes_apply p
    (fun y ↦ (h y).specializes) F y hy s)).trans (Iff.trans ?_ (map_eq_zero_iff _ he))
  simp [e, stalkCongr]

end Support

end TopCat.Sheaf
