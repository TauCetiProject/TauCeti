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
# Specialization maps between inverse images of sheaves on stalks

Let `p : Y ⟶ Z`, `f : Y ⟶ X` and `g : Z ⟶ X` be continuous maps such that `f y ⤳ g (p y)` for every
point `y` of `Y`. The triangle need not commute. For a sheaf `F` on `X`, restriction of sections
gives the specialization map `g⁻¹ F ⟶ p_* f⁻¹ F` of
`TopCat.Sheaf.pullbackToPushforwardOfSpecializes`. This file shows that on stalks it is the
specialization map `F_(g (p y)) ⟶ F_(f y)`.

These maps are the coefficient transition maps for sheaf cohomology on a quasi-augmented simplicial
space, where the augmentation commutes with the simplicial operators only up to specialization.

## Main declarations

* `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToPushforwardOfSpecializes`: the
  map of stalks is `TopCat.Presheaf.stalkSpecializes`.
* `TopCat.Sheaf.isIso_stalkFunctor_map_pullbackToPushforwardOfCompEq`: if the triangle commutes and
  `p` is inducing, the map is an isomorphism on the stalks at the points of the image of `p`.
* `TopCat.Sheaf.germ_pullbackToPushforwardOfSpecializes_apply`: the same formula on germs.
* `TopCat.Sheaf.sectionSupport_pullbackToPushforwardOfSpecializes`: if `f y` and
  `g (p y)` are inseparable for every `y`, the support of the image of a section is the preimage
  of its support.

## References

* C. Scheiderer, *Quasi-augmented simplicial spaces, with an application to cohomological
  dimension*, J. Pure Appl. Algebra 81 (1992), §2.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology TopCat.Presheaf

universe u

noncomputable section

namespace TopCat.Sheaf

variable {A : Type*} [Category.{u} A]
variable {X Y Z : TopCat.{u}} (p : Y ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}

/-- The map that a morphism `φ : G ⟶ p_* H` of presheaves induces from the stalk of `G` at `p y` to
the stalk of `H` at `y`, on germs. This is `AlgebraicGeometry.PresheafedSpace.stalkMap_germ` with
the stalk map written out, so that no presheafed spaces have to be built where it is used. -/
private lemma germ_comp_stalkFunctor_map_comp_stalkPushforward [HasColimits A] {G : Z.Presheaf A}
    {H : Y.Presheaf A} (φ : G ⟶ (Presheaf.pushforward A p).obj H) (V : Opens Z) (y : Y)
    (hy : p y ∈ V) :
    G.germ V (p y) hy ≫ (stalkFunctor A (p y)).map φ ≫ H.stalkPushforward A p y =
      φ.app (op V) ≫ H.germ ((Opens.map p).obj V) y hy := by
  rw [stalkFunctor_map_germ_assoc, stalkPushforward_germ]

section Concrete

variable {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- **Specialization maps on stalks.** Under the identifications of the stalks of inverse images,
the map of stalks `(g⁻¹ F)_(p y) ⟶ (f⁻¹ F)_y` induced by the specialization map is the map
`F_(g (p y)) ⟶ F_(f y)` of the specialization `f y ⤳ g (p y)`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToPushforwardOfSpecializes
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
  -- The sections of `p_* f⁻¹ F` over `V` are sections of `f⁻¹ F` over `p⁻¹ V` only after unfolding
  -- the direct image, so `rw` cannot match: compute the map of stalks on germs, then replace the
  -- unit for `g` by that for `f`, then restrict.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (germ_comp_stalkFunctor_map_comp_stalkPushforward p
      ((pullbackToPushforwardOfSpecializes A p h).app F).hom _ y hU)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app p h F U)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (germ_res _ _ y hU))

/-- **Restriction to a subspace on stalks.** Let `p ≫ g = f` with `p` an inducing map, for instance
the inclusion of a subspace. The canonical map `g⁻¹ F ⟶ p_* f⁻¹ F` is an isomorphism on the stalks
at the points of the image of `p`. -/
theorem isIso_stalkFunctor_map_pullbackToPushforwardOfCompEq (hp : IsInducing p) (w : p ≫ g = f)
    (F : X.Sheaf A) (y : Y) :
    IsIso ((stalkFunctor A (p y)).map (pullbackToPushforwardOfCompEq w F).hom) := by
  have h := stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToPushforwardOfSpecializes p
    (fun y ↦ specializes_of_eq congr($w.symm y)) F y
  rw [pullbackToPushforwardOfSpecializes_app_of_comp_eq w] at h
  have hpush := stalkPushforward.stalkPushforward_iso_of_isInducing A hp
    ((pullback A f).obj F).presheaf y
  have : IsIso (F.presheaf.stalkSpecializes (specializes_of_eq congr($w.symm y))) := by
    subst w
    rw [stalkSpecializes_refl]
    infer_instance
  -- `hpush` is passed by hand: its target is the stalk of `p_* f⁻¹ F` as a presheaf direct image.
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hpush (IsIso.of_isIso_fac_left h)

-- Not `simp`: `simp` first rewrites the type of the section on the left side, the value of
-- `pullback A f ⋙ pushforward A p`, so the left side is not in simp-normal form.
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
    rw [← stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackToPushforwardOfSpecializes,
      Iso.inv_hom_id_assoc]
    exact (germ_comp_stalkFunctor_map_comp_stalkPushforward p
      ((pullbackToPushforwardOfSpecializes A p h).app F).hom V y hy).symm
  refine (ConcreteCategory.comp_apply _ _ s).symm.trans
    ((ConcreteCategory.congr_hom key s).trans ?_)
  simp only [ConcreteCategory.comp_apply]

end Concrete

section Support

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
