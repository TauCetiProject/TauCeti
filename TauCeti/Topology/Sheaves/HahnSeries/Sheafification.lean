/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.HahnSeries
public import TauCeti.RingTheory.HahnSeries.Map
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Sheafifying ordinary Hahn series

The inclusion from ordinary Hahn series of sections into families with locally
partially well-ordered support is locally bijective. This identifies the sheafification
with the concrete sheaf of coefficient families. For commutative ring sheaves with
exponents in an ordered cancellative additive monoid, multiplication is locally convolution.
On quasi-compact opens the sheafification map from ordinary series is a ring equivalence.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v
namespace TopCat.Sheaf.HahnSeries

variable {X : TopCat.{max u v}} (P : TopCat.Presheaf AddCommGrpCat.{max u v} X)
  (F : Sheaf AddCommGrpCat.{max u v} X)
  (Γ : Type v) [PartialOrder Γ]

/-- Ordinary Hahn series of sections, with one support condition on the whole open. -/
@[expose] def ordinaryPresheaf : TopCat.Presheaf AddCommGrpCat.{max u v} X where
  obj U := AddCommGrpCat.of (HahnSeries Γ (P.obj U))
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ s.map (P.map f).hom
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  map_id U := by
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    simp
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    simp

/-- View an ordinary series as a locally supported family. -/
def inclusion : ordinaryPresheaf P Γ ⟶ presheaf P Γ where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨s.coeff, fun _ hx ↦ ⟨U.unop, le_rfl, hx,
        s.isPWO_support.mono (support_restrict_subset P _ _)⟩⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality U V h := by
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    funext i
    exact (restrict_apply P h.unop.le s.coeff i).symm

@[simp]
theorem inclusion_app_coeff (U : Opens X) (s : HahnSeries Γ (P.obj (op U))) (i : Γ) :
    ((inclusion P Γ).app (op U) s).val i = s.coeff i := by rfl

instance inclusion_inj : CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (inclusion P Γ) :=
  CategoryTheory.Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h ↦
    HahnSeries.ext (congrArg Subtype.val h)

instance inclusion_surj : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (inclusion P Γ) := by
  refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U s x hx ↦ ?_
  obtain ⟨V, h, hv, hs⟩ := s.property x hx
  exact ⟨V, h, ⟨⟨restrict P h s.val, hs⟩, rfl⟩, hv⟩

/-- The canonical comparison from the associated sheaf to locally supported families. -/
def comparison :
    (presheafToSheaf (Opens.grothendieckTopology X) _).obj (ordinaryPresheaf F.obj Γ) ⟶ sheaf F Γ :=
  ⟨sheafifyLift _ (inclusion F.obj Γ) (sheaf F Γ).property⟩

instance : IsIso (comparison F Γ) := by
  exact @isIso_homMk_sheafifyLift _ _ _ _ _ _ _ _ _ _ _ _ (sheaf F Γ) (inclusion F.obj Γ)
    (inclusion_inj F.obj Γ) (inclusion_surj F.obj Γ)

@[reassoc (attr := simp)]
theorem toSheafify_comparison :
    toSheafify _ _ ≫ (comparison F Γ).hom = inclusion F.obj Γ :=
  toSheafify_sheafifyLift _ _ _

variable [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  (S : TopCat.Presheaf CommRingCat.{max u v} X) (R : Sheaf CommRingCat.{max u v} X)

local notation "J" => Opens.grothendieckTopology X
local notation "forgetRing" => (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

local instance {Y : TopCat.{u}} : GrothendieckTopology.PreservesSheafification
    (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat.{u} RingCat ⋙ forget₂ RingCat AddCommGrpCat) :=
  GrothendieckTopology.instPreservesSheafification _ _

/-- The ring presheaf of ordinary Hahn series. -/
@[expose] def ordinaryRingPresheaf : TopCat.Presheaf CommRingCat.{max u v} X where
  obj U := CommRingCat.of (HahnSeries Γ (S.obj U))
  map f := CommRingCat.ofHom (HahnSeries.mapRingHom (S.map f).hom)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    ext i
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    ext i
    simp

/-- Forgetting multiplication commutes with forming the ordinary series presheaf. -/
private def ordinaryPresheafForgetIso : ordinaryPresheaf (S ⋙ forgetRing) Γ ≅
    ordinaryRingPresheaf Γ S ⋙ forgetRing :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V f
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    exact (HahnSeries.coeff_mapRingHom (S.map f).hom s i).symm)

/-- The sheaf of commutative rings associated to the presheaf of ordinary series. -/
@[expose] def ringSheaf : Sheaf CommRingCat.{max u v} X :=
  (presheafToSheaf J _).obj (ordinaryRingPresheaf Γ R.obj)

/-- The underlying additive sheaf of the Hahn series ring sheaf is the sheaf of families
with locally partially well-ordered support. -/
def ringSheafAddIso : (sheafCompose J forgetRing).obj (ringSheaf Γ R) ≅
    sheaf ((sheafCompose J forgetRing).obj R) Γ :=
  ((sheafComposeNatIso J forgetRing (sheafificationAdjunction _ _)
    (sheafificationAdjunction _ _)).app (ordinaryRingPresheaf Γ R.obj)).symm ≪≫
    (presheafToSheaf J _).mapIso (ordinaryPresheafForgetIso Γ R.obj).symm ≪≫
    asIso (comparison ((sheafCompose J forgetRing).obj R) Γ)

private theorem unit_comparison :
    Functor.whiskerRight (toSheafify J (ordinaryRingPresheaf Γ R.obj)) forgetRing ≫
      (ringSheafAddIso Γ R).hom.hom = (ordinaryPresheafForgetIso Γ R.obj).inv ≫
        inclusion (R.obj ⋙ forgetRing) Γ := by
  let e := ordinaryPresheafForgetIso Γ R.obj
  have h := sheafComposeIso_inv_fac J forgetRing (ordinaryRingPresheaf Γ R.obj)
  refine (Category.assoc _ (sheafifyComposeIso J forgetRing (ordinaryRingPresheaf Γ R.obj)).inv
    (sheafifyMap J e.inv ≫ (comparison ((sheafCompose J forgetRing).obj R) Γ).hom)).symm.trans ?_
  rw [h, ← Category.assoc, ← toSheafify_naturality, Category.assoc]
  exact congrArg (e.inv ≫ ·) (toSheafify_comparison ((sheafCompose J forgetRing).obj R) Γ)

/-- The additive comparison sends the class of an ordinary series to its coefficients. -/
@[simp↓]
theorem ringSheafAddIso_toSheafify_coeff (U : Opens X)
    (s : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringSheafAddIso Γ R).hom.hom.app (op U)
      ((toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U) s)).val i = s.coeff i :=
  congrArg (fun z ↦ z.val i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_comparison Γ R) (op U)) s)

variable {U : Opens X}

/-- On quasi-compact opens sheafification does not change the ring of series. -/
def ringEquiv (hU : IsCompact (U : Set X)) :
    HahnSeries Γ (R.obj.obj (op U)) ≃+* (ringSheaf Γ R).obj.obj (op U) := by
  have e := ConcreteCategory.bijective_of_isIso ((ringSheafAddIso Γ R).hom.hom.app (op U))
  let f := equiv (Γ := Γ) ((sheafCompose J forgetRing).obj R) hU
  let g := (toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U)
  have he (s : HahnSeries Γ (R.obj.obj (op U))) :
      f ((ringSheafAddIso Γ R).hom.hom.app (op U) (g s)) = s :=
    by
      ext i
      exact (equiv_coeff _ hU _ i).trans (ringSheafAddIso_toSheafify_coeff Γ R U s i)
  refine RingEquiv.ofBijective g.hom ⟨fun s t h ↦ ?_, fun y ↦ ?_⟩
  · exact (he s).symm.trans
      ((congrArg (fun z ↦ f ((ringSheafAddIso Γ R).hom.hom.app (op U) z)) h).trans
      (he t))
  · exact ⟨f ((ringSheafAddIso Γ R).hom.hom.app (op U) y), e.1 (f.injective (he _))⟩

/-- For two series represented on a common open, the product has the ordinary
convolution coefficients there. -/
@[simp↓]
theorem ringSheafAddIso_toSheafify_mul_coeff (s t : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringSheafAddIso Γ R).hom.hom.app (op U)
      (((toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U)) s *
       ((toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U)) t)).val i = (s * t).coeff i := by
  rw [← ringSheafAddIso_toSheafify_coeff Γ R U (s * t) i]
  exact congrArg (fun z ↦ ((ringSheafAddIso Γ R).hom.hom.app (op U) z).val i)
    (map_mul ((toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U)).hom s t).symm

/-- The ring equivalence commutes with restriction between quasi-compact opens. -/
theorem ringEquiv_restrict {V : Opens X} (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X)) (h : V ≤ U) (s : HahnSeries Γ (R.obj.obj (op U))) :
    (ringSheaf Γ R).obj.map (homOfLE h).op (ringEquiv Γ R hU s) =
      ringEquiv Γ R hV (HahnSeries.mapRingHom (R.obj.map (homOfLE h).op).hom s) :=
  ConcreteCategory.congr_hom
    ((toSheafify J (ordinaryRingPresheaf Γ R.obj)).naturality (homOfLE h).op).symm s

/-- On a quasi-compact open the additive comparison recovers each coefficient. -/
@[simp↓]
theorem ringSheafAddIso_ringEquiv_coeff (hU : IsCompact (U : Set X))
    (s : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringSheafAddIso Γ R).hom.hom.app (op U) (ringEquiv Γ R hU s)).val i = s.coeff i :=
  ringSheafAddIso_toSheafify_coeff Γ R U s i

theorem ringEquiv_apply (hU : IsCompact (U : Set X)) (s : HahnSeries Γ (R.obj.obj (op U))) :
    ringEquiv Γ R hU s = (toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U) s := by
  rfl

@[simp]
theorem ringEquiv_symm_coeff (hU : IsCompact (U : Set X))
    (y : (ringSheaf Γ R).obj.obj (op U)) (i : Γ) :
    ((ringEquiv Γ R hU).symm y).coeff i = ((ringSheafAddIso Γ R).hom.hom.app (op U) y).val i := by
  obtain ⟨s, rfl⟩ := (ringEquiv Γ R hU).surjective y
  rw [RingEquiv.symm_apply_apply, ringSheafAddIso_ringEquiv_coeff]

variable {R} {T : Sheaf CommRingCat.{max u v} X}

/-- A morphism of coefficient presheaves acts coefficientwise on ordinary series. -/
def ordinaryRingPresheafMap {S T : TopCat.Presheaf CommRingCat.{max u v} X} (f : S ⟶ T) :
    ordinaryRingPresheaf Γ S ⟶ ordinaryRingPresheaf Γ T where
  app U := CommRingCat.ofHom (HahnSeries.mapRingHom (f.app U).hom)
  naturality U V h := by
    have e := congrArg (fun k ↦ CommRingCat.ofHom (HahnSeries.mapRingHom (Γ := Γ)
      (CommRingCat.Hom.hom k))) (f.naturality h)
    simp only [CommRingCat.hom_comp, HahnSeries.mapRingHom_comp] at e
    exact e

/-- Forming the commutative ring sheaf of Hahn series is functorial in the coefficients. -/
@[expose] def ringFunctor : Sheaf CommRingCat.{max u v} X ⥤ Sheaf CommRingCat.{max u v} X where
  obj R := ringSheaf Γ R
  map f := (presheafToSheaf J _).map (ordinaryRingPresheafMap Γ f.hom)
  map_id R := by
    refine Eq.trans ?_ ((presheafToSheaf J _).map_id (ordinaryRingPresheaf Γ R.obj))
    apply congrArg ((presheafToSheaf J _).map)
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply HahnSeries.ext
    funext i
    exact HahnSeries.coeff_mapRingHom _ x i
  map_comp f g := by
    refine Eq.trans ?_ ((presheafToSheaf J _).map_comp (ordinaryRingPresheafMap Γ f.hom)
      (ordinaryRingPresheafMap Γ g.hom))
    apply congrArg ((presheafToSheaf J _).map)
    apply NatTrans.ext
    funext U
    simp [ordinaryRingPresheafMap, ordinaryRingPresheaf, HahnSeries.mapRingHom_comp]

@[simp]
theorem ringFunctor_obj (R : Sheaf CommRingCat.{max u v} X) :
    (ringFunctor Γ).obj R = ringSheaf Γ R := by rfl

@[simp]
theorem ringFunctor_map (f : R ⟶ T) :
    (ringFunctor Γ).map f = (presheafToSheaf J _).map (ordinaryRingPresheafMap Γ f.hom) := by rfl

/-- On a quasi-compact open the functor acts by the ordinary coefficient ring map. -/
theorem ringFunctor_map_ringEquiv (f : R ⟶ T) (hU : IsCompact (U : Set X))
    (s : HahnSeries Γ (R.obj.obj (op U))) :
    ((ringFunctor Γ).map f).hom.app (op U) (ringEquiv Γ R hU s) =
      ringEquiv Γ T hU (HahnSeries.mapRingHom (f.hom.app (op U)).hom s) := by
  rw [ringFunctor_map, ringEquiv_apply, ringEquiv_apply]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J (ordinaryRingPresheafMap Γ f.hom)).symm (op U)) s

/-- The additive comparison is natural in morphisms of coefficient sheaves. -/
@[reassoc]
theorem ringSheafAddIso_naturality (f : R ⟶ T) :
    (sheafCompose J forgetRing).map ((ringFunctor Γ).map f) ≫ (ringSheafAddIso Γ T).hom =
      (ringSheafAddIso Γ R).hom ≫ (functor Γ).map ((sheafCompose J forgetRing).map f) := by
  apply CategoryTheory.Sheaf.hom_ext
  let P := ordinaryRingPresheaf Γ R.obj
  let e := sheafifyComposeIso J forgetRing P
  apply (cancel_epi e.hom).mp
  apply sheafify_hom_ext J _ _ (sheaf ((sheafCompose J forgetRing).obj T) Γ).property
  refine (sheafComposeIso_hom_fac_assoc J forgetRing P _).trans
    (Eq.trans ?_ (sheafComposeIso_hom_fac_assoc J forgetRing P _).symm)
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  apply Subtype.ext
  funext i
  obtain ⟨U⟩ := U
  let g := ordinaryRingPresheafMap Γ f.hom
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality J g).symm (op U)) s
  refine (congrArg (fun y ↦ ((ringSheafAddIso Γ T).hom.hom.app (op U) y).val i) h).trans ?_
  refine (ringSheafAddIso_toSheafify_coeff Γ T U (g.app (op U) s) i).trans ?_
  refine (HahnSeries.coeff_mapRingHom (f.hom.app (op U)).hom s i).trans ?_
  rw [functor_map]
  exact (congrArg (f.hom.app (op U)) (ringSheafAddIso_toSheafify_coeff Γ R U s i).symm).trans
    (map_apply (fun _ : Γ ↦ (sheafCompose J forgetRing).map f) _ i).symm

end TopCat.Sheaf.HahnSeries
