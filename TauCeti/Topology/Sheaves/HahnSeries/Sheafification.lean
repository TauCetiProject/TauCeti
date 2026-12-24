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
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Sheafifying ordinary Hahn series

The inclusion from ordinary Hahn series of sections into families with locally
partially well-ordered support is locally bijective. This identifies the sheafification
with the concrete sheaf of coefficient families. For rings, multiplication agrees
locally with convolution and the comparison is a ring equivalence on quasi-compact opens.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v
namespace TopCat.Sheaf.HahnSeries

variable {X : TopCat.{max u v}} (F : Sheaf AddCommGrpCat.{max u v} X) (Γ : Type v) [PartialOrder Γ]

/-- Ordinary Hahn series of sections, with one support condition on the whole open. -/
@[expose] def ordinary : TopCat.Presheaf AddCommGrpCat.{max u v} X where
  obj U := AddCommGrpCat.of (HahnSeries Γ (F.obj.obj U))
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ s.map (F.obj.map f).hom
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
def inclusion : ordinary F Γ ⟶ (sheaf F Γ).obj where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨s.coeff, fun _ hx ↦ ⟨U.unop, le_rfl, hx,
        s.isPWO_support.mono (support_restrict_subset F _ _)⟩⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality _ _ _ := by rfl

instance : CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (inclusion F Γ) where
  equalizerSieve_mem {U} s t h x hx := by
    obtain rfl : s = t := HahnSeries.ext (funext fun i ↦
      congrArg (fun z : sections F Γ U.unop ↦ z.val i) h)
    exact ⟨U.unop, 𝟙 _, by simp [CategoryTheory.Presheaf.equalizerSieve_self_eq_top], hx⟩

instance : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (inclusion F Γ) := by
  refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U s x hx ↦ ?_
  obtain ⟨V, h, hv, hs⟩ := s.property x hx
  exact ⟨V, h, ⟨⟨restrict F h s.val, hs⟩, rfl⟩, hv⟩

/-- The canonical comparison from the associated sheaf to locally supported families. -/
def comparison :
    (presheafToSheaf (Opens.grothendieckTopology X) _).obj (ordinary F Γ) ⟶ sheaf F Γ :=
  ⟨sheafifyLift _ (inclusion F Γ) (sheaf F Γ).property⟩

instance : IsIso (comparison F Γ) :=
  isIso_homMk_sheafifyLift _ (inclusion F Γ)

variable [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  (R : Sheaf CommRingCat.{max u v} X)

local notation "J" => Opens.grothendieckTopology X
local notation "forgetRing" => (forget₂ CommRingCat RingCat ⋙
  forget₂ RingCat AddCommGrpCat)

/-- The ring presheaf of ordinary Hahn series. -/
@[expose] def ordinaryRing : TopCat.Presheaf CommRingCat.{max u v} X where
  obj U := CommRingCat.of (HahnSeries Γ (R.obj.obj U))
  map f := CommRingCat.ofHom (HahnSeries.mapRingHom (R.obj.map f).hom)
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

/-- Sheafification equips locally supported series with multiplication even when
the full family of coefficients has no global support bound. -/
@[expose] def ringSheaf : Sheaf CommRingCat.{max u v} X :=
  (presheafToSheaf J _).obj (ordinaryRing Γ R)

/-- Forgetting multiplication commutes with forming the ordinary series presheaf. -/
def ordinaryIso : ordinary ((sheafCompose J forgetRing).obj R) Γ ≅
    ordinaryRing Γ R ⋙ forgetRing :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V f
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    exact (HahnSeries.coeff_mapRingHom (R.obj.map f).hom s i).symm)

/-- Forget multiplication after passing to the sheaf of rings. -/
def toRingSheaf :
    ordinary ((sheafCompose J forgetRing).obj R) Γ ⟶
      ((sheafCompose J forgetRing).obj (ringSheaf Γ R)).obj :=
  (ordinaryIso Γ R).hom ≫ Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) forgetRing

instance : CategoryTheory.Presheaf.IsLocallySurjective J (toRingSheaf Γ R) := by
  unfold toRingSheaf
  have h : CategoryTheory.Presheaf.IsLocallySurjective J
      (Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) forgetRing) := by
    rw [CategoryTheory.Presheaf.isLocallySurjective_iff_whisker_forget]
    change CategoryTheory.Presheaf.IsLocallySurjective J
      (Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) (CategoryTheory.forget CommRingCat))
    infer_instance
  exact CategoryTheory.Presheaf.isLocallySurjective_comp J (ordinaryIso Γ R).hom
    (Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) forgetRing)

instance : CategoryTheory.Presheaf.IsLocallyInjective J (toRingSheaf Γ R) := by
  unfold toRingSheaf
  have h : CategoryTheory.Presheaf.IsLocallyInjective J
      (Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) forgetRing) := by
    rw [← CategoryTheory.Presheaf.isLocallyInjective_forget_iff]
    change CategoryTheory.Presheaf.IsLocallyInjective J
      (Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) (CategoryTheory.forget CommRingCat))
    infer_instance
  exact CategoryTheory.Presheaf.isLocallyInjective_comp J (ordinaryIso Γ R).hom
    (Functor.whiskerRight (toSheafify J (ordinaryRing Γ R)) forgetRing)

/-- Additive comparison for the ring sheafification. -/
def comparisonRing :
    (presheafToSheaf J _).obj (ordinary ((sheafCompose J forgetRing).obj R) Γ) ⟶
      (sheafCompose J forgetRing).obj (ringSheaf Γ R) :=
  ⟨sheafifyLift _ (toRingSheaf Γ R) ((sheafCompose J forgetRing).obj (ringSheaf Γ R)).property⟩

instance : IsIso (comparisonRing Γ R) :=
  isIso_homMk_sheafifyLift _ (toRingSheaf Γ R)

/-- Additively, the ring sheaf consists of locally supported families. -/
def ringIso : (sheafCompose J forgetRing).obj (ringSheaf Γ R) ≅
    sheaf ((sheafCompose J forgetRing).obj R) Γ :=
  (asIso (comparisonRing Γ R)).symm ≪≫ asIso (comparison _ Γ)

@[reassoc (attr := simp)]
theorem toRingSheaf_ringIso :
    toRingSheaf Γ R ≫ (ringIso Γ R).hom.hom = inclusion _ Γ := by
  have h : toSheafify J _ ≫ (comparisonRing Γ R).hom = toRingSheaf Γ R :=
    toSheafify_sheafifyLift _ _ _
  rw [← h, Category.assoc]
  change toSheafify J _ ≫ (asIso (comparisonRing Γ R)).hom.hom ≫
    (asIso (comparisonRing Γ R)).inv.hom ≫ (comparison _ Γ).hom = _
  rw [← Category.assoc (asIso (comparisonRing Γ R)).hom.hom,
    ObjectProperty.isoHom_inv_id_hom, Category.id_comp]
  exact toSheafify_sheafifyLift _ _ _

theorem ringIso_coeff (U : Opens X) (s : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringIso Γ R).hom.hom.app (op U)
      ((toSheafify J (ordinaryRing Γ R)).app (op U) s)).val i = s.coeff i :=
  congrArg (fun z ↦ z.val i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toRingSheaf_ringIso Γ R) (op U)) s)

variable {U : Opens X}

/-- On quasi-compact opens sheafification does not change the ring of series. -/
def ringEquiv (hU : IsCompact (U : Set X)) :
    HahnSeries Γ (R.obj.obj (op U)) ≃+* (ringSheaf Γ R).obj.obj (op U) := by
  have e := ConcreteCategory.bijective_of_isIso ((ringIso Γ R).hom.hom.app (op U))
  let f := equiv (Γ := Γ) ((sheafCompose J forgetRing).obj R) hU
  let g := (toSheafify J (ordinaryRing Γ R)).app (op U)
  have he (s : HahnSeries Γ (R.obj.obj (op U))) :
      f ((ringIso Γ R).hom.hom.app (op U) (g s)) = s :=
    HahnSeries.ext (funext (ringIso_coeff Γ R U s))
  refine RingEquiv.ofBijective g.hom ⟨fun s t h ↦ ?_, fun y ↦ ?_⟩
  · exact (he s).symm.trans ((congrArg (fun z ↦ f ((ringIso Γ R).hom.hom.app (op U) z)) h).trans
      (he t))
  · exact ⟨f ((ringIso Γ R).hom.hom.app (op U) y), e.1 (f.injective (he _))⟩

/-- For two series represented on a common open, the product has the ordinary
convolution coefficients there. -/
theorem ringIso_mul_coeff (s t : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringIso Γ R).hom.hom.app (op U)
      (((toSheafify J (ordinaryRing Γ R)).app (op U)) s *
       ((toSheafify J (ordinaryRing Γ R)).app (op U)) t)).val i = (s * t).coeff i := by
  rw [← ringIso_coeff Γ R U (s * t) i]
  exact congrArg (fun z ↦ ((ringIso Γ R).hom.hom.app (op U) z).val i)
    (map_mul ((toSheafify J (ordinaryRing Γ R)).app (op U)).hom s t).symm

theorem ringEquiv_restrict {V : Opens X} (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X)) (h : V ≤ U) (s : HahnSeries Γ (R.obj.obj (op U))) :
    (ringSheaf Γ R).obj.map (homOfLE h).op (ringEquiv Γ R hU s) =
      ringEquiv Γ R hV (HahnSeries.mapRingHom (R.obj.map (homOfLE h).op).hom s) :=
  ConcreteCategory.congr_hom ((toSheafify J (ordinaryRing Γ R)).naturality (homOfLE h).op).symm s

theorem ringEquiv_coeff (hU : IsCompact (U : Set X))
    (s : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringIso Γ R).hom.hom.app (op U) (ringEquiv Γ R hU s)).val i = s.coeff i :=
  ringIso_coeff Γ R U s i

end TopCat.Sheaf.HahnSeries
