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
namespace TauCeti.Topology.HahnSeriesSheaf

variable {X : TopCat.{max u v}} (P : TopCat.Presheaf AddCommGrpCat.{max u v} X)
  (F : TopCat.Sheaf AddCommGrpCat.{max u v} X)
  (Γ : Type v) [PartialOrder Γ]

/-- The Hahn series functor on additive commutative groups. -/
@[expose] def addSeriesFunctor : AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v} where
  obj A := AddCommGrpCat.of (HahnSeries Γ A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ s.map f.hom
      map_zero' := HahnSeries.map_zero f.hom.toZeroHom
      map_add' _ _ := HahnSeries.map_add f.hom }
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
    rfl

@[simp]
theorem addSeriesFunctor_map_coeff {A B : AddCommGrpCat.{max u v}} (f : A ⟶ B)
    (s : HahnSeries Γ A) (i : Γ) :
    ((addSeriesFunctor Γ).map f s).coeff i = f (s.coeff i) := by rfl

-- The object must reduce to Hahn series in the statement of ordinaryPresheaf_map_coeff.
/-- Ordinary Hahn series of sections, with one support condition on the whole open. -/
@[expose] def ordinaryPresheaf : TopCat.Presheaf AddCommGrpCat.{max u v} X :=
  P ⋙ addSeriesFunctor Γ

@[simp]
theorem ordinaryPresheaf_map_coeff {U V : (Opens X)ᵒᵖ} (f : U ⟶ V)
    (s : HahnSeries Γ (P.obj U)) (i : Γ) :
    ((ordinaryPresheaf P Γ).map f s).coeff i = P.map f (s.coeff i) := by rfl

/-- View an ordinary series as a locally supported family. -/
def inclusion : ordinaryPresheaf P Γ ⟶ presheaf P Γ where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨s.coeff, (mem_sections_iff P _).mpr fun _ hx ↦ ⟨U.unop, le_rfl, hx,
        by rw [restrict_refl]; exact s.isPWO_support⟩⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality U V h := by
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    funext i
    change ((ordinaryPresheaf P Γ).map h s).coeff i =
      ((presheaf P Γ).map h ⟨s.coeff, _⟩).val i
    -- The source of s is bundled as the object of the composite ordinary presheaf.
    erw [ordinaryPresheaf_map_coeff, presheaf_map_val, restrict_apply]
    rfl

@[simp]
theorem inclusion_app_coeff (U : Opens X) (s : HahnSeries Γ (P.obj (op U))) (i : Γ) :
    ((inclusion P Γ).app (op U) s).val i = s.coeff i := by rfl

/-- Ordinary Hahn series inject into locally supported coefficient families. -/
instance isLocallyInjective_inclusion :
    CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (inclusion P Γ) :=
  CategoryTheory.Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h ↦
    HahnSeries.ext (congrArg Subtype.val h)

/-- Locally supported families are represented near each point by ordinary Hahn series. -/
instance isLocallySurjective_inclusion :
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (inclusion P Γ) := by
  refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U s x hx ↦ ?_
  obtain ⟨V, h, hv, hs⟩ := (mem_sections_iff P _).mp s.property x hx
  exact ⟨V, h, ⟨⟨restrict P h s.val, hs⟩,
    Subtype.ext (presheaf_map_val P Γ (homOfLE h).op s).symm⟩, hv⟩

/-- The canonical comparison from the associated sheaf to locally supported families. -/
def comparison :
    (presheafToSheaf (Opens.grothendieckTopology X) _).obj (ordinaryPresheaf F.obj Γ) ⟶ sheaf F Γ :=
  ⟨sheafifyLift _ (inclusion F.obj Γ) (sheaf F Γ).property⟩

/-- The comparison identifies the sheafification of ordinary Hahn series with
the sheaf of families with locally partially well-ordered support. -/
instance isIso_comparison : IsIso (comparison F Γ) := by
  exact isIso_homMk_sheafifyLift _ (F := sheaf F Γ) (inclusion F.obj Γ)

@[reassoc (attr := simp)]
theorem toSheafify_comparison :
    toSheafify _ _ ≫ (comparison F Γ).hom = inclusion F.obj Γ :=
  toSheafify_sheafifyLift _ _ _

variable [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  (S : TopCat.Presheaf CommRingCat.{max u v} X) (R : TopCat.Sheaf CommRingCat.{max u v} X)

local notation "J" => Opens.grothendieckTopology X
local notation "forgetRing" => (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

local instance {Y : TopCat.{u}} : GrothendieckTopology.PreservesSheafification
    (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat.{u} RingCat ⋙ forget₂ RingCat AddCommGrpCat) :=
  GrothendieckTopology.instPreservesSheafification _ _

/-- The Hahn series functor on commutative rings. -/
@[expose] def ringSeriesFunctor : CommRingCat.{max u v} ⥤ CommRingCat.{max u v} where
  obj A := CommRingCat.of (HahnSeries Γ A)
  map f := CommRingCat.ofHom (HahnSeries.mapRingHom f.hom)
  map_id U := by
    apply CommRingCat.hom_ext
    exact HahnSeries.mapRingHom_id
  map_comp f g := by
    apply CommRingCat.hom_ext
    exact HahnSeries.mapRingHom_comp f.hom g.hom

@[simp]
theorem ringSeriesFunctor_map {A B : CommRingCat.{max u v}} (f : A ⟶ B) :
    (ringSeriesFunctor Γ).map f =
      CommRingCat.ofHom (HahnSeries.mapRingHom (Γ := Γ) f.hom) := by rfl

/-- The ring presheaf of ordinary Hahn series. -/
-- The map formula requires its source and target to reduce to ordinary series rings.
@[expose] def ordinaryRingPresheaf : TopCat.Presheaf CommRingCat.{max u v} X :=
  S ⋙ ringSeriesFunctor Γ

@[simp]
theorem ordinaryRingPresheaf_map {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    (ordinaryRingPresheaf Γ S).map f =
      CommRingCat.ofHom (HahnSeries.mapRingHom (Γ := Γ) (S.map f).hom) := by rfl

private def seriesForgetIso :
    forgetRing ⋙ addSeriesFunctor.{u, v} Γ ≅ ringSeriesFunctor Γ ⋙ forgetRing :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    -- The forgetful functors and the identity components leave functions unchanged.
    exact (HahnSeries.coeff_mapRingHom f.hom s i).symm)

/-- Forgetting multiplication commutes with forming the ordinary series presheaf. -/
private def ordinaryPresheafForgetIso : ordinaryPresheaf (S ⋙ forgetRing) Γ ≅
    ordinaryRingPresheaf Γ S ⋙ forgetRing :=
  Functor.isoWhiskerLeft S (seriesForgetIso Γ)

/-- Forming the commutative ring sheaf of Hahn series is functorial in the coefficients. -/
@[expose] def ringFunctor : TopCat.Sheaf CommRingCat.{max u v} X ⥤
    TopCat.Sheaf CommRingCat.{max u v} X :=
  CategoryTheory.Sheaf.composeAndSheafify J (ringSeriesFunctor Γ)

/-- The sheaf of commutative rings associated to the presheaf of ordinary series. -/
@[expose] def ringSheaf : TopCat.Sheaf CommRingCat.{max u v} X :=
  (ringFunctor Γ).obj R

/-- The underlying additive sheaf of the Hahn series ring sheaf is the sheaf of families
with locally partially well-ordered support. -/
def ringSheafAddIso : (sheafCompose J forgetRing).obj (ringSheaf Γ R) ≅
    sheaf ((sheafCompose J forgetRing).obj R) Γ :=
  ((sheafComposeNatIso J forgetRing (sheafificationAdjunction _ _)
    (sheafificationAdjunction _ _)).app (ordinaryRingPresheaf Γ R.obj)).symm ≪≫
    (presheafToSheaf J _).mapIso (ordinaryPresheafForgetIso Γ R.obj).symm ≪≫
    asIso (comparison ((sheafCompose J forgetRing).obj R) Γ)

private theorem ringSheafAddIso_hom_hom :
    (ringSheafAddIso Γ R).hom.hom =
      (sheafifyComposeIso J forgetRing (ordinaryRingPresheaf Γ R.obj)).inv ≫
        sheafifyMap J (ordinaryPresheafForgetIso Γ R.obj).inv ≫
          (comparison ((sheafCompose J forgetRing).obj R) Γ).hom := by
  -- Forgetting the composite of the three sheaf maps gives this presheaf composite.
  rfl

private theorem unit_comparison :
    Functor.whiskerRight (toSheafify J (ordinaryRingPresheaf Γ R.obj)) forgetRing ≫
      (ringSheafAddIso Γ R).hom.hom = (ordinaryPresheafForgetIso Γ R.obj).inv ≫
        inclusion (R.obj ⋙ forgetRing) Γ := by
  rw [ringSheafAddIso_hom_hom, ← Category.assoc, sheafComposeIso_inv_fac,
    ← Category.assoc, ← toSheafify_naturality, Category.assoc]
  exact congrArg ((ordinaryPresheafForgetIso Γ R.obj).inv ≫ ·)
    (toSheafify_comparison ((sheafCompose J forgetRing).obj R) Γ)

/-- The additive comparison sends the class of an ordinary series to its coefficients. -/
@[simp↓]
theorem ringSheafAddIso_toSheafify_coeff (U : Opens X)
    (s : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringSheafAddIso Γ R).hom.hom.app (op U)
      ((toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U) s)).val i = s.coeff i :=
  -- The forgetful comparison has identity components. Evaluating the unit equation
  -- therefore gives the coefficient of the inclusion on its right-hand side.
  congrArg (fun z ↦ z.val i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_comparison Γ R) (op U)) s)

variable {U : Opens X}

variable {Γ} in
/-- On quasi-compact opens sheafification does not change the ring of series. -/
def ringEquiv (hU : IsCompact (U : Set X)) :
    (ringSheaf Γ R).obj.obj (op U) ≃+* HahnSeries Γ (R.obj.obj (op U)) := by
  have e := ConcreteCategory.bijective_of_isIso ((ringSheafAddIso Γ R).hom.hom.app (op U))
  let f := equiv (Γ := Γ) ((sheafCompose J forgetRing).obj R) hU
  let g := (toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U)
  have he (s : HahnSeries Γ (R.obj.obj (op U))) :
      f ((ringSheafAddIso Γ R).hom.hom.app (op U) (g s)) = s :=
    by
      ext i
      exact (equiv_coeff _ hU _ i).trans (ringSheafAddIso_toSheafify_coeff Γ R U s i)
  have hl : Function.LeftInverse (fun y ↦ f ((ringSheafAddIso Γ R).hom.hom.app (op U) y)) g := he
  have hg : Function.Bijective g :=
    ⟨hl.injective, fun y ↦ ⟨f ((ringSheafAddIso Γ R).hom.hom.app (op U) y),
      e.1 (f.injective (he _))⟩⟩
  exact (RingEquiv.ofBijective g.hom hg).symm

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

/-- Around each point, two arbitrary sections are simultaneously represented by
ordinary series, and their product has the ordinary convolution coefficients there. -/
theorem exists_mul_coeff_of_mem (y z : (ringSheaf Γ R).obj.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U) (s t : HahnSeries Γ (R.obj.obj (op V))), x ∈ V ∧
      (toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op V) s =
        (ringSheaf Γ R).obj.map (homOfLE h).op y ∧
      (toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op V) t =
        (ringSheaf Γ R).obj.map (homOfLE h).op z ∧
      ∀ i, ((ringSheafAddIso Γ R).hom.hom.app (op V)
        ((ringSheaf Γ R).obj.map (homOfLE h).op (y * z))).val i = (s * t).coeff i := by
  let P := ordinaryRingPresheaf Γ R.obj
  let η := toSheafify J P
  obtain ⟨V, h, ⟨⟨s, h₁⟩, ⟨t, h₂⟩⟩, hxV⟩ :=
    GrothendieckTopology.intersection_covering J
      (Presheaf.imageSieve_mem J η y) (Presheaf.imageSieve_mem J η z) x hx
  refine ⟨V, h.le, s, t, hxV, h₁, h₂, fun i ↦ ?_⟩
  have hy : η.app (op V) s = (ringSheaf Γ R).obj.map (homOfLE h.le).op y := h₁
  have hz : η.app (op V) t = (ringSheaf Γ R).obj.map (homOfLE h.le).op z := h₂
  rw [map_mul, ← hy, ← hz]
  exact ringSheafAddIso_toSheafify_mul_coeff Γ R _ _ i

theorem ringEquiv_symm_apply (hU : IsCompact (U : Set X)) (s : HahnSeries Γ (R.obj.obj (op U))) :
    (ringEquiv R hU).symm s = (toSheafify J (ordinaryRingPresheaf Γ R.obj)).app (op U) s := by
  rfl

/-- On a quasi-compact open the additive comparison recovers each coefficient. -/
@[simp↓]
theorem ringSheafAddIso_ringEquiv_symm_coeff (hU : IsCompact (U : Set X))
    (s : HahnSeries Γ (R.obj.obj (op U))) (i : Γ) :
    ((ringSheafAddIso Γ R).hom.hom.app (op U) ((ringEquiv R hU).symm s)).val i = s.coeff i := by
  rw [ringEquiv_symm_apply]
  exact ringSheafAddIso_toSheafify_coeff Γ R U s i

@[simp]
theorem ringEquiv_coeff (hU : IsCompact (U : Set X))
    (y : (ringSheaf Γ R).obj.obj (op U)) (i : Γ) :
    (ringEquiv R hU y).coeff i = ((ringSheafAddIso Γ R).hom.hom.app (op U) y).val i := by
  obtain ⟨s, rfl⟩ := (ringEquiv (Γ := Γ) R hU).symm.surjective y
  rw [RingEquiv.apply_symm_apply, ringSheafAddIso_ringEquiv_symm_coeff]

/-- The ring equivalence commutes with restriction between quasi-compact opens. -/
theorem ringEquiv_restrict {V : Opens X} (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X)) (h : V ≤ U) (y : (ringSheaf Γ R).obj.obj (op U)) :
    ringEquiv R hV ((ringSheaf Γ R).obj.map (homOfLE h).op y) =
      HahnSeries.mapRingHom (R.obj.map (homOfLE h).op).hom (ringEquiv R hU y) := by
  obtain ⟨s, rfl⟩ := (ringEquiv (Γ := Γ) R hU).symm.surjective y
  rw [RingEquiv.apply_symm_apply]
  apply (ringEquiv (Γ := Γ) R hV).symm.injective
  rw [RingEquiv.symm_apply_apply,
    ringEquiv_symm_apply, ringEquiv_symm_apply]
  have he := (toSheafify J (ordinaryRingPresheaf Γ R.obj)).naturality (homOfLE h).op
  rw [ordinaryRingPresheaf_map] at he
  exact ConcreteCategory.congr_hom he.symm s

variable {R} {T : TopCat.Sheaf CommRingCat.{max u v} X}

/-- A morphism of coefficient presheaves acts coefficientwise on ordinary series. -/
def ordinaryRingPresheafMap {S T : TopCat.Presheaf CommRingCat.{max u v} X} (f : S ⟶ T) :
    ordinaryRingPresheaf Γ S ⟶ ordinaryRingPresheaf Γ T :=
  Functor.whiskerRight f (ringSeriesFunctor Γ)

@[simp]
theorem ordinaryRingPresheafMap_app {S T : TopCat.Presheaf CommRingCat.{max u v} X}
    (f : S ⟶ T) (U : (Opens X)ᵒᵖ) :
    (ordinaryRingPresheafMap Γ f).app U =
      CommRingCat.ofHom (HahnSeries.mapRingHom (Γ := Γ) (f.app U).hom) := by rfl

@[simp]
theorem ringFunctor_obj (R : TopCat.Sheaf CommRingCat.{max u v} X) :
    (ringFunctor Γ).obj R = ringSheaf Γ R := by rfl

theorem ringFunctor_map (f : R ⟶ T) :
    (ringFunctor Γ).map f = (presheafToSheaf J _).map (ordinaryRingPresheafMap Γ f.hom) := by rfl

/-- On a quasi-compact open the functor acts by the ordinary coefficient ring map. -/
@[simp]
theorem ringEquiv_map (f : R ⟶ T) (hU : IsCompact (U : Set X))
    (y : (ringSheaf Γ R).obj.obj (op U)) :
    ringEquiv T hU (((ringFunctor Γ).map f).hom.app (op U) y) =
      HahnSeries.mapRingHom (f.hom.app (op U)).hom (ringEquiv R hU y) := by
  obtain ⟨s, rfl⟩ := (ringEquiv (Γ := Γ) R hU).symm.surjective y
  rw [RingEquiv.apply_symm_apply]
  apply (ringEquiv (Γ := Γ) T hU).symm.injective
  refine ((ringEquiv (Γ := Γ) T hU).symm_apply_apply _).trans ?_
  rw [ringFunctor_map, ringEquiv_symm_apply, ringEquiv_symm_apply]
  have he := NatTrans.congr_app (toSheafify_naturality J
    (ordinaryRingPresheafMap Γ f.hom)) (op U)
  rw [NatTrans.comp_app, NatTrans.comp_app, ordinaryRingPresheafMap_app] at he
  exact ConcreteCategory.congr_hom he.symm s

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
  -- Whiskering by the forgetful functor leaves the underlying functions unchanged.
  -- Thus the composite at s is the additive comparison applied to the two sides of h.
  refine (congrArg (fun y ↦ ((ringSheafAddIso Γ T).hom.hom.app (op U) y).val i) h).trans ?_
  refine (ringSheafAddIso_toSheafify_coeff Γ T U (g.app (op U) s) i).trans ?_
  unfold g
  rw [ordinaryRingPresheafMap_app]
  refine (HahnSeries.coeff_mapRingHom (f.hom.app (op U)).hom s i).trans ?_
  rw [functor_map]
  exact (congrArg (f.hom.app (op U)) (ringSheafAddIso_toSheafify_coeff Γ R U s i).symm).trans
    (map_apply (fun _ : Γ ↦ (sheafCompose J forgetRing).map f) _ i).symm

@[simp↓]
theorem ringSheafAddIso_map_coeff (f : R ⟶ T) (y : (ringSheaf Γ R).obj.obj (op U)) (i : Γ) :
    ((ringSheafAddIso Γ T).hom.hom.app (op U) (((ringFunctor Γ).map f).hom.app (op U) y)).val i =
      f.hom.app (op U) (((ringSheafAddIso Γ R).hom.hom.app (op U) y).val i) := by
  have h := ringSheafAddIso_naturality Γ f
  rw [functor_map] at h
  exact (congrArg (fun k ↦ (k.hom.app (op U) y).val i) h).trans
    (map_apply (fun _ : Γ ↦ (sheafCompose J forgetRing).map f) _ i)

end TauCeti.Topology.HahnSeriesSheaf
