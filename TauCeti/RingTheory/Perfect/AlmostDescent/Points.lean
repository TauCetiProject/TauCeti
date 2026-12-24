/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
import TauCeti.Algebra.Homology.Ext.EquivFor
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Adjunction
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Relative cohomology of perfect algebras after change of base

For a perfect algebra `A` over `B`, the category of elements of the functor of points of `A` on
perfect `B`-algebras is the category of perfect `A`-algebras
(`TauCeti.PerfectAlgCat.pointsEquivPerfectAlg`). This file uses the equivalence to move relative
cohomology of a map `A ⟶ D` of perfect `B`-algebras to relative cohomology over `A`, where `A`
is initial.

* `TauCeti.PerfectAlgCat.subsingleton_ext_relativeFreeOfHom_of_over`: relative `Ext` over the base
  vanishes when it vanishes over the source of the map.

## Provenance

Adapted from `New.Variety.hasUniversalPoints_restrictPerfectAlg` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.PerfectAlgCat

variable {p : ℕ} {B : Type u} [CommRing B]

variable (A : PerfectAlgCat p B)

local notation "Y" => coyoneda.obj (Opposite.op A)

variable {A} {D : PerfectAlgCat p B} (y : A ⟶ D)

private theorem exists_overHom_iff {E : PerfectAlgCat p A.obj} :
    Nonempty (over y ⟶ E) ↔
      ∃ g : D ⟶ (perfectAlgToPoints A |>.obj E).obj,
        y ≫ g = (perfectAlgToPoints A |>.obj E).val := by
  constructor
  · rintro ⟨f⟩
    let g : D ⟶ (perfectAlgToPoints A |>.obj E).obj :=
      ⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} B)
      { f.hom.hom.toRingHom with
        commutes' := fun b ↦ by
          -- both sides are ring maps `B → E` through `D` and through `A`
          change f.hom.hom (algebraMap B D.obj b) =
            algebraMap A.obj E.obj (algebraMap B A.obj b)
          rw [← y.hom.hom.commutes b, ← algebraMap_over_apply]
          exact f.hom.hom.commutes _ }⟩
    refine ⟨g, ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_))⟩
    rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply,
      perfectAlgToPoints_obj_val_hom_apply,
      ← algebraMap_over_apply y]
    exact f.hom.hom.commutes a
  · rintro ⟨g, hg⟩
    refine ⟨⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} A.obj)
      { g.hom.hom.toRingHom with commutes' := fun a ↦ ?_ }⟩⟩
    exact congrArg (fun h : A ⟶ (perfectAlgToPoints A |>.obj E).obj ↦ h.hom.hom a) hg

/-- The points of an initial perfect `A`-algebra form the constant functor. -/
private noncomputable def coyonedaInitialToConst {I : PerfectAlgCat p A.obj} :
    coyoneda.obj (Opposite.op I) ⟶
      perfectAlgToPoints A ⋙ (Functor.const (Y).Elements).obj PUnit.{u + 1} where
  app _ := TypeCat.ofHom (fun _ ↦ PUnit.unit)
  naturality _ _ _ := rfl

private theorem isIso_coyonedaInitialToConst {I : PerfectAlgCat p A.obj} (hI : IsInitial I) :
    IsIso (coyonedaInitialToConst (A := A) (I := I)) := by
  have (E : PerfectAlgCat p A.obj) : IsIso ((coyonedaInitialToConst (A := A) (I := I)).app E) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun _ _ _ ↦ hI.hom_ext _ _, fun a ↦ ⟨hI.to E, by cases a; rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Under `perfectAlgToPoints A`, the maps out of an initial `I` that factor through
`i : I ⟶ over y` correspond to the points of `A` that factor through `y`: the range of
`coyoneda.map i.op` is the preimage, along the points of `I`, of the restriction of the
points of `A` whose tautological point factors through `y`. -/
private theorem range_coyoneda_map_eq_preimage {I : PerfectAlgCat p A.obj} (hI : IsInitial I)
    (i : I ⟶ over y) :
    Subfunctor.range (coyoneda.map i.op) =
      ((((Subfunctor.range (coyoneda.map y.op)).whiskerLeft (Elements.π (Y))).preimage
        (tautologicalSection (Y))).whiskerLeft (perfectAlgToPoints A)).preimage
        coyonedaInitialToConst := by
  let ψ := perfectAlgToPoints A
  let U := Subfunctor.range (coyoneda.map y.op)
  let V := (U.whiskerLeft (Elements.π (Y))).preimage (tautologicalSection (Y))
  ext E a
  rw [Subfunctor.preimage_obj, Set.mem_preimage]
  rw [show (V.whiskerLeft ψ).obj E = V.obj (ψ.obj E) from Subfunctor.whiskerLeft_obj ψ V E]
  rw [mem_preimage_tautologicalSection_iff (Y) U (ψ.obj E)]
  have h₁ (f : over y ⟶ E) : (coyoneda.map i.op).app E f = i ≫ f :=
    CorepresentableBy.coyoneda_map_app_homEquiv i f
  have h₂ (g : D ⟶ (ψ.obj E).obj) :
      (coyoneda.map y.op).app (ψ.obj E).obj g = y ≫ g :=
    CorepresentableBy.coyoneda_map_app_homEquiv y g
  simp only [U, Subfunctor.range_obj, Set.mem_range, h₁, h₂]
  -- `ψ.obj E` unfolds to the point `algebraMap A E` of `A` in the restriction of scalars of `E`
  change (∃ f : over y ⟶ E, i ≫ f = a) ↔
    ∃ g : D ⟶ (perfectAlgToPoints A |>.obj E).obj, y ≫ g = (perfectAlgToPoints A |>.obj E).val
  rw [← exists_overHom_iff y]
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, hI.hom_ext _ _⟩⟩

/-- The relative `Ext` groups of `y : A ⟶ D` over the base `B`, with coefficients `G`, vanish in
degree `n` if those of `i : I ⟶ over y` over `A` do, for `I` initial and with coefficients `G`
restricted to perfect `A`-algebras. -/
theorem subsingleton_ext_relativeFreeOfHom_of_over
    [HasExt.{t} (PerfectAlgCat p B ⥤ AddCommGrpCat.{u})]
    [HasExt.{t'} (PerfectAlgCat p A.obj ⥤ AddCommGrpCat.{u})]
    {I : PerfectAlgCat p A.obj} (hI : IsInitial I) (i : I ⟶ over y)
    (G : PerfectAlgCat p B ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (h : Subsingleton (Ext.{t'} (relativeFreeOfHom i)
      (perfectAlgToPoints A ⋙ Elements.π (Y) ⋙ G) n)) :
    Subsingleton (Ext.{t} (relativeFreeOfHom y) G n) := by
  let X := Y
  let U := Subfunctor.range (coyoneda.map y.op)
  let V := (U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)
  let W := cokernel (Functor.whiskerRight V.ι AddCommGrpCat.free)
  let e := pointsEquivPerfectAlg A
  let ψ := perfectAlgToPoints A
  let k := coyonedaInitialToConst (A := A) (I := I)
  have := isIso_coyonedaInitialToConst hI
  let V' := V.whiskerLeft ψ
  -- the relative functor of `i` is the restriction along `ψ` of the cokernel `W`
  have h₁ := (subsingleton_ext_cokernel_congr (range_coyoneda_map_eq_preimage y hI i) n).mp h
  let kQ : cokernel (Functor.whiskerRight (V'.preimage k).ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight V'.ι AddCommGrpCat.free) :=
    cokernel.mapIso _ _ (Functor.isoWhiskerRight (asIso (V'.fromPreimage k)) AddCommGrpCat.free)
      (Functor.isoWhiskerRight (asIso k) AddCommGrpCat.free) (by
        simp only [Functor.isoWhiskerRight_hom, asIso_hom, ← Functor.whiskerRight_comp,
          V'.fromPreimage_ι])
  let iW := V.whiskerLeftCokernelFreeIso ψ ≪≫ kQ.symm
  have h₂ : Subsingleton (Ext.{t'} (ψ ⋙ W) (ψ ⋙ (Elements.π X ⋙ G)) n) :=
    ⟨fun a b ↦ (extAddEquivOfIso iW (Iso.refl _) n).injective (h₁.elim _ _)⟩
  -- the equivalence `e` moves the `Ext` groups to the category of elements of `X`
  let := HasExt.standard (X.Elements ⥤ AddCommGrpCat.{u})
  let adj := e.symm.toAdjunction
  let eW : e.functor ⋙ (ψ ⋙ W) ≅ W :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm W ≪≫ W.leftUnitor
  have hb := (adj.isExtComparisonBijective_unit (ψ ⋙ W) (Elements.π X ⋙ G)).bijective n
  have h₃ : Subsingleton (Ext W (Elements.π X ⋙ G) n) := ⟨fun a b ↦
    (extAddEquivOfIso eW.symm (Iso.refl _) n).injective (hb.injective (h₂.elim _ _))⟩
  -- the tautological section identifies these with the relative `Ext` groups of `y`
  exact ⟨fun a b ↦ (bijective_extComparison_relTautologicalSection X U G n).injective (h₃.elim _ _)⟩

end TauCeti.PerfectAlgCat
