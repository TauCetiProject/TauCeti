/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
import TauCeti.Algebra.Homology.Ext.EquivFor
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Adjunction
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Points and change of base of perfect algebras

For a perfect algebra `A` over `B`, the category of elements of the functor of points of `A` on
perfect `B`-algebras is the category of perfect `A`-algebras. This file builds the equivalence and
uses it to move relative cohomology of a map `A ⟶ D` of perfect `B`-algebras to relative
cohomology over `A`, where `A` is initial.

* `TauCeti.PerfectAlgCat.over` and `TauCeti.PerfectAlgCat.restrictScalars`: change of base for
  perfect algebras.
* `TauCeti.PerfectAlgCat.pointsEquivPerfectAlg`: the category of elements of the points of `A` is
  the category of perfect `A`-algebras.
* `TauCeti.PerfectAlgCat.subsingleton_relativeFreeOfHom_of_over`: relative `Ext` over the base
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

/-- A perfect algebra under `A` has a perfect `A`-algebra structure along the given homomorphism. -/
noncomputable abbrev over {A D : PerfectAlgCat p B} (f : A ⟶ D) : PerfectAlgCat p A.obj :=
  letI : Algebra A.obj D.obj := f.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of A.obj D.obj, D.property⟩

/-- Perfection is unaffected by restricting the base algebra. -/
noncomputable abbrev restrictScalars (A : PerfectAlgCat p B) :
    PerfectAlgCat p A.obj ⥤ PerfectAlgCat p B :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars (algebraMap B A.obj))
    fun D ↦ D.property

variable (A : PerfectAlgCat p B)

local notation "Y" => coyoneda.obj (Opposite.op A)

/-- A perfect `A`-algebra gives an element of the functor of points of `A`
by restriction of scalars. -/
noncomputable def perfectAlgToPoints :
    PerfectAlgCat p A.obj ⥤ (Y).Elements where
  obj D := by
    let E := (restrictScalars A).obj D
    let f : A.obj ⟶ E.obj := ConcreteCategory.ofHom (C := CommAlgCat.{u} B)
      { toRingHom := algebraMap A.obj D.obj
        commutes' := fun _ ↦ rfl }
    exact (Y).elementsMk E ⟨f⟩
  map {D E} f := by
    refine Functor.Elements.homMk ((restrictScalars A).map f) ?_
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change f.hom.hom (algebraMap A.obj D.obj a) = algebraMap A.obj E.obj a
    exact f.hom.hom.commutes a
  map_id _ := Functor.Elements.hom_ext ((restrictScalars A).map_id _)
  map_comp f g := Functor.Elements.hom_ext ((restrictScalars A).map_comp f g)

/-- The projection from the category of points restricts the scalars of a perfect algebra. -/
noncomputable def perfectAlgToPointsCompForgetIso :
    perfectAlgToPoints A ⋙ Elements.π (Y) ≅ restrictScalars A :=
  Iso.refl _

/-- A point of `A` is isomorphic to its target viewed as a perfect `A`-algebra. -/
private noncomputable def pointsUnderlyingIso (D : (Y).Elements) :
    D.obj ≅ ((restrictScalars A).obj (over D.val)) where
  hom := ⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} B)
    { RingHom.id D.obj.obj with commutes' := fun b ↦ (D.val.hom.hom.commutes b).symm }⟩
  inv := ⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} B)
    { RingHom.id D.obj.obj with commutes' := fun b ↦ D.val.hom.hom.commutes b }⟩
  hom_inv_id := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))
  inv_hom_id := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))

/-- `perfectAlgToPoints A` is faithful. -/
instance : (perfectAlgToPoints A).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
    congrArg (fun f ↦ f.hom.hom.hom x) h))

/-- `perfectAlgToPoints A` is full. -/
instance : (perfectAlgToPoints A).Full where
  map_surjective {D E} f := by
    let g : D ⟶ E := ⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} A.obj)
      { f.hom.hom.hom.toRingHom with
        commutes' := fun a ↦
          congrArg (fun g : A ⟶ (A.perfectAlgToPoints.obj E).obj ↦ g.hom.hom a) f.map_val }⟩
    exact ⟨g, Functor.Elements.hom_ext (ObjectProperty.hom_ext _
      (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)))⟩

/-- Every point of `A` is a perfect algebra over `A`, up to isomorphism. -/
instance : (perfectAlgToPoints A).EssSurj where
  mem_essImage D := by
    refine ⟨over D.val, ⟨(Functor.Elements.isoMk (pointsUnderlyingIso A D) ?_).symm⟩⟩
    exact ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))

/-- `perfectAlgToPoints A` is an equivalence. -/
instance : (perfectAlgToPoints A).IsEquivalence where

/-- The category of elements of the points of `A` is the category of perfect `A`-algebras. This
identifies cohomology over `A` with the relative slice comparison, in the universe of the
coefficient groups. -/
noncomputable abbrev pointsEquivPerfectAlg : (Y).Elements ≌ PerfectAlgCat p A.obj :=
  (perfectAlgToPoints A).asEquivalence.symm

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
          change f.hom.hom (algebraMap B D.obj b) =
            algebraMap A.obj E.obj (algebraMap B A.obj b)
          rw [← y.hom.hom.commutes b]
          exact f.hom.hom.commutes _ }⟩
    refine ⟨g, ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_))⟩
    change f.hom.hom (algebraMap A.obj (over y).obj a) = algebraMap A.obj E.obj a
    exact f.hom.hom.commutes a
  · rintro ⟨g, hg⟩
    refine ⟨⟨ConcreteCategory.ofHom (C := CommAlgCat.{u} A.obj)
      { g.hom.hom.toRingHom with commutes' := fun a ↦ ?_ }⟩⟩
    exact congrArg (fun h : A ⟶ (perfectAlgToPoints A |>.obj E).obj ↦ h.hom.hom a) hg

/-- Relative Ext vanishes over the base if it vanishes for the representing arrow over its
source. The category of elements identifies the two relative cohomology calculations. -/
theorem subsingleton_relativeFreeOfHom_of_over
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
  let P := (Functor.const X.Elements).obj PUnit.{u + 1}
  let Q := ψ ⋙ P
  let k : coyoneda.obj (Opposite.op I) ⟶ Q :=
    { app _ := TypeCat.ofHom (fun _ ↦ PUnit.unit)
      naturality _ _ _ := rfl }
  have : IsIso k := by
    have (E : PerfectAlgCat p A.obj) : IsIso (k.app E) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨fun _ _ _ ↦ hI.hom_ext _ _, fun a ↦ ⟨hI.to E, by cases a; rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  let V' := V.whiskerLeft ψ
  have hV : Subfunctor.range (coyoneda.map i.op) = V'.preimage k := by
    ext E a
    rw [Subfunctor.preimage_obj, Set.mem_preimage]
    rw [show V'.obj E = V.obj (ψ.obj E) from Subfunctor.whiskerLeft_obj ψ V E]
    rw [mem_preimage_tautologicalSection_iff X U (ψ.obj E)]
    have h₁ (f : over y ⟶ E) : (coyoneda.map i.op).app E f = i ≫ f :=
      CorepresentableBy.coyoneda_map_app_homEquiv i f
    have h₂ (g : D ⟶ (ψ.obj E).obj) :
        (coyoneda.map y.op).app (ψ.obj E).obj g = y ≫ g :=
      CorepresentableBy.coyoneda_map_app_homEquiv y g
    simp only [U, Subfunctor.range_obj, Set.mem_range, h₁, h₂]
    change (∃ f : over y ⟶ E, i ≫ f = a) ↔
      ∃ g : D ⟶ (perfectAlgToPoints A |>.obj E).obj, y ≫ g = (perfectAlgToPoints A |>.obj E).val
    rw [← exists_overHom_iff y]
    exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, hI.hom_ext _ _⟩⟩
  have h₁ := (subsingleton_ext_cokernel_congr hV n).mp h
  let kQ : cokernel (Functor.whiskerRight (V'.preimage k).ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight V'.ι AddCommGrpCat.free) :=
    cokernel.mapIso _ _ (Functor.isoWhiskerRight (asIso (V'.fromPreimage k)) AddCommGrpCat.free)
      (Functor.isoWhiskerRight (asIso k) AddCommGrpCat.free) (by
        simp only [Functor.isoWhiskerRight_hom, asIso_hom, ← Functor.whiskerRight_comp,
          V'.fromPreimage_ι])
  let iW := V.whiskerLeftCokernelFreeIso ψ ≪≫ kQ.symm
  have h₂ : Subsingleton (Ext.{t'} (ψ ⋙ W) (ψ ⋙ (Elements.π X ⋙ G)) n) :=
    ⟨fun a b ↦ (extAddEquivOfIso iW (Iso.refl _) n).injective (h₁.elim _ _)⟩
  let := HasExt.standard (X.Elements ⥤ AddCommGrpCat.{u})
  let adj := e.symm.toAdjunction
  let eW : e.functor ⋙ (ψ ⋙ W) ≅ W :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm W ≪≫ W.leftUnitor
  have hb := (adj.isExtComparisonBijective_unit (ψ ⋙ W) (Elements.π X ⋙ G)).bijective n
  have h₃ : Subsingleton (Ext W (Elements.π X ⋙ G) n) := ⟨fun a b ↦
    (extAddEquivOfIso eW.symm (Iso.refl _) n).injective (hb.injective (h₂.elim _ _))⟩
  exact ⟨fun a b ↦ (bijective_extComparison_relTautologicalSection X U G n).injective (h₃.elim _ _)⟩

end TauCeti.PerfectAlgCat
