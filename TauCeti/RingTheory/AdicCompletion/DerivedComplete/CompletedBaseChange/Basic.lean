/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalars.Comp
public import TauCeti.CategoryTheory.ObjectProperty.Reflective
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.RestrictScalars
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Localization

/-!
# Completed base change of derived complete objects

Let `f : A → B` be a homomorphism of commutative rings, `S` a multiplicative subset of `A` and `T` a
multiplicative subset of `B`. The derived base
change `M ⊗^L_A B` of a derived `S`-complete object `M` of `D(A)` is usually not derived complete at
`T`, even if `f` is flat. The *completed base change* (`TauCeti.completedBaseChangeAt`) is its
derived completion at `T`, a functor from the derived `S`-complete objects of `D(A)` to the derived
`T`-complete objects of `D(B)`.

Suppose that `T` is contained in the saturation of `f(S)`, for instance `T = f(S)`. Then restriction
of scalars sends derived `T`-complete objects to derived `S`-complete objects
(`TauCeti.restrictScalarsDerivedCompleteAt`), and completed base change is its left adjoint
(`TauCeti.completedBaseChangeAtAdj`). Consequently completing before base change makes no
difference: for every `M` in `D(A)`, the completion of `M ⊗^L_A B` at `T` is the completed base
change of the completion of `M` at `S` (`TauCeti.reflectorCompCompletedBaseChangeAtIso`). From this
we deduce that completed base change

* sends the completion of `A` to the completion of `B`
  (`TauCeti.completedBaseChangeAtReflectorSelfIso`);
* along the identity is the identity (`TauCeti.completedBaseChangeAtId`);
* along a composite `A → B → C` is the composite of the completed base changes, for a multiplicative
  subset of `C` contained in the saturation of the image of `T`
  (`TauCeti.completedBaseChangeAtComp`).

If `T = f(S)` and `B` is the localization of `A` at a multiplicative subset `U` whose elements act
invertibly on every derived `S`-complete object, then completed base change and restriction of
scalars are inverse equivalences (`TauCeti.derivedCompleteAtEquivalence`): the derived `S`-complete
objects over `A` and the derived `T`-complete objects over `B` are the same.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Paragraph
  B.1, for the Habiro completion, the case of interest.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' w'' u

namespace TauCeti

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w''} (ModuleCat.{u} C)]

section Adjunction

variable (f : A →+* B) (S : Submonoid A) (T : Submonoid B)

/-- The **completed base change** along `f : A → B`: the functor sending a derived `S`-complete
object `M` of `D(A)` to the derived completion of `M ⊗^L_A B` at `T`. It is an abbreviation, like
`TauCeti.derivedCompletionAt`, so that its values compute to such derived completions. -/
abbrev completedBaseChangeAt :
    (derivedCompleteAt.{w} S).FullSubcategory ⥤ (derivedCompleteAt.{w'} T).FullSubcategory :=
  (derivedCompleteAt S).ι ⋙ derivedExtendScalars f ⋙ reflector (derivedCompleteAt T).ι

variable {S T} (h : T ≤ (S.map f).saturation.toSubmonoid)

/-- Restriction of scalars along `f : A → B`, as a functor from the derived `T`-complete objects of
`D(B)` to the derived `S`-complete objects of `D(A)`, where `T` is contained in the saturation
of the image of `S`. -/
abbrev restrictScalarsDerivedCompleteAt :
    (derivedCompleteAt.{w'} T).FullSubcategory ⥤ (derivedCompleteAt.{w} S).FullSubcategory :=
  (derivedCompleteAt S).lift
    ((derivedCompleteAt T).ι ⋙ (ModuleCat.restrictScalars.{u} f).mapDerivedCategory)
    fun M ↦ M.property.restrictScalars h

/-- **Completed base change is left adjoint to restriction of scalars** between derived complete
objects. -/
def completedBaseChangeAtAdj :
    completedBaseChangeAt.{w, w'} f S T ⊣ restrictScalarsDerivedCompleteAt.{w, w'} f h :=
  (derivedExtendScalarsAdj f).restrictReflective (reflectorAdjunction (derivedCompleteAt T).ι)
    fun _ hM ↦ hM.restrictScalars h

/-- The unit of the completed base change adjunction is the unit `M ⟶ M ⊗^L_A B` of the derived base
change, followed by the unit of the derived completion of `M ⊗^L_A B`. -/
@[simp]
theorem completedBaseChangeAtAdj_unit_app_hom (M : (derivedCompleteAt.{w} S).FullSubcategory) :
    dsimp% ((completedBaseChangeAtAdj.{w, w'} f h).unit.app M).hom =
      (derivedExtendScalarsAdj f).unit.app M.obj ≫
        (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map
          ((derivedCompletionAtUnit T).app ((derivedExtendScalars f).obj M.obj)) :=
  Adjunction.restrictReflective_unit_app_hom ..

/-- The counit of the completed base change adjunction is the derived completion of the counit of
the derived base change adjunction, followed by the counit of the derived completion. -/
@[simp]
theorem completedBaseChangeAtAdj_counit_app (M : (derivedCompleteAt.{w'} T).FullSubcategory) :
    dsimp% (completedBaseChangeAtAdj.{w, w'} f h).counit.app M =
      (reflector (derivedCompleteAt T).ι).map ((derivedExtendScalarsAdj f).counit.app M.obj) ≫
        (reflectorAdjunction (derivedCompleteAt T).ι).counit.app M :=
  Adjunction.restrictReflective_counit_app ..

/-- **Base change of a completion is completed base change.** For `M` in `D(A)`, the derived
completion of `M ⊗^L_A B` at `T`, contained in the saturation of the image of `S`, is the completed
base change of the derived completion of `M` at `S`, naturally in `M`. -/
def reflectorCompCompletedBaseChangeAtIso :
    derivedExtendScalars f ⋙ reflector (derivedCompleteAt.{w'} T).ι ≅
      reflector (derivedCompleteAt.{w} S).ι ⋙ completedBaseChangeAt f S T :=
  (derivedExtendScalarsAdj f).reflectorCompIso (reflectorAdjunction (derivedCompleteAt S).ι)
    (reflectorAdjunction (derivedCompleteAt T).ι) fun _ hM ↦ hM.restrictScalars h

/-- The comparison `reflectorCompCompletedBaseChangeAtIso` is induced by the unit
`M ⟶ derivedCompletionAt S M`. -/
@[simp]
theorem reflectorCompCompletedBaseChangeAtIso_hom_app (M : DerivedCategory (ModuleCat.{u} A)) :
    dsimp% (reflectorCompCompletedBaseChangeAtIso.{w, w'} f h).hom.app M =
      (reflector (derivedCompleteAt T).ι).map
        ((derivedExtendScalars f).map ((derivedCompletionAtUnit S).app M)) :=
  Adjunction.reflectorCompIso_hom_app ..

/-- **Completed base change preserves the unit object**: it sends the derived completion of `A` at
`S` to the derived completion of `B` at `T`, contained in the saturation of the image
of `S`. -/
def completedBaseChangeAtReflectorSelfIso :
    (completedBaseChangeAt.{w, w'} f S T).obj ((reflector (derivedCompleteAt S).ι).obj
        ((singleFunctor (ModuleCat.{u} A) 0).obj (.of A A))) ≅
      (reflector (derivedCompleteAt T).ι).obj ((singleFunctor (ModuleCat.{u} B) 0).obj (.of B B)) :=
  ((reflectorCompCompletedBaseChangeAtIso f h).app _).symm ≪≫
    (reflector (derivedCompleteAt T).ι).mapIso (f.derivedExtendScalarsUnitIso 0)

/-- The comparison `completedBaseChangeAtReflectorSelfIso` is induced by `A ⊗^L_A B ≅ B`. -/
@[reassoc (attr := simp)]
theorem map_unit_comp_completedBaseChangeAtReflectorSelfIso_hom :
    (reflector (derivedCompleteAt.{w'} T).ι).map ((derivedExtendScalars f).map
        ((derivedCompletionAtUnit.{w} S).app ((singleFunctor (ModuleCat.{u} A) 0).obj (.of A A)))) ≫
      (completedBaseChangeAtReflectorSelfIso.{w, w'} f h).hom =
        (reflector (derivedCompleteAt T).ι).map (f.derivedExtendScalarsUnitIso 0).hom := by
  have h' := reflectorCompCompletedBaseChangeAtIso_hom_app.{w, w'} f h
    ((singleFunctor (ModuleCat.{u} A) 0).obj (.of A A))
  rw [completedBaseChangeAtReflectorSelfIso, ← h']
  simp [-reflectorCompCompletedBaseChangeAtIso_hom_app]

end Adjunction

section Functoriality

/-- Completed base change along the identity is the identity. -/
def completedBaseChangeAtId (S : Submonoid A) :
    completedBaseChangeAt.{w, w} (RingHom.id A) S S ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (derivedCompleteAt S).ι
      (Functor.isoWhiskerRight (derivedExtendScalarsId A) (reflector (derivedCompleteAt S).ι) ≪≫
        Functor.leftUnitor _) ≪≫
    asIso (reflectorAdjunction (derivedCompleteAt S).ι).counit

/-- The comparison `completedBaseChangeAtId` is induced by `M ⊗^L_A A ≅ M`, for `M` derived
complete. -/
@[simp]
theorem completedBaseChangeAtId_hom_app (S : Submonoid A)
    (M : (derivedCompleteAt.{w} S).FullSubcategory) :
    dsimp% (completedBaseChangeAtId S).hom.app M =
      (reflector (derivedCompleteAt S).ι).map ((derivedExtendScalarsId A).hom.app M.obj) ≫
        (reflectorAdjunction (derivedCompleteAt S).ι).counit.app M := by
  simp [completedBaseChangeAtId]

variable (f : A →+* B) (g : B →+* C) (S : Submonoid A) {T : Submonoid B} {W : Submonoid C}
  (h : W ≤ (T.map g).saturation.toSubmonoid)

/-- **Completed base changes compose.** Let `S`, `T` and `W` be multiplicative subsets of `A`, `B`
and `C`, with `W` contained in the saturation of the image of `T` under `g`. Completed base change
along `A → B → C` from `S` to `W` is completed base change along `f : A → B` from `S` to `T`
followed by completed base change along `g : B → C` from `T` to `W`: completing `M ⊗^L_A B` at `T`
before the second base change makes no difference. -/
def completedBaseChangeAtComp :
    completedBaseChangeAt.{w, w''} (g.comp f) S W ≅
      completedBaseChangeAt.{w, w'} f S T ⋙ completedBaseChangeAt.{w', w''} g T W :=
  Functor.isoWhiskerLeft (derivedCompleteAt S).ι
    (Functor.isoWhiskerRight (derivedExtendScalarsComp.{w, w', w''} f g)
        (reflector (derivedCompleteAt W).ι) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (derivedExtendScalars f) (reflectorCompCompletedBaseChangeAtIso g h))

/-- The comparison `completedBaseChangeAtComp` is induced by `M ⊗^L_A C ≅ (M ⊗^L_A B) ⊗^L_B C` and
the unit of the derived completion of `M ⊗^L_A B`. -/
@[simp]
theorem completedBaseChangeAtComp_hom_app (M : (derivedCompleteAt.{w} S).FullSubcategory) :
    dsimp% (completedBaseChangeAtComp.{w, w', w''} f g S h).hom.app M =
      (reflector (derivedCompleteAt W).ι).map ((derivedExtendScalarsComp f g).hom.app M.obj) ≫
        (reflector (derivedCompleteAt W).ι).map ((derivedExtendScalars g).map
          ((derivedCompletionAtUnit T).app ((derivedExtendScalars f).obj M.obj))) := by
  simp [completedBaseChangeAtComp]

end Functoriality

section IsLocalization

variable [Algebra A B] (U : Submonoid A) [IsLocalization U B] {S : Submonoid A} {T : Submonoid B}
  (h : S.map (algebraMap A B) = T) (hU : ∀ M : DerivedCategory (ModuleCat.{u} A),
    derivedCompleteAt S M → ∀ s ∈ U, IsIso (s • 𝟙 M))

include U hU in
/-- Let `B` be the localization of `A` at `U` and `T` the image of `S` in `B`. If every element of
`U` acts invertibly on every derived `S`-complete object of `D(A)`, then restriction of scalars from
the derived `T`-complete objects of `D(B)` to the derived `S`-complete objects of `D(A)` is an
equivalence. -/
theorem isEquivalence_restrictScalarsDerivedCompleteAt :
    (restrictScalarsDerivedCompleteAt.{w, w'} (algebraMap A B)
      (h.ge.trans Submonoid.le_toSubmonoid_saturation)).IsEquivalence := by
  have := IsLocalization.flat B U
  have := IsLocalization.isEpi U B
  have : (restrictScalarsDerivedCompleteAt.{w, w'} (algebraMap A B)
      (h.ge.trans Submonoid.le_toSubmonoid_saturation)).EssSurj := ⟨fun M ↦ by
    obtain ⟨N, ⟨e⟩⟩ := (essImage_mapDerivedCategory_restrictScalars_iff.{w, w'} (B := B) U M.obj).2
      (hU M.obj M.property)
    exact ⟨⟨N, (derivedCompleteAt_restrictScalars_iff _ h N).1
      ((derivedCompleteAt S).prop_of_iso e.symm M.property)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  exact {}

/-- **Derived complete objects over a localization.** Let `B` be the localization of `A` at `U` and
`T` the image of `S` in `B`. If every element of `U` acts invertibly on every derived `S`-complete
object of `D(A)`, then completed base change and restriction of scalars are inverse equivalences
between the derived `S`-complete objects of `D(A)` and the derived `T`-complete objects of `D(B)`.
It is exposed because its unit and counit, which are those of `completedBaseChangeAtAdj`, have the
expected types only after unfolding it. -/
@[expose]
def derivedCompleteAtEquivalence :
    (derivedCompleteAt.{w} S).FullSubcategory ≌ (derivedCompleteAt.{w'} T).FullSubcategory :=
  haveI := isEquivalence_restrictScalarsDerivedCompleteAt.{w, w'} U h hU
  let adj := completedBaseChangeAtAdj.{w, w'} (algebraMap A B)
    (h.ge.trans Submonoid.le_toSubmonoid_saturation)
  haveI := adj.isEquivalence_left_of_isEquivalence_right
  adj.toEquivalence

/-- The functor of `derivedCompleteAtEquivalence` is completed base change. -/
@[simp]
theorem derivedCompleteAtEquivalence_functor :
    (derivedCompleteAtEquivalence.{w, w'} U h hU).functor =
      completedBaseChangeAt (algebraMap A B) S T :=
  (rfl)

/-- The inverse of `derivedCompleteAtEquivalence` is restriction of scalars. -/
@[simp]
theorem derivedCompleteAtEquivalence_inverse :
    (derivedCompleteAtEquivalence.{w, w'} U h hU).inverse =
      restrictScalarsDerivedCompleteAt (algebraMap A B)
        (h.ge.trans Submonoid.le_toSubmonoid_saturation) :=
  (rfl)

/-- The unit of `derivedCompleteAtEquivalence` is the unit of the completed base change
adjunction. -/
@[simp]
theorem derivedCompleteAtEquivalence_unitIso_hom_app
    (M : (derivedCompleteAt.{w} S).FullSubcategory) :
    (derivedCompleteAtEquivalence.{w, w'} U h hU).unitIso.hom.app M =
      (completedBaseChangeAtAdj (algebraMap A B)
        (h.ge.trans Submonoid.le_toSubmonoid_saturation)).unit.app M :=
  (rfl)

/-- The counit of `derivedCompleteAtEquivalence` is the counit of the completed base change
adjunction. -/
@[simp]
theorem derivedCompleteAtEquivalence_counitIso_hom_app
    (N : (derivedCompleteAt.{w'} T).FullSubcategory) :
    (derivedCompleteAtEquivalence.{w, w'} U h hU).counitIso.hom.app N =
      (completedBaseChangeAtAdj (algebraMap A B)
        (h.ge.trans Submonoid.le_toSubmonoid_saturation)).counit.app N :=
  (rfl)

end IsLocalization

end TauCeti
