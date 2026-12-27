/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.TensorProduct
import TauCeti.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.Localization.Monoidal.Basic

/-!
# The symmetric monoidal category of derived complete objects

Let `A` be a commutative ring and `S` a multiplicative subset of `A`. The derived `S`-complete
objects of `D(A)` form a reflective subcategory, with reflection `L_S`. The maps inverted by `L_S`
are stable under derived tensor products (`TauCeti.isMonoidal_isLocal_derivedCompleteAt`), so the
symmetric monoidal structure of `D(A)` localizes to one on the derived `S`-complete objects, for
which `L_S` is a symmetric monoidal functor. This is Day's reflection theorem in the form of a
monoidal localization.

The tensor product is the completed derived tensor product `M ⊗̂ N = L_S(M ⊗^L N)`
(`TauCeti.derivedCompleteAtTensorIsoCurriedTensor`) and the unit is `L_S(A)`. The comparison takes
the braiding and the unitors of the completed tensor product to those of the monoidal category. So
the completed tensor product is associative and symmetric, with the coherences of a symmetric
monoidal category.

## Main definitions

* `TauCeti.derivedCompleteAt.instMonoidalCategory`,
  `TauCeti.derivedCompleteAt.instSymmetricCategory`: the symmetric monoidal structure on the derived
  `S`-complete objects.
* `TauCeti.derivedCompleteAt.instBraidedReflector`: the derived completion is a symmetric monoidal
  functor.
* `TauCeti.derivedCompleteAt.instLaxBraidedι`: the inclusion of the derived `S`-complete objects is
  lax symmetric monoidal, so it takes commutative algebra objects to commutative algebra objects.
* `TauCeti.derivedCompleteAt.instMonoidalClosed`: the monoidal category of derived `S`-complete
  objects is closed, with internal Hom `RHom_A(L, -)`.
* `TauCeti.derivedCompleteAtTensorIsoCurriedTensor`: the comparison with the completed derived
  tensor product `TauCeti.derivedCompleteAtTensor S`.
* `TauCeti.derivedCompleteAt.furtherCompletionBraided`: if every element of `T` divides an element
  of `S`, the derived completion `L_T` is a symmetric monoidal functor from the derived `S`-complete
  objects to the derived `T`-complete objects.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Paragraph
  B.1.
* B. Day, *A reflection theorem for closed categories*, J. Pure Appl. Algebra 2 (1972), 1–11.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DerivedCategory Opposite

universe w u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)] (S : Submonoid A)

/-- The reflection onto the derived `S`-complete objects is a localization at the maps inducing
bijections into all derived `S`-complete objects. -/
instance isLocalization_reflector_derivedCompleteAt :
    (reflector (derivedCompleteAt.{w} S).ι).IsLocalization (derivedCompleteAt S).isLocal :=
  (reflectorAdjunction _).isLocalization_isLocal_of_ι

/-- The maps inducing bijections into all derived `S`-complete objects are stable under tensor
products in `D(A)`. -/
instance isMonoidal_isLocal_derivedCompleteAt : (derivedCompleteAt.{w} S).isLocal.IsMonoidal :=
  .of_whiskerLeft fun L _ _ f hf ↦
    let e := (derivedTensorIsoCurriedTensor (ModuleCat.{u} A)).app L
    ((derivedCompleteAt.{w} S).isLocal.arrow_mk_iso_iff
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality f).symm)).1
        (isLocal_derivedTensor_obj_map hf L)

namespace derivedCompleteAt

/-- The **monoidal structure on the derived `S`-complete objects**, localized from the derived
tensor product of `D(A)`. Its unit is the derived completion of `A`. -/
instance instMonoidalCategory : MonoidalCategory (derivedCompleteAt.{w} S).FullSubcategory :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (reflector (derivedCompleteAt.{w} S).ι)
    (derivedCompleteAt.{w} S).isLocal (Iso.refl _)))

/-- The monoidal category of derived `S`-complete objects is symmetric. -/
instance instSymmetricCategory : SymmetricCategory (derivedCompleteAt.{w} S).FullSubcategory :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (reflector (derivedCompleteAt.{w} S).ι)
    (derivedCompleteAt.{w} S).isLocal (Iso.refl _)))

/-- **The derived completion is a monoidal functor** from `D(A)` to the derived `S`-complete
objects. -/
instance instMonoidalReflector : (reflector (derivedCompleteAt.{w} S).ι).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (reflector (derivedCompleteAt.{w} S).ι)
    (derivedCompleteAt.{w} S).isLocal (Iso.refl _)).Monoidal

/-- The derived completion is a braided monoidal functor. -/
instance instBraidedReflector : (reflector (derivedCompleteAt.{w} S).ι).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (reflector (derivedCompleteAt.{w} S).ι)
    (derivedCompleteAt.{w} S).isLocal (Iso.refl _)).Braided

/-- The unit of the derived `S`-complete objects is the derived completion of `A`, placed in degree
`0`. -/
theorem tensorUnit_eq : 𝟙_ (derivedCompleteAt.{w} S).FullSubcategory =
    (reflector (derivedCompleteAt.{w} S).ι).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj (𝟙_ (ModuleCat.{u} A))) :=
  (rfl)

/-- The unit comparison of the derived completion is the identity of the derived completion of
`A`. -/
@[simp]
theorem ε_reflector :
    Functor.LaxMonoidal.ε (reflector (derivedCompleteAt.{w} S).ι) = 𝟙 _ := (rfl)

/-- The inclusion of the derived `S`-complete objects into `D(A)` is lax monoidal, as the right
adjoint of a monoidal functor. -/
instance instLaxMonoidalι : (derivedCompleteAt.{w} S).ι.LaxMonoidal :=
  (reflectorAdjunction (derivedCompleteAt.{w} S).ι).rightAdjointLaxMonoidal

/-- The inclusion of the derived `S`-complete objects into `D(A)` is lax braided. -/
instance instLaxBraidedι : (derivedCompleteAt.{w} S).ι.LaxBraided :=
  (reflectorAdjunction (derivedCompleteAt.{w} S).ι).rightAdjointLaxBraided

end derivedCompleteAt

/-- The unit comparison `A ⟶ L_S(A)` of the inclusion of the derived `S`-complete objects induces
bijections into all derived `S`-complete objects. -/
theorem isLocal_ε_ι_derivedCompleteAt :
    (derivedCompleteAt.{w} S).isLocal (Functor.LaxMonoidal.ε (derivedCompleteAt.{w} S).ι) := by
  rw [ObjectProperty.isLocal_iff_isIso_leftAdjoint_map (reflectorAdjunction _),
    ← Adjunction.unit_app_unit_comp_map_η (reflectorAdjunction (derivedCompleteAt.{w} S).ι),
    Functor.map_comp]
  infer_instance

/-- The tensor comparison `M ⊗^L N ⟶ M ⊗̂ N` of the inclusion of the derived `S`-complete objects
induces bijections into all derived `S`-complete objects. -/
theorem isLocal_μ_ι_derivedCompleteAt (M N : (derivedCompleteAt.{w} S).FullSubcategory) :
    (derivedCompleteAt.{w} S).isLocal
      (Functor.LaxMonoidal.μ (derivedCompleteAt.{w} S).ι M N) := by
  rw [ObjectProperty.isLocal_iff_isIso_leftAdjoint_map (reflectorAdjunction _)]
  have h := Adjunction.map_μ_comp_counit_app_tensor
    (reflectorAdjunction (derivedCompleteAt.{w} S).ι) M N
  exact IsIso.of_isIso_fac_right h

/-- The completed derived tensor product of the derived completions of `M` and `N` is the derived
completion of the tensor product of `M` and `N` in the monoidal category `D(A)`. -/
def reflectorDerivedCompleteAtTensorIso :
    (((Functor.whiskeringLeft₂ _).obj (reflector (derivedCompleteAt.{w} S).ι)).obj
        (reflector (derivedCompleteAt.{w} S).ι)).obj (derivedCompleteAtTensor S) ≅
      curriedTensor (DerivedCategory (ModuleCat.{u} A)) ⋙
        (Functor.whiskeringRight _ _ _).obj (reflector (derivedCompleteAt S).ι) :=
  (derivedTensorCompReflectorIso S).symm ≪≫
    Functor.isoWhiskerRight (derivedTensorIsoCurriedTensor (ModuleCat.{u} A)) _

/-- The isomorphism `reflectorDerivedCompleteAtTensorIso` undoes the completion of the factors
(`TauCeti.derivedTensorCompReflectorIso`) and then identifies the derived tensor product with the
tensor product of `D(A)`. -/
@[reassoc]
theorem derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom
    (M N : DerivedCategory (ModuleCat.{u} A)) :
    ((derivedTensorCompReflectorIso S).hom.app M).app N ≫
        ((reflectorDerivedCompleteAtTensorIso S).hom.app M).app N =
      (reflector (derivedCompleteAt S).ι).map
        (((derivedTensorIsoCurriedTensor (ModuleCat.{u} A)).hom.app M).app N) := by
  simp [reflectorDerivedCompleteAtTensorIso, -derivedTensorCompReflectorIso_hom_app_app,
    ← NatTrans.comp_app_assoc]

/-- **The completed derived tensor product is the tensor product of the monoidal category of derived
`S`-complete objects**, naturally in both variables. -/
def derivedCompleteAtTensorIsoCurriedTensor :
    derivedCompleteAtTensor.{w} S ≅ curriedTensor (derivedCompleteAt.{w} S).FullSubcategory :=
  Localization.Monoidal.isoCurriedTensor (reflector (derivedCompleteAt.{w} S).ι)
    (derivedCompleteAt.{w} S).isLocal (reflectorDerivedCompleteAtTensorIso S)

/-- On derived completions, `derivedCompleteAtTensorIsoCurriedTensor` identifies both
`L_S M ⊗̂ L_S N` and `L_S M ⊗ L_S N` with `L_S(M ⊗^L N)`, by `derivedTensorCompReflectorIso` and by
the tensorator of the monoidal functor `L_S`. -/
@[reassoc]
theorem derivedTensorCompReflectorIso_hom_comp_derivedCompleteAtTensorIsoCurriedTensor_hom
    (M N : DerivedCategory (ModuleCat.{u} A)) :
    ((derivedTensorCompReflectorIso S).hom.app M).app N ≫
        ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app _).app _ =
      (reflector (derivedCompleteAt S).ι).map
          (((derivedTensorIsoCurriedTensor (ModuleCat.{u} A)).hom.app M).app N) ≫
        Functor.OplaxMonoidal.δ (reflector (derivedCompleteAt S).ι) M N := by
  rw [derivedCompleteAtTensorIsoCurriedTensor,
    Localization.Monoidal.isoCurriedTensor_hom_app_app,
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom_assoc]

/-- The isomorphism `derivedCompleteAtTensorIsoCurriedTensor` takes the braiding of the completed
tensor product to that of the monoidal category of derived `S`-complete objects. -/
@[reassoc]
theorem derivedCompleteAtTensorIsoCurriedTensor_braiding
    (M N : (derivedCompleteAt.{w} S).FullSubcategory) :
    ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app M).app N ≫ (β_ M N).hom =
      ((derivedCompleteAtTensorBraiding S).hom.app M).app N ≫
        ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app N).app M := by
  refine Localization.Monoidal.isoCurriedTensor_braiding _ _ (reflectorDerivedCompleteAtTensorIso S)
    (derivedCompleteAtTensorBraiding S).hom (fun X Y ↦ ?_) M N
  rw [← cancel_epi (((derivedTensorCompReflectorIso S).hom.app X).app Y),
    derivedTensorCompReflectorIso_hom_app_app_braiding_assoc,
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom,
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom_assoc,
    ← Functor.map_comp, ← Functor.map_comp, derivedTensorIsoCurriedTensor_braiding]

/-- The isomorphism `derivedCompleteAtTensorIsoCurriedTensor` takes the left unitor of the completed
tensor product to that of the monoidal category of derived `S`-complete objects. -/
@[reassoc]
theorem derivedCompleteAtTensorIsoCurriedTensor_leftUnitor
    (M : (derivedCompleteAt.{w} S).FullSubcategory) :
    ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app (𝟙_ _)).app M ≫ (λ_ M).hom =
      (derivedCompleteAtTensorLeftUnitor S).hom.app M := by
  refine Localization.Monoidal.isoCurriedTensor_leftUnitor _ _
    (reflectorDerivedCompleteAtTensorIso S)
    (derivedCompleteAtTensorLeftUnitor S).hom (fun X ↦ ?_) M
  rw [derivedCompleteAt.ε_reflector, (derivedCompleteAtTensor S).map_id, NatTrans.id_app,
    Category.id_comp,
    ← cancel_epi (((derivedTensorCompReflectorIso S).hom.app _).app X),
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom_assoc,
    ← Functor.map_comp, derivedTensorIsoCurriedTensor_leftUnitor]
  exact derivedTensorCompReflectorIso_left_unitality S X

/-- The isomorphism `derivedCompleteAtTensorIsoCurriedTensor` takes the right unitor of the
completed tensor product to that of the monoidal category of derived `S`-complete objects. -/
@[reassoc]
theorem derivedCompleteAtTensorIsoCurriedTensor_rightUnitor
    (M : (derivedCompleteAt.{w} S).FullSubcategory) :
    ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app M).app (𝟙_ _) ≫ (ρ_ M).hom =
      (derivedCompleteAtTensorRightUnitor S).hom.app M := by
  refine Localization.Monoidal.isoCurriedTensor_rightUnitor _ _
    (reflectorDerivedCompleteAtTensorIso S)
    (derivedCompleteAtTensorRightUnitor S).hom (fun X ↦ ?_) M
  rw [derivedCompleteAt.ε_reflector, ((derivedCompleteAtTensor S).obj _).map_id, Category.id_comp,
    ← cancel_epi (((derivedTensorCompReflectorIso S).hom.app X).app _),
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom_assoc,
    ← Functor.map_comp, derivedTensorIsoCurriedTensor_rightUnitor]
  exact derivedTensorCompReflectorIso_right_unitality S X

/-- **The monoidal category of derived `S`-complete objects is closed.** The internal Hom out of
`L` is `RHom_A(L, -)`, which preserves derived `S`-completeness
(`TauCeti.derivedCompleteAt.derivedHom`). -/
instance derivedCompleteAt.instMonoidalClosed :
    MonoidalClosed (derivedCompleteAt.{w} S).FullSubcategory where
  closed L :=
    { rightAdj := (derivedCompleteAt S).lift ((derivedCompleteAt S).ι ⋙
        (TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L.obj)) fun N ↦ N.property.derivedHom L.obj
      adj := (completedDerivedTensorAtHomAdj S L.obj).ofNatIsoLeft
        (((flipFunctor _ _ _).mapIso (derivedCompleteAtTensorIsoCurriedTensor S)).app L ≪≫
          (BraidedCategory.tensorLeftIsoTensorRight L).symm) }

section FurtherCompletion

open Functor.LaxMonoidal

variable {S} {T : Submonoid A}

/-- **Further completion is a symmetric monoidal functor.** If every element of `T` divides an
element of `S`, for instance if `T ≤ S`, then the derived completion at `T`, as a functor from the
derived `S`-complete objects to the derived `T`-complete objects, is braided monoidal:
`L_T(M ⊗̂_S N) ≅ L_T M ⊗̂_T L_T N`. The comparison maps are those of the composite of the lax
monoidal inclusion into `D(A)` with the monoidal functor `L_T`. -/
@[instance_reducible]
def derivedCompleteAt.furtherCompletionBraided (h : T ≤ S.saturation.toSubmonoid) :
    ((derivedCompleteAt.{w} S).ι ⋙ reflector (derivedCompleteAt.{w} T).ι).Braided :=
  let F := (derivedCompleteAt.{w} S).ι ⋙ reflector (derivedCompleteAt.{w} T).ι
  have hST {X Y : DerivedCategory (ModuleCat.{u} A)} {f : X ⟶ Y}
      (hf : (derivedCompleteAt S).isLocal f) :
      IsIso ((reflector (derivedCompleteAt.{w} T).ι).map f) :=
    (ObjectProperty.isLocal_iff_isIso_leftAdjoint_map (reflectorAdjunction _) _).1 fun N hN ↦
      hf N (derivedCompleteAt_mono_of_le_saturation h N hN)
  have : IsIso (ε F) := by
    have := hST (isLocal_ε_ι_derivedCompleteAt S)
    rw [comp_ε]
    infer_instance
  have (M N : (derivedCompleteAt.{w} S).FullSubcategory) : IsIso (μ F M N) := by
    have := hST (isLocal_μ_ι_derivedCompleteAt S M N)
    rw [comp_μ]
    infer_instance
  { Functor.Monoidal.ofLaxMonoidal F with
    braided := Functor.LaxBraided.braided }

end FurtherCompletion

end TauCeti
