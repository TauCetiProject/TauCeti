/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.CategoryTheory.Localization.Bousfield
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Braided.Reflection
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.TensorProduct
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
  objects is closed, with internal Hom `RHom_A(L, -)` (`TauCeti.derivedCompleteAt.ihom_obj_obj`),
  on which a morphism `f` in `L` acts by `RHom_A(f, -)` (`TauCeti.derivedCompleteAt.pre_app_hom`).
* `TauCeti.derivedCompleteAtTensorIsoCurriedTensor`: the comparison with the completed derived
  tensor product `TauCeti.derivedCompleteAtTensor S`.
* `TauCeti.derivedCompletionAtBraidedOfLESaturation`: if every element of `T` divides an element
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

/-- The unit of the derived `S`-complete objects is `L_S(A[0])`, the derived completion of the
complex `A[0]` given by `A` in degree `0`. The completion can have cohomology in other degrees. -/
theorem tensorUnit_eq : 𝟙_ (derivedCompleteAt.{w} S).FullSubcategory =
    (reflector (derivedCompleteAt.{w} S).ι).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj (𝟙_ (ModuleCat.{u} A))) :=
  (rfl)

/-- The unit comparison of the derived completion is the identity of the derived completion of
`A`. -/
@[simp]
theorem reflector_ε :
    Functor.LaxMonoidal.ε (reflector (derivedCompleteAt.{w} S).ι) = 𝟙 _ := (rfl)

/-- The inclusion of the derived `S`-complete objects into `D(A)` is lax monoidal, as the right
adjoint of a monoidal functor. -/
instance instLaxMonoidalι : (derivedCompleteAt.{w} S).ι.LaxMonoidal :=
  (reflectorAdjunction (derivedCompleteAt.{w} S).ι).rightAdjointLaxMonoidal

/-- The inclusion of the derived `S`-complete objects into `D(A)` is lax braided. -/
instance instLaxBraidedι : (derivedCompleteAt.{w} S).ι.LaxBraided :=
  (reflectorAdjunction (derivedCompleteAt.{w} S).ι).rightAdjointLaxBraided

end derivedCompleteAt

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
  rw [derivedCompleteAt.reflector_ε, (derivedCompleteAtTensor S).map_id, NatTrans.id_app,
    Category.id_comp,
    ← cancel_epi (((derivedTensorCompReflectorIso S).hom.app _).app X),
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom_assoc,
    ← Functor.map_comp, derivedTensorIsoCurriedTensor_leftUnitor]
  -- The unit of `D(A)` is `A` in degree `0` by definition (`DerivedCategory.tensorUnit_eq`).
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
  rw [derivedCompleteAt.reflector_ε, ((derivedCompleteAtTensor S).obj _).map_id, Category.id_comp,
    ← cancel_epi (((derivedTensorCompReflectorIso S).hom.app X).app _),
    derivedTensorCompReflectorIso_hom_comp_reflectorDerivedCompleteAtTensorIso_hom_assoc,
    ← Functor.map_comp, derivedTensorIsoCurriedTensor_rightUnitor]
  -- The unit of `D(A)` is `A` in degree `0` by definition (`DerivedCategory.tensorUnit_eq`).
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

namespace derivedCompleteAt

variable {S}

/-- The internal Hom of derived `S`-complete objects is `RHom_A(L, N)`. -/
@[simp]
theorem ihom_obj_obj (L N : (derivedCompleteAt.{w} S).FullSubcategory) :
    ((ihom L).obj N).obj = ((TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L.obj)).obj N.obj :=
  (rfl)

/-- The internal Hom of derived `S`-complete objects acts on morphisms by `RHom_A(L, f)`. -/
@[simp]
theorem ihom_map_hom (L : (derivedCompleteAt.{w} S).FullSubcategory)
    {M N : (derivedCompleteAt.{w} S).FullSubcategory} (f : M ⟶ N) :
    ((ihom L).map f).hom = ((TauCeti.derivedHom A (ModuleCat.{u} A)).obj (op L.obj)).map f.hom :=
  (rfl)

/-- Currying `L ⊗ M ⟶ N` in the closed category of derived `S`-complete objects is the adjunction
`TauCeti.completedDerivedTensorAtHomAdj` between `- ⊗̂ L` and `RHom_A(L, -)`, after the
identification `M ⊗̂ L ≅ M ⊗ L ≅ L ⊗ M`. -/
theorem curry_eq {L M N : (derivedCompleteAt.{w} S).FullSubcategory} (f : L ⊗ M ⟶ N) :
    MonoidalClosed.curry f = (completedDerivedTensorAtHomAdj S L.obj).homEquiv M N
      (((derivedCompleteAtTensorIsoCurriedTensor S).hom.app M).app L ≫ (β_ M L).hom ≫ f) := by
  rw [← MonoidalClosed.homEquiv_apply_eq]
  -- By definition of `instMonoidalClosed`, the adjunction of the internal Hom is
  -- `completedDerivedTensorAtHomAdj` transported along the isomorphism of left adjoints
  -- `M ⊗̂ L ≅ M ⊗ L ≅ L ⊗ M`.
  refine (Adjunction.homEquiv_ofNatIsoLeft_apply ..).trans (congrArg _ ?_)
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding L M]
  -- The components of a composite isomorphism of functors are the composites of the components.
  exact Category.assoc ..

/-- Precomposition with `f : L' ⟶ L` on internal Homs of derived `S`-complete objects is
`RHom_A(f, N)`. -/
@[simp]
theorem pre_app_hom {L L' : (derivedCompleteAt.{w} S).FullSubcategory} (f : L' ⟶ L)
    (N : (derivedCompleteAt.{w} S).FullSubcategory) :
    ((MonoidalClosed.pre f).app N).hom =
      ((TauCeti.derivedHom A (ModuleCat.{u} A)).map f.hom.op).app N.obj := by
  let M := (ihom L).obj N
  let e : L ⊗ M ⟶ N := MonoidalClosed.uncurry (𝟙 _)
  have he : MonoidalClosed.curry e = 𝟙 _ := MonoidalClosed.curry_uncurry _
  have h₁ : (MonoidalClosed.pre f).app N = MonoidalClosed.curry (f ▷ M ≫ e) := by
    rw [← MonoidalClosed.curry_pre_app, he, Category.id_comp]
  have h₂ : ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app M).app L' ≫ (β_ M L').hom ≫
      f ▷ M ≫ e = ((derivedCompleteAtTensor S).obj M).map f ≫
        ((derivedCompleteAtTensorIsoCurriedTensor S).hom.app M).app L ≫ (β_ M L).hom ≫ e := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, NatTrans.naturality_assoc,
      curriedTensor_obj_map]
  have h₃ (g : ((derivedCompleteAtTensor S).obj M).obj L ⟶ N) :
      (derivedCompletionAtUnit S).app (((derivedTensor (ModuleCat.{u} A)).obj M.obj).obj L'.obj) ≫
          (((derivedCompleteAtTensor S).obj M).map f ≫ g).hom =
        ((derivedTensor (ModuleCat.{u} A)).obj M.obj).map f.hom ≫ (derivedCompletionAtUnit S).app
          (((derivedTensor (ModuleCat.{u} A)).obj M.obj).obj L.obj) ≫ g.hom := by
    -- `derivedCompleteAtTensor` is a reflected bifunctor (`Functor.reflectedBifunctor`): by
    -- definition it acts on `f` by the derived completion of `M ⊗^L f`.
    have hf : (((derivedCompleteAtTensor S).obj M).map f).hom = (derivedCompletionAt S).map
        (((derivedTensor (ModuleCat.{u} A)).obj M.obj).map f.hom) := rfl
    rw [ObjectProperty.FullSubcategory.comp_hom, hf]
    -- In the same way, the source of `g.hom` is the derived completion of `M ⊗^L L`. This holds by
    -- definition, but not syntactically, so `rw` does not apply.
    exact derivedCompletionAtUnit_app_comp_map_assoc S _ g.hom
  have h₄ := congrArg InducedCategory.Hom.hom ((curry_eq e).symm.trans he)
  rw [completedDerivedTensorAtHomAdj_homEquiv] at h₄
  rw [h₁, curry_eq, completedDerivedTensorAtHomAdj_homEquiv, h₂, h₃,
    derivedTensorHomAdj_homEquiv_naturality_one, h₄, ObjectProperty.FullSubcategory.id_hom]
  -- This is the identity of `((ihom L).obj N).obj`, which is `RHom_A(L, N)` by definition
  -- (`ihom_obj_obj`), but not syntactically.
  exact Category.id_comp _

end derivedCompleteAt

/-- **The derived completion at `T` is a symmetric monoidal functor on derived `S`-complete
objects**, if every element of `T` divides an element of `S`, for instance if `T ≤ S`:
`L_T(M ⊗̂_S N) ≅ L_T M ⊗̂_T L_T N`. The comparison maps are those of the composite of the lax
monoidal inclusion into `D(A)` with the monoidal functor `L_T`
(`TauCeti.derivedCompletionAtBraidedOfLESaturation_toLaxMonoidal`). -/
@[instance_reducible]
def derivedCompletionAtBraidedOfLESaturation {S T : Submonoid A}
    (h : T ≤ S.saturation.toSubmonoid) :
    ((derivedCompleteAt.{w} S).ι ⋙ reflector (derivedCompleteAt.{w} T).ι).Braided :=
  have (M : DerivedCategory (ModuleCat.{u} A)) : IsIso ((reflector (derivedCompleteAt.{w} T).ι).map
      ((reflectorAdjunction (derivedCompleteAt.{w} S).ι).unit.app M)) :=
    (ObjectProperty.isLocal_iff_isIso_leftAdjoint_map (reflectorAdjunction _) _).1 fun N hN ↦
      isLocal_derivedCompletionAtUnit_app S M N (derivedCompleteAt_mono_of_le_saturation h N hN)
  (reflectorAdjunction (derivedCompleteAt.{w} S).ι).rightAdjointCompBraided _

/-- The lax monoidal structure underlying `derivedCompletionAtBraidedOfLESaturation` is that of the
composite of the inclusion into `D(A)` with `L_T`. -/
theorem derivedCompletionAtBraidedOfLESaturation_toLaxMonoidal {S T : Submonoid A}
    (h : T ≤ S.saturation.toSubmonoid) :
    (derivedCompletionAtBraidedOfLESaturation.{w} h).toLaxMonoidal =
      Functor.LaxMonoidal.comp (derivedCompleteAt.{w} S).ι
        (reflector (derivedCompleteAt.{w} T).ι) := by
  rw [derivedCompletionAtBraidedOfLESaturation, Adjunction.rightAdjointCompBraided_toMonoidal,
    Adjunction.rightAdjointCompMonoidal_toLaxMonoidal]

end TauCeti
