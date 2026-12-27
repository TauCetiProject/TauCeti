/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalars.Monoidal
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletedBaseChange.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Monoidal

/-!
# Completed base change is a symmetric monoidal functor

Let `f : A →+* B` be a homomorphism of commutative rings and `S ⊆ A`, `T ⊆ B` multiplicative
subsets. The completed base change `M ↦ L_T(M ⊗ᴸ_A B)` from derived `S`-complete to derived
`T`-complete objects is a composite of the inclusion into `D(A)`, which is only lax monoidal, and of
symmetric monoidal functors. So it is lax monoidal. This file shows that it is a braided monoidal
functor for the completed tensor products if `T` is contained in the image of `S`: then
`L_T(- ⊗ᴸ_A B)` inverts the units `M ⟶ L_S M`, and with them the comparisons of the inclusion.

## Main results

* `TauCeti.completedBaseChangeAtLaxBraided`, `TauCeti.completedBaseChangeAtBraided`: completed base
  change is lax braided, and braided if `T` is contained in the image of `S`. Both structures have
  the same comparison maps (`TauCeti.completedBaseChangeAtBraided_toLaxMonoidal`).
* `TauCeti.completedBaseChangeAt_ε`: its unit comparison is the isomorphism
  `L_T(L_S A ⊗ᴸ_A B) ≅ L_T B`.
* `TauCeti.isMonoidal_reflectorCompCompletedBaseChangeAtIso_hom`,
  `TauCeti.isMonoidal_completedBaseChangeAtId_hom`,
  `TauCeti.isMonoidal_completedBaseChangeAtComp_hom`: the comparisons of completed base change with
  the base change of a completion, for the identity and for composites are monoidal.

## References

* B. Day, *A reflection theorem for closed categories*, J. Pure Appl. Algebra 2 (1972), 1–11.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Paragraph
  B.1, for the completed tensor product of Habiro-complete objects.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory MonoidalCategory

universe w w' w'' u

namespace TauCeti

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [HasDerivedCategory.{w''} (ModuleCat.{u} C)]

/-- Completed base change is lax braided, as the composite of the lax braided inclusion of the
derived `S`-complete objects with two braided functors. -/
instance completedBaseChangeAtLaxBraided (f : A →+* B) (S : Submonoid A) (T : Submonoid B) :
    (completedBaseChangeAt.{w, w'} f S T).LaxBraided :=
  inferInstanceAs ((derivedCompleteAt.{w} S).ι ⋙
    derivedExtendScalars f ⋙ reflector (derivedCompleteAt.{w'} T).ι).LaxBraided

section

variable (f : A →+* B) {S : Submonoid A} {T : Submonoid B} (h : T ≤ S.map f)

/-- **Completed base change is a braided monoidal functor** for the completed tensor products, if
`T` is contained in the image of `S`. Its comparison maps are those of
`TauCeti.completedBaseChangeAtLaxBraided`. -/
@[expose, instance_reducible]
def completedBaseChangeAtBraided : (completedBaseChangeAt.{w, w'} f S T).Braided :=
  have (M : DerivedCategory (ModuleCat.{u} A)) :
      IsIso ((derivedExtendScalars f ⋙ reflector (derivedCompleteAt.{w'} T).ι).map
        ((reflectorAdjunction (derivedCompleteAt.{w} S).ι).unit.app M)) :=
    reflectorCompCompletedBaseChangeAtIso_hom_app.{w, w'} f h M ▸ inferInstance
  (reflectorAdjunction (derivedCompleteAt S).ι).rightAdjointCompBraided
    (derivedExtendScalars f ⋙ reflector (derivedCompleteAt T).ι)

/-- The lax monoidal structure underlying `completedBaseChangeAtBraided` is that of
`completedBaseChangeAtLaxBraided`. -/
theorem completedBaseChangeAtBraided_toLaxMonoidal :
    (completedBaseChangeAtBraided.{w, w'} f h).toLaxMonoidal =
      (completedBaseChangeAtLaxBraided.{w, w'} f S T).toLaxMonoidal :=
  (rfl)

/-- The identification of the completion of `M ⊗ᴸ_A B` with the completed base change of the
completion of `M` is monoidal. -/
instance isMonoidal_reflectorCompCompletedBaseChangeAtIso_hom :
    NatTrans.IsMonoidal (reflectorCompCompletedBaseChangeAtIso.{w, w'} f h).hom := by
  have : (reflectorCompCompletedBaseChangeAtIso.{w, w'} f h).hom =
      (Functor.leftUnitor _).inv ≫ Functor.whiskerRight
        (reflectorAdjunction (derivedCompleteAt.{w} S).ι).unit
        (derivedExtendScalars f ⋙ reflector (derivedCompleteAt.{w'} T).ι) ≫
        (Functor.associator _ _ _).hom := by
    ext M
    simp
  rw [this]
  have := NatTrans.IsMonoidal.whiskerRight (reflectorAdjunction (derivedCompleteAt.{w} S).ι).unit
    (G₁ := derivedExtendScalars f ⋙ reflector (derivedCompleteAt.{w'} T).ι)
  exact NatTrans.IsMonoidal.comp _ _

/-- For equal ring homomorphisms, the resulting equality of completed base changes is monoidal. -/
theorem isMonoidal_eqToHom_completedBaseChangeAt {f f' : A →+* B} (e : f = f') (S : Submonoid A)
    (T : Submonoid B) :
    NatTrans.IsMonoidal (eqToHom congr(completedBaseChangeAt.{w, w'} $e S T)) := by
  subst e
  exact NatTrans.IsMonoidal.id

/-- The unit comparison of completed base change is the inverse of the isomorphism
`completedBaseChangeAtReflectorSelfIso` from the completed base change of `L_S A` to `L_T B`. -/
theorem completedBaseChangeAt_ε :
    Functor.LaxMonoidal.ε (completedBaseChangeAt.{w, w'} f S T) =
      (completedBaseChangeAtReflectorSelfIso.{w, w'} f h).inv := by
  have h' := NatTrans.IsMonoidal.unit
    (τ := (reflectorCompCompletedBaseChangeAtIso.{w, w'} f h).hom)
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, derivedCompleteAt.reflector_ε,
    derivedCompleteAt.reflector_ε, reflectorCompCompletedBaseChangeAtIso_hom_app,
    derivedExtendScalars_ε, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h'
  rw [← Iso.comp_hom_eq_id, ← h']
  refine (Category.assoc _ _ _).trans
    (congr(_ ≫ $(map_unit_comp_completedBaseChangeAtReflectorSelfIso_hom.{w, w'} f h)).trans ?_)
  rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  -- The unit object is `L_T B` by definition (`derivedCompleteAt.tensorUnit_eq`).
  rfl

end

/-- The isomorphism of completed base change along the identity with the identity functor is
monoidal. -/
instance isMonoidal_completedBaseChangeAtId_hom (S : Submonoid A) :
    NatTrans.IsMonoidal (completedBaseChangeAtId.{w} S).hom := by
  let γ := Functor.whiskerRight (derivedExtendScalarsId A).hom
    (reflector (derivedCompleteAt.{w} S).ι) ≫ (Functor.leftUnitor _).hom
  have hγ : NatTrans.IsMonoidal γ := NatTrans.IsMonoidal.comp _ _
  have : (completedBaseChangeAtId.{w} S).hom =
      Functor.whiskerLeft (derivedCompleteAt S).ι γ ≫
        (reflectorAdjunction (derivedCompleteAt S).ι).counit := by
    ext M
    simp [γ]
  rw [this]
  exact NatTrans.IsMonoidal.comp _ _

/-- The isomorphism of completed base change along a composite with the composite of the completed
base changes is monoidal. -/
instance isMonoidal_completedBaseChangeAtComp_hom (f : A →+* B) (g : B →+* C) (S : Submonoid A)
    {T : Submonoid B} {W : Submonoid C} (h : W ≤ T.map g) :
    NatTrans.IsMonoidal (completedBaseChangeAtComp.{w, w', w''} f g S h).hom := by
  -- `completedBaseChangeAtComp` rebrackets a composite of functors definitionally. The lax monoidal
  -- structures of the two bracketings are only equal up to associators, which we insert here.
  let K := completedBaseChangeAt.{w', w''} g T W
  let γ : derivedExtendScalars.{u, w, w''} (g.comp f) ⋙ reflector (derivedCompleteAt W).ι ⟶
      (derivedExtendScalars.{u, w, w'} f ⋙ reflector (derivedCompleteAt T).ι) ⋙ K :=
    Functor.whiskerRight (derivedExtendScalarsComp.{w, w', w''} f g).hom
        (reflector (derivedCompleteAt W).ι) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (derivedExtendScalars f)
        (reflectorCompCompletedBaseChangeAtIso g h).hom ≫
      (Functor.associator _ _ K).inv
  have hγ : NatTrans.IsMonoidal γ := by
    have h₁ := NatTrans.IsMonoidal.comp
      (Functor.whiskerLeft (derivedExtendScalars.{u, w, w'} f)
        (reflectorCompCompletedBaseChangeAtIso.{w', w''} g h).hom)
      (Functor.associator _ _ K).inv
    have h₂ := NatTrans.IsMonoidal.comp
      (Functor.associator (derivedExtendScalars.{u, w, w'} f) (derivedExtendScalars.{u, w', w''} g)
        (reflector (derivedCompleteAt W).ι)).hom
      (Functor.whiskerLeft (derivedExtendScalars.{u, w, w'} f)
        (reflectorCompCompletedBaseChangeAtIso.{w', w''} g h).hom ≫ (Functor.associator _ _ K).inv)
    exact NatTrans.IsMonoidal.comp _ _
  have : (completedBaseChangeAtComp.{w, w', w''} f g S h).hom =
      Functor.whiskerLeft (derivedCompleteAt S).ι γ ≫ (Functor.associator _ _ K).inv := by
    ext M
    simp [γ, K]
  rw [this]
  exact NatTrans.IsMonoidal.comp _ _

end TauCeti
