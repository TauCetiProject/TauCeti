/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Localization
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Localization
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Derived completion and restriction of scalars

Let `f : A → B` be a homomorphism of commutative rings, `S` a multiplicative subset of `A` and
`T = f(S)` its image in `B`. Restriction of scalars `D(B) ⥤ D(A)` preserves and detects derived
completeness: an object `M` of `D(B)` is derived complete at `T` if and only if its restriction to
`D(A)` is derived complete at `S` (`TauCeti.derivedCompleteAt_restrictScalars_iff`). No flatness of
`B` over `A` is needed. Indeed `S⁻¹A` is flat over `A`, so its derived base change to `B` is the
module `B ⊗_A S⁻¹A = T⁻¹B` in degree zero (`TauCeti.derivedExtendScalarsSingleLocalizationIso`), and
`RHom_B(T⁻¹B, M) = RHom_A(S⁻¹A, M)` by the derived adjunction between extension and restriction of
scalars.

Restriction of scalars also commutes with derived completion
(`TauCeti.restrictScalarsCompDerivedCompletionAtIso`), compatibly with the units
(`TauCeti.derivedCompletionAtUnit_comp_restrictScalarsCompDerivedCompletionAtIso_hom_app`). The
fibre of the unit `M ⟶ derivedCompletionAt T M` is represented by a complex of `T⁻¹B`-modules, on
which every element of `S` acts bijectively, so this unit restricts to a map with the universal
property of the derived completion at `S`.

## Main definitions

* `TauCeti.derivedExtendScalarsSingleLocalizationIso`: the derived base change of `S⁻¹A` is `T⁻¹B`.
* `TauCeti.restrictScalarsCompDerivedCompletionAtIso`: restriction of scalars commutes with derived
  completion.

## Main results

* `TauCeti.derivedCompleteAt_restrictScalars_iff`: derived completeness can be tested after
  restriction of scalars.
* `TauCeti.derivedCompleteAt.bijective_restrictScalars_map_derivedCompletionAtUnit_app_comp`: the
  restriction of the unit of the derived completion at `T` has the universal property of the
  derived completion at `S`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Paragraph
  B.1, for the Habiro completion, the case of interest.
* [Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/091N), for derived
  completion along an ideal.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {S : Submonoid A}
  {T : Submonoid B} (h : S.map f = T)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- The derived extension of scalars of the localization `S⁻¹A` along `f : A → B` is the
localization of `B` at the image `T` of `S`, in degree zero, since `S⁻¹A` is flat over `A`. -/
def derivedExtendScalarsSingleLocalizationIso :
    (derivedExtendScalars.{u, w, w'} f).obj
        ((singleFunctor (ModuleCat.{u} A) 0).obj (.of A (Localization S))) ≅
      (singleFunctor (ModuleCat.{u} B) 0).obj (.of B (Localization T)) :=
  derivedExtendScalarsSingleIso f _ ≪≫
    (singleFunctor (ModuleCat.{u} B) 0).mapIso (ModuleCat.extendScalarsObjLocalizationIso f h)

/-- `derivedExtendScalarsSingleLocalizationIso` is the comparison
`derivedExtendScalarsSingleIso` of derived and ordinary extension of scalars on the flat module
`S⁻¹A`, followed by the isomorphism `B ⊗_A S⁻¹A ≅ T⁻¹B` in degree zero. -/
theorem derivedExtendScalarsSingleLocalizationIso_hom :
    (derivedExtendScalarsSingleLocalizationIso.{w, w'} f h).hom =
      (derivedExtendScalarsSingleIso f (.of A (Localization S))).hom ≫
        (singleFunctor (ModuleCat.{u} B) 0).map
          (ModuleCat.extendScalarsObjLocalizationIso f h).hom := by
  simp [derivedExtendScalarsSingleLocalizationIso]

include h in
/-- **Derived completeness can be tested after restriction of scalars.** Let `T` be the image of
`S` under `f : A → B`. An object of `D(B)` is derived complete at `T` if and only if its
restriction to `D(A)` is derived complete at `S`. -/
theorem derivedCompleteAt_restrictScalars_iff (M : DerivedCategory (ModuleCat.{u} B)) :
    derivedCompleteAt S ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj M) ↔
      derivedCompleteAt T M := by
  rw [derivedCompleteAt_iff_forall_shift, derivedCompleteAt_iff_forall_shift]
  refine forall_congr' fun n ↦ ?_
  -- `Hom_A(S⁻¹A, M⟦n⟧) = Hom_B(T⁻¹B, M⟦n⟧)`, by the derived adjunction.
  rw [← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  exact ((((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.commShiftIso n).app
    M).symm.homToEquiv.trans <| ((derivedExtendScalarsAdj f).homEquiv _ _).symm.trans
      (derivedExtendScalarsSingleLocalizationIso f h).homFromEquiv).subsingleton_congr

include h in
/-- For a complex `K` of `B`-modules, the restriction of `Hom_B(T⁻¹B, K)` to `D(A)` has no nonzero
map to a derived `S`-complete object: every element of `S` acts bijectively on its terms. -/
private theorem leftOrthogonal_restrictScalars_ihom (K : CochainComplex (ModuleCat.{u} B) ℤ) :
    (derivedCompleteAt.{w} S).leftOrthogonal
      ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj (Q.obj
        (((ihom (ModuleCat.of B (Localization T))).mapHomologicalComplex _).obj K))) := by
  refine (ObjectProperty.prop_iff_of_iso _
    ((ModuleCat.restrictScalars.{u} f).mapDerivedCategoryFactors.app _)).2 fun N φ hN ↦ ?_
  refine hN.hom_eq_zero_of_bijective_smul (fun n s hs ↦ ?_) φ
  -- An element `s` of `S` acts on the restriction of a `B`-module as `f s`.
  exact bijective_smul_ihom_localization T (K.X n) (h ▸ Submonoid.mem_map_of_mem f hs)

include h in
/-- **The unit of the derived completion restricts to a completion.** Let `T` be the image of `S`
under `f : A → B`. For an object `M` of `D(B)`, every map from the restriction of `M` to a derived
`S`-complete object of `D(A)` factors uniquely through the restriction of the unit
`M ⟶ derivedCompletionAt T M`. -/
theorem derivedCompleteAt.bijective_restrictScalars_map_derivedCompletionAtUnit_app_comp
    (M : DerivedCategory (ModuleCat.{u} B)) {N : DerivedCategory (ModuleCat.{u} A)}
    (hN : derivedCompleteAt S N) :
    Function.Bijective fun g : (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj
        ((derivedCompletionAt T).obj M) ⟶ N ↦
      (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map
        ((derivedCompletionAtUnit T).app M) ≫ g := by
  let R := (ModuleCat.restrictScalars.{u} f).mapDerivedCategory
  let P := (derivedCompleteAt.{w} S).leftOrthogonal
  let J := ((kInjectiveReplacement (ModuleCat.{u} B)).obj M).as
  -- The cone of the restricted unit is a shift of the restriction of `Hom_B(T⁻¹B, J)`.
  have hT := R.map_distinguished _ (Pretriangulated.rot_of_distTriang _
    (mappingCone_triangle_distinguished (localizationEvalComplex T J)))
  have hinr : P.trW (R.map (Q.map (CochainComplex.mappingCone.inr
      (localizationEvalComplex T J)))) :=
    ObjectProperty.trW.mk P hT <| P.prop_of_iso ((R.commShiftIso (1 : ℤ)).app _).symm
      (P.le_shift (1 : ℤ) _ (leftOrthogonal_restrictScalars_ihom f h J))
  -- The unit is this restricted map up to the isomorphism `M ≅ Q.obj J`.
  let e : M ≅ Q.obj J :=
    asIso (inv ((kInjectiveReplacementAdjunction (ModuleCat.{u} B)).counit.app M) ≫
      (quotientCompQhIso (ModuleCat.{u} B)).hom.app J)
  have hfac : R.map ((derivedCompletionAtUnit T).app M) = R.map e.hom ≫ R.map (Q.map
      (CochainComplex.mappingCone.inr (localizationEvalComplex T J))) :=
    (congrArg R.map ((derivedCompletionAtUnit_app T M).trans (Category.assoc _ _ _).symm)).trans
      (R.map_comp _ _)
  have hunit : P.trW (R.map ((derivedCompletionAtUnit T).app M)) := by
    rw [hfac]
    exact (P.trW.cancel_left_of_respectsIso _ _).2 hinr
  have hN' : P.trW.isLocal N := by
    rw [ObjectProperty.isLocal_trW]
    exact fun X g hX ↦ hX g hN
  exact hN' _ hunit

/-- The derived completion at `S` inverts the restriction of the unit of the derived completion at
`T`. -/
private theorem isIso_derivedCompletionAt_map_restrictScalars_map_unit (h : S.map f = T)
    (M : DerivedCategory (ModuleCat.{u} B)) :
    IsIso ((derivedCompletionAt.{w} S).map ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map
      ((derivedCompletionAtUnit.{w'} T).app M))) := by
  have : IsIso ((reflector (derivedCompleteAt.{w} S).ι).map
      ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map
        ((derivedCompletionAtUnit.{w'} T).app M))) := by
    rw [← ObjectProperty.isLocal_iff_isIso_map (reflectorAdjunction (derivedCompleteAt.{w} S).ι)]
    rintro _ ⟨N, rfl⟩
    exact N.property.bijective_restrictScalars_map_derivedCompletionAtUnit_app_comp f h M
  rw [Functor.comp_map]
  infer_instance

/-- **Restriction of scalars commutes with derived completion.** Let `T` be the image of `S` under
`f : A → B`. For `M` in `D(B)`, the derived completion at `S` of the restriction of `M` to `D(A)`
is the restriction of the derived completion of `M` at `T`, naturally in `M`. -/
def restrictScalarsCompDerivedCompletionAtIso :
    (ModuleCat.restrictScalars.{u} f).mapDerivedCategory ⋙ derivedCompletionAt.{w} S ≅
      derivedCompletionAt.{w'} T ⋙ (ModuleCat.restrictScalars.{u} f).mapDerivedCategory :=
  let R := (ModuleCat.restrictScalars.{u} f).mapDerivedCategory
  -- Complete the restricted unit; its target is already complete.
  let α : R ⋙ derivedCompletionAt S ⟶ (derivedCompletionAt T ⋙ R) ⋙ derivedCompletionAt S :=
    Functor.whiskerRight (Functor.whiskerRight (derivedCompletionAtUnit T) R)
      (derivedCompletionAt S)
  let β : derivedCompletionAt T ⋙ R ⟶ (derivedCompletionAt T ⋙ R) ⋙ derivedCompletionAt S :=
    Functor.whiskerLeft (derivedCompletionAt T ⋙ R) (derivedCompletionAtUnit S)
  haveI : ∀ M, IsIso (α.app M) := fun M ↦
    isIso_derivedCompletionAt_map_restrictScalars_map_unit f h M
  haveI : ∀ M, IsIso (β.app M) := fun M ↦ (isIso_derivedCompletionAtUnit_app_iff S _).2
    ((derivedCompleteAt_restrictScalars_iff f h _).2
      (derivedCompleteAt_derivedCompletionAt_obj T M))
  haveI := NatIso.isIso_of_isIso_app α
  haveI := NatIso.isIso_of_isIso_app β
  asIso α ≪≫ (asIso β).symm

/-- The isomorphism between the derived completion of a restriction of scalars and the restriction
of the derived completion is compatible with the units. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_comp_restrictScalarsCompDerivedCompletionAtIso_hom_app
    (M : DerivedCategory (ModuleCat.{u} B)) :
    (derivedCompletionAtUnit S).app
        ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj M) ≫
      (restrictScalarsCompDerivedCompletionAtIso f h).hom.app M =
        (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map
          ((derivedCompletionAtUnit T).app M) := by
  let R := (ModuleCat.restrictScalars.{u} f).mapDerivedCategory
  have : IsIso ((derivedCompletionAtUnit S).app (R.obj ((derivedCompletionAt T).obj M))) :=
    (isIso_derivedCompletionAtUnit_app_iff S _).2 ((derivedCompleteAt_restrictScalars_iff f h _).2
      (derivedCompleteAt_derivedCompletionAt_obj T M))
  -- By naturality of the unit at `S`, completing the restricted unit and then inverting the unit at
  -- `S` of its target gives back the restricted unit.
  have hnat := (derivedCompletionAtUnit S).naturality (R.map ((derivedCompletionAtUnit T).app M))
  rw [Functor.id_map] at hnat
  have hiso : (restrictScalarsCompDerivedCompletionAtIso f h).hom.app M =
      (derivedCompletionAt S).map (R.map ((derivedCompletionAtUnit T).app M)) ≫
        inv ((derivedCompletionAtUnit S).app (R.obj ((derivedCompletionAt T).obj M))) := by
    simp [restrictScalarsCompDerivedCompletionAtIso, R]
  rw [hiso]
  exact (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2 hnat.symm)

/-- The inverse of the isomorphism between the derived completion of a restriction of scalars and
the restriction of the derived completion is compatible with the units. -/
@[reassoc (attr := simp)]
theorem map_derivedCompletionAtUnit_comp_restrictScalarsCompDerivedCompletionAtIso_inv_app
    (M : DerivedCategory (ModuleCat.{u} B)) :
    (ModuleCat.restrictScalars.{u} f).mapDerivedCategory.map ((derivedCompletionAtUnit T).app M) ≫
      (restrictScalarsCompDerivedCompletionAtIso f h).inv.app M =
        (derivedCompletionAtUnit S).app
          ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj M) := by
  rw [← derivedCompletionAtUnit_comp_restrictScalarsCompDerivedCompletionAtIso_hom_app f h M]
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (Iso.hom_inv_id_app _ M)).trans (Category.comp_id _))

end TauCeti
