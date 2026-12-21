/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Morita
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic

/-!
# Modules over the category of finitely generated projective modules

The one-object category of the opposite ring has finitely generated projectives equivalent
to the finitely generated projective left modules of the ring. The completion equivalence
then identifies left modules with contravariant additive functors on those projectives.

For an algebra over a commutative ring `R`, the comparison of finitely generated projectives is
`R`-linear. Together with the `R`-linear Morita theorem for preadditive categories
(`TauCeti.ModCat.exists_linear_equivalence_iff_exists_linear_projEquivalence`), applied to the
one-object categories of the opposite rings, this shows that two `R`-algebras are Morita
equivalent exactly when their categories of finitely generated projective left modules are
`R`-linearly equivalent
(`TauCeti.exists_linear_finiteProjectiveModules_equivalence_iff_isMoritaEquivalent`). The last step
uses that two `R`-algebras are Morita equivalent exactly when the module categories of their
one-object categories are `R`-linearly equivalent
(`TauCeti.isMoritaEquivalent_iff_exists_linear_modCatEquivalence`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12 and §3, p. 18.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §18A, pp. 480–482: Morita equivalence (Definition (18.4)), and finite generation and
  projectivity of modules are preserved by equivalences of module categories. Lam uses right
  modules; here the modules are left modules.
-/

public section

open CategoryTheory

namespace TauCeti

universe w u

variable (A : Type u) [Ring A]

/-- The one-object module equivalence restricts to the finitely generated projectives. -/
noncomputable def finiteProjectiveModulesEquivProj :
    (finiteProjectiveModules A).FullSubcategory ≌
      (ModCat.proj (SingleObj Aᵐᵒᵖ)).FullSubcategory :=
  (moduleCatEquivModCat A).congrFullSubcategory <| by
    ext M
    rw [ObjectProperty.prop_inverseImage_iff, ModCat.proj_iff,
      ModuleCat.projective_moduleCatEquivModCat_functor_obj_iff,
      ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff, finiteProjectiveModules_iff]
    exact (and_congr (IsProjective.iff_projective (R := A) M).symm Iff.rfl).trans and_comm

/-- On objects the projective comparison is the one-object module equivalence. -/
@[simp]
theorem finiteProjectiveModulesEquivProj_functor_obj_obj
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesEquivProj A).functor.obj P).obj =
      (moduleCatEquivModCat A).functor.obj P.obj :=
  (rfl)

/-- On morphisms the projective comparison acts by the one-object module equivalence. -/
@[simp]
theorem finiteProjectiveModulesEquivProj_functor_map_hom
    {P Q : (finiteProjectiveModules A).FullSubcategory} (f : P ⟶ Q) :
    ((finiteProjectiveModulesEquivProj A).functor.map f).hom =
      eqToHom (finiteProjectiveModulesEquivProj_functor_obj_obj A P) ≫
        (moduleCatEquivModCat A).functor.map f.hom ≫
          eqToHom (finiteProjectiveModulesEquivProj_functor_obj_obj A Q).symm := by
  have h : (finiteProjectiveModulesEquivProj A).functor ⋙ (ModCat.proj (SingleObj Aᵐᵒᵖ)).ι =
      (finiteProjectiveModules A).ι ⋙ (moduleCatEquivModCat A).functor := by
    rw [finiteProjectiveModulesEquivProj, Equivalence.congrFullSubcategory_functor,
      ObjectProperty.lift_comp_ι]
  simpa only [Functor.comp_map, ObjectProperty.ι_map] using
    ObjectProperty.map_hom_of_comp_ι_eq h f
      (finiteProjectiveModulesEquivProj_functor_obj_obj A P)
      (finiteProjectiveModulesEquivProj_functor_obj_obj A Q)

/-- The comparison of finitely generated projectives preserves addition of morphisms. -/
instance : (finiteProjectiveModulesEquivProj A).functor.Additive := by
  unfold finiteProjectiveModulesEquivProj
  infer_instance

open scoped TauCeti.ModCat ModuleCat.Algebra in
/-- For an algebra `A` over a commutative ring `R`, the comparison of finitely generated
projectives is `R`-linear, for the action of `R` on `A`-modules through `algebraMap R A` and the
action on modules over `SingleObj Aᵐᵒᵖ` through the source. -/
instance finiteProjectiveModulesEquivProj_functor_linear (R : Type*) [CommRing R] [Algebra R A] :
    (finiteProjectiveModulesEquivProj A).functor.Linear R where
  -- `congrFullSubcategory` acts on underlying morphisms as the functor of
  -- `moduleCatEquivModCat A`, by definition.
  map_smul f r := ObjectProperty.hom_ext _ ((moduleCatEquivModCat A).functor.map_smul r f.hom)

/-- Contravariant additive functors on the finitely generated projective left modules of a
ring `A` are equivalent to left `A`-modules in any module-value universe. -/
noncomputable def modCatFiniteProjectiveModulesEquiv :
    ModCat.{w} (finiteProjectiveModules A).FullSubcategory ≌ ModuleCat.{w} A :=
  let e := finiteProjectiveModulesEquivProj A
  haveI : e.op.functor.Additive := by
    rw [Equivalence.op_functor]
    infer_instance
  (e.op.additiveCongrLeft (E := AddCommGrpCat.{w})).trans
    ((ModCat.modCatProjEquiv (SingleObj Aᵐᵒᵖ)).trans (moduleCatEquivModCat A).symm)

/-- The forward functor restricts along Yoneda in the one-object model and recovers the
left module from that restriction. -/
@[simp]
theorem modCatFiniteProjectiveModulesEquiv_functor_obj
    (F : ModCat.{w} (finiteProjectiveModules A).FullSubcategory) :
    (modCatFiniteProjectiveModulesEquiv A).functor.obj F =
      (moduleCatEquivModCat A).inverse.obj
        ((Functor.additiveWhiskeringLeft
          (ModCat.projYoneda (SingleObj Aᵐᵒᵖ) ⋙ (finiteProjectiveModulesEquivProj A).inverse).op
          AddCommGrpCat.{w}).obj F) := by
  simp only [modCatFiniteProjectiveModulesEquiv, Equivalence.trans_functor,
    ModCat.modCatProjEquiv_functor]
  -- Both restrictions wrap the same composite: taking opposites commutes definitionally with
  -- composition, and the inverse of the opposite equivalence is the opposite inverse functor.
  rfl

/-- The inverse extends a left module along Yoneda in the one-object model and pulls back
that extension to the finitely generated projective left modules. -/
@[simp]
theorem modCatFiniteProjectiveModulesEquiv_inverse_obj_obj (M : ModuleCat.{w} A) :
    ((modCatFiniteProjectiveModulesEquiv A).inverse.obj M).obj =
      (finiteProjectiveModulesEquivProj A).functor.op ⋙
        ((ModCat.modCatProjEquiv (SingleObj Aᵐᵒᵖ)).inverse.obj
          ((moduleCatEquivModCat A).functor.obj M)).obj :=
  (rfl)

open scoped TauCeti.ModCat ModuleCat.Algebra in
/-- Two algebras are Morita equivalent exactly when the module categories of their one-object
categories are `R`-linearly equivalent. -/
theorem isMoritaEquivalent_iff_exists_linear_modCatEquivalence (R : Type*) [CommRing R]
    (B : Type u) [Ring B] [Algebra R A] [Algebra R B] :
    IsMoritaEquivalent R A B ↔
      ∃ e : ModCat.{u} (SingleObj Aᵐᵒᵖ) ≌ ModCat.{u} (SingleObj Bᵐᵒᵖ), e.functor.Linear R := by
  rw [← (moduleCatEquivModCat A).exists_linear_congr R (moduleCatEquivModCat B)]
  exact ⟨fun ⟨⟨m⟩⟩ ↦ ⟨m.eqv, m.linear⟩, fun ⟨e, _⟩ ↦ ⟨⟨⟨e, inferInstance⟩⟩⟩⟩

open scoped TauCeti.ModCat ModuleCat.Algebra in
/-- **Morita equivalence through finitely generated projective modules.** Two algebras `A` and `B`
over a commutative ring `R` are Morita equivalent exactly when their categories of finitely
generated projective left modules are `R`-linearly equivalent. -/
theorem exists_linear_finiteProjectiveModules_equivalence_iff_isMoritaEquivalent (R : Type*)
    [CommRing R] (B : Type u) [Ring B] [Algebra R A] [Algebra R B] :
    (∃ e : (finiteProjectiveModules A).FullSubcategory ≌
        (finiteProjectiveModules B).FullSubcategory, e.functor.Linear R) ↔
      IsMoritaEquivalent R A B := by
  rw [(finiteProjectiveModulesEquivProj A).exists_linear_congr R
      (finiteProjectiveModulesEquivProj B),
    ← ModCat.exists_linear_equivalence_iff_exists_linear_projEquivalence,
    isMoritaEquivalent_iff_exists_linear_modCatEquivalence]

end TauCeti
