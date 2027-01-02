/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.RingTheory.Morita.Corner.Support
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.CategoryTheory.Adjunction.Restrict
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# The corner localization on finitely generated modules

Let `A` be a ring with an algebra structure over a commutative semiring `R`, and let `e` be
an idempotent in `A`. If `A` is Noetherian as an `R`-module, the functor `M ↦ eM` exhibits
finitely generated left `eAe`-modules as the Serre quotient of finitely generated left
`A`-modules by those killed by `e`. With labelled projective covers, these are precisely the
modules supported on the simple labels killed by `e`.

The point of the finiteness hypothesis is that coinduction `N ↦ Hom_{eAe}(eA, N)` stays
finitely generated. We restrict `IsIdempotentElem.cornerCoindAdjunction` along the two full
inclusions using `CategoryTheory.Adjunction.fullSubcategory`, then apply
`CategoryTheory.Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint`.

Both lifted functors are exposed so that their underlying maps can be applied directly to
elements of `eM` and `Hom_{eAe}(eA, N)`. Their composites with the inclusions reduce to the
ambient functors when matching the unit and counit formulas.

For the Artin algebra setting see Auslander, Platzeck and Todorov, *Homological theory of
idempotent ideals*, Trans. Amer. Math. Soc. 332 (1992), pp. 667–668 and Remark 2.2.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped Pointwise

universe v u w

namespace IsIdempotentElem

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

section Corner

variable (R : Type*) [CommSemiring R] [Algebra R A] [Module.Finite R A]

-- Give each exposed lift a public witness stated using `ModuleCat.isFG` of the composite.
-- This lets instance synthesis recognize the lift without unfolding the underlying modules.
include R in
/-- The corner of a finitely generated module is finitely generated over the corner ring. -/
theorem isFG_cornerFunctor_obj (M : FGModuleCat.{v} A) :
    ModuleCat.isFG he.Corner (((ModuleCat.isFG A).ι ⋙ he.cornerFunctor).obj M) :=
  he.finite_corner_smul_top (S := ℤ) (M := M.obj) R

/-- The corner functor `M ↦ eM` on finitely generated left modules. -/
@[expose, implicit_reducible]
def fgCornerFunctor : FGModuleCat.{v} A ⥤ FGModuleCat.{v} he.Corner :=
  (ModuleCat.isFG he.Corner).lift ((ModuleCat.isFG A).ι ⋙ he.cornerFunctor)
    (he.isFG_cornerFunctor_obj R)

@[simp]
theorem fgCornerFunctor_obj_obj (M : FGModuleCat.{v} A) :
    ((he.fgCornerFunctor R).obj M).obj = he.cornerFunctor.obj M.obj := (rfl)

@[simp]
theorem fgCornerFunctor_map_hom {M M' : FGModuleCat.{v} A} (f : M ⟶ M') :
    ((he.fgCornerFunctor R).map f).hom = he.cornerFunctor.map f.hom := (rfl)

instance : (he.fgCornerFunctor.{v} R).Additive :=
  inferInstanceAs (ObjectProperty.lift _ ((ModuleCat.isFG A).ι ⋙ he.cornerFunctor)
    (he.isFG_cornerFunctor_obj R)).Additive

/-- Taking the corner preserves finite colimits of finitely generated modules. -/
instance : PreservesFiniteColimits (he.fgCornerFunctor.{v} R) := by
  have : PreservesFiniteColimits (ModuleCat.isFG.{v} A).ι :=
    inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat A) (ModuleCat A)))
  exact ObjectProperty.preservesFiniteColimits_lift _ _ _

/-- Taking the corner preserves every finite limit that exists in finitely generated modules. -/
instance : PreservesFiniteLimits (he.fgCornerFunctor.{v} R) :=
  ObjectProperty.preservesFiniteLimits_lift _ _ _

/-- The kernel is the restriction of the kernel on all modules. -/
theorem kernel_fgCornerFunctor :
    (he.fgCornerFunctor.{v} R).kernel =
      he.cornerFunctor.kernel.inverseImage (forget₂ (FGModuleCat A) (ModuleCat A)) := by
  ext M
  let G := (ModuleCat.isFG.{v} he.Corner).ι
  exact ⟨G.map_isZero, IsZero.of_full_of_faithful_of_isZero G ((he.fgCornerFunctor R).obj M)⟩

/-- A finitely generated module belongs to the kernel precisely when `e` annihilates it. -/
@[simp high]
theorem kernel_fgCornerFunctor_iff (M : FGModuleCat.{v} A) :
    (he.fgCornerFunctor R).kernel M ↔ ∀ m : M, e • m = 0 := by
  rw [kernel_fgCornerFunctor]
  exact he.kernel_cornerFunctor_iff M.obj

/-- The kernel consists of modules supported on the simple labels annihilated by `e`. -/
theorem kernel_fgCornerFunctor_eq_supportedOn {I : Type w} (D : LabelledCovers.{u, v} A I) :
    (he.fgCornerFunctor R).kernel =
      (D.supportedOn {i | ∀ x : D.L i, e • x = 0}).inverseImage
        (forget₂ (FGModuleCat A) (ModuleCat A)) := by
  rw [kernel_fgCornerFunctor, he.kernel_cornerFunctor_eq_supportedOn D]

end Corner

section Coinduction

variable (R : Type*) [CommSemiring R] [Algebra R A] [IsNoetherian R A]

include R in
/-- Coinduction along the corner sends a finite `eAe`-module to a finite `A`-module. -/
theorem finite_smulTop_linearMap (N : Type v) [AddCommGroup N] [Module he.Corner N]
    [Module.Finite he.Corner N] :
    Module.Finite A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N) := by
  -- The centre is a ring even over a semiring. Abstract it to distinguish its pointwise
  -- action on Hom from the action obtained by restricting the A-module structure.
  obtain ⟨S, _, _, _⟩ : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra S A), IsNoetherian S A :=
    ⟨Subalgebra.center R A, inferInstance, inferInstance, isNoetherian_of_tower R inferInstance⟩
  let : Module S N := Module.compHom N (algebraMap S he.Corner)
  have : IsScalarTower S he.Corner N := .of_compHom S he.Corner N
  have : IsNoetherian S N := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' he.Corner N
    exact isNoetherian_of_surjective (f.restrictScalars S) (LinearMap.range_eq_top.mpr hf)
  have : Module.Finite he.Corner ↥(e • (⊤ : Submodule ℤ A)) := he.finite_corner_smul_top S
  -- Precomposition by right multiplication agrees with the pointwise central action.
  have : IsScalarTower S A (↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N) := by
    refine IsScalarTower.of_algebraMap_smul fun r f ↦ LinearMap.ext fun x ↦ ?_
    rw [he.smul_smulTop_linearMap_apply, LinearMap.smul_apply,
      ← algebraMap_smul he.Corner r (f x), ← map_smul]
    apply congrArg f
    apply Subtype.ext
    rw [he.coe_smulTopMulRight_apply, he.coe_algebraMap_corner_smul, smul_eq_mul, Algebra.commutes]
  exact .of_restrictScalars_finite S _ _

include R in
/-- Coinduction preserves finite generation when `A` is Noetherian over `R`. -/
theorem isFG_cornerCoindFunctor_obj (N : FGModuleCat.{max u v} he.Corner) :
    ModuleCat.isFG A (((ModuleCat.isFG he.Corner).ι ⋙ he.cornerCoindFunctor).obj N) :=
  he.finite_smulTop_linearMap R N.obj

/-- Coinduction `N ↦ Hom_{eAe}(eA, N)` on finitely generated left modules. -/
@[expose, implicit_reducible]
def fgCornerCoindFunctor : FGModuleCat.{max u v} he.Corner ⥤ FGModuleCat.{max u v} A :=
  (ModuleCat.isFG A).lift ((ModuleCat.isFG he.Corner).ι ⋙ he.cornerCoindFunctor)
    (he.isFG_cornerCoindFunctor_obj R)

@[simp]
theorem fgCornerCoindFunctor_obj_obj (N : FGModuleCat.{max u v} he.Corner) :
    ((he.fgCornerCoindFunctor R).obj N).obj = he.cornerCoindFunctor.obj N.obj := (rfl)

@[simp]
theorem fgCornerCoindFunctor_map_hom {N N' : FGModuleCat.{max u v} he.Corner} (g : N ⟶ N') :
    ((he.fgCornerCoindFunctor R).map g).hom = he.cornerCoindFunctor.map g.hom := (rfl)

instance : (he.fgCornerCoindFunctor.{v} R).Full :=
  inferInstanceAs (ObjectProperty.lift _ ((ModuleCat.isFG he.Corner).ι ⋙ he.cornerCoindFunctor)
    (he.isFG_cornerCoindFunctor_obj R)).Full

instance : (he.fgCornerCoindFunctor.{v} R).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ ((ModuleCat.isFG he.Corner).ι ⋙ he.cornerCoindFunctor)
    (he.isFG_cornerCoindFunctor_obj R)).Faithful

/-- The corner–coinduction adjunction restricted to finitely generated modules. -/
noncomputable def fgCornerCoindAdjunction :
    he.fgCornerFunctor R ⊣ he.fgCornerCoindFunctor.{v} R :=
  he.cornerCoindAdjunction.fullSubcategory (he.isFG_cornerFunctor_obj R)
    (he.isFG_cornerCoindFunctor_obj R)

/-- The unit is the action map on `eA`. -/
@[simp]
theorem fgCornerCoindAdjunction_unit_app_hom (M : FGModuleCat.{max u v} A) :
    ((he.fgCornerCoindAdjunction R).unit.app M).hom = he.cornerUnit.app M.obj :=
  (Adjunction.fullSubcategory_unit_app_hom he.cornerCoindAdjunction
    (he.isFG_cornerFunctor_obj R) (he.isFG_cornerCoindFunctor_obj R) M).trans
    (NatTrans.congr_app he.cornerCoindAdjunction_unit M.obj)

/-- The counit is evaluation at `e`. -/
@[simp]
theorem fgCornerCoindAdjunction_counit_app_hom (N : FGModuleCat.{max u v} he.Corner) :
    ((he.fgCornerCoindAdjunction R).counit.app N).hom = he.cornerCounitIso.hom.app N.obj :=
  (Adjunction.fullSubcategory_counit_app_hom he.cornerCoindAdjunction
    (he.isFG_cornerFunctor_obj R) (he.isFG_cornerCoindFunctor_obj R) N).trans
    (NatTrans.congr_app he.cornerCoindAdjunction_counit N.obj)

instance : (he.fgCornerFunctor.{max u v} R).IsLeftAdjoint :=
  (he.fgCornerCoindAdjunction R).isLeftAdjoint

instance : (he.fgCornerCoindFunctor.{v} R).IsRightAdjoint :=
  (he.fgCornerCoindAdjunction R).isRightAdjoint

/-- Taking the corner realizes the Serre quotient by finitely generated modules killed by `e`. -/
instance isLocalization_fgCornerFunctor :
    letI : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
    letI := he.isNoetherianRing_corner
    (he.fgCornerFunctor.{max u v} R).IsLocalization (he.fgCornerFunctor R).kernel.isoModSerre := by
  have : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
  have := he.isNoetherianRing_corner
  exact Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint (he.fgCornerCoindAdjunction R)

/-- Localization at the Serre class supported on the labels killed by `e`. -/
theorem isLocalization_fgCornerFunctor_supportedOn {I : Type w}
    (D : LabelledCovers.{u, max u v} A I) :
    letI : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
    (he.fgCornerFunctor R).IsLocalization
      ((D.supportedOn {i | ∀ x : D.L i, e • x = 0}).inverseImage
        (forget₂ (FGModuleCat A) (ModuleCat A))).isoModSerre := by
  have : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
  have := he.isNoetherianRing_corner
  have h : ((D.supportedOn {i | ∀ x : D.L i, e • x = 0}).inverseImage
      (forget₂ (FGModuleCat A) (ModuleCat A))).isoModSerre =
      (he.fgCornerFunctor R).kernel.isoModSerre := by
    congr 1
    exact (he.kernel_fgCornerFunctor_eq_supportedOn R D).symm
  rw [h]
  exact he.isLocalization_fgCornerFunctor R

end Coinduction

end IsIdempotentElem
