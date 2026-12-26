/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
public import TauCeti.RingTheory.AdicCompletion.Regular.Kernel
public import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Invertible
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Localization.Bousfield
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Linear

/-!
# Derived completion of a module with regular scalar action

For `x` acting regularly on `M`, ordinary completion represents the derived
completion of `M[0]`. Both the kernel and the cokernel of the ordinary
completion map have invertible `x` action, so they disappear under derived
completion. This works without separatedness or finite generation.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w u

namespace TauCeti

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {x : R}

private theorem leftOrthogonal_single_of_bijective_smul
    (h : Function.Bijective fun a : M ↦ x • a) :
    (derivedComplete (Ideal.span {x})).leftOrthogonal
      ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) := by
  rw [← derivedCompleteAt_powers, leftOrthogonal_derivedCompleteAt_powers_iff,
    ← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_smul]
  have : IsIso (x • 𝟙 (ModuleCat.of R M)) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  infer_instance

/-- A module map with uniquely `x`-divisible kernel and cokernel becomes invertible
after derived completion along `(x)`. -/
theorem isIso_derivedCompletion_map_single_of_bijective_smul (g : M →ₗ[R] N)
    (hk : Function.Bijective fun a : LinearMap.ker g ↦ x • a)
    (hc : Function.Bijective fun a : N ⧸ LinearMap.range g ↦ x • a) :
    IsIso ((derivedCompletion (Ideal.span {x}) (Submodule.fg_span_singleton x)).map
      ((singleFunctor (ModuleCat.{u} R) 0).map (ModuleCat.ofHom g))) := by
  let P := derivedComplete (Ideal.span {x})
  let D := derivedCompletion (Ideal.span {x}) (Submodule.fg_span_singleton x)
  let F := singleFunctor (ModuleCat.{u} R) 0
  let S := ModuleCat.shortComplexOfCompEqZero (LinearMap.ker g).subtype g.rangeRestrict
    (by ext a; exact a.property)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun a ↦ by
      change g.rangeRestrict a = 0 ↔ ∃ b : LinearMap.ker g, b.val = a
      rw [Subtype.ext_iff]
      exact LinearMap.exact_subtype_ker_map g a)
    Subtype.val_injective g.surjective_rangeRestrict
  let T := ModuleCat.shortComplexOfCompEqZero (LinearMap.range g).subtype
    (LinearMap.range g).mkQ (by ext; simp)
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (LinearMap.exact_subtype_mkQ _) Subtype.val_injective (Submodule.mkQ_surjective _)
  have h₁ : IsIso (D.map (F.map S.g)) :=
    (ObjectProperty.isLocal_iff_isIso_comp_ι_map (derivedCompletionAdjunction _ _) _).mp
      ((P.leftOrthogonal_obj₁_iff_isLocal hS.singleTriangle_distinguished).mp
        (leftOrthogonal_single_of_bijective_smul hk))
  have h₂ : IsIso (D.map (F.map T.f)) :=
    (ObjectProperty.isLocal_iff_isIso_comp_ι_map (derivedCompletionAdjunction _ _) _).mp
      ((P.leftOrthogonal_obj₃_iff_isLocal hT.singleTriangle_distinguished).mp
        (leftOrthogonal_single_of_bijective_smul hc))
  change IsIso (D.map (F.map (S.g ≫ T.f)))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

open AdicCompletion

theorem isIso_derivedCompletion_map_single_of (h : IsSMulRegular M x) :
    IsIso ((derivedCompletion (Ideal.span {x}) (Submodule.fg_span_singleton x)).map
      ((singleFunctor (ModuleCat.{u} R) 0).map (ModuleCat.ofHom (of (Ideal.span {x}) M)))) :=
  isIso_derivedCompletion_map_single_of_bijective_smul _
    h.bijective_smul_ker_adicCompletionOf h.bijective_smul_quotient_range_adicCompletionOf

private theorem isIso_unit_single_completion (x : R) (M : Type u) [AddCommGroup M] [Module R M] :
    IsIso ((derivedCompletionUnit (Ideal.span {x}) (Submodule.fg_span_singleton x)).app
      ((singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (AdicCompletion (Ideal.span {x}) M)))) := by
  have : IsAdicComplete (Ideal.span {x}) (ModuleCat.of R (AdicCompletion (Ideal.span {x}) M)) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton x)
  exact (isIso_derivedCompletionUnit_app_iff _ _ _).mpr
    derivedComplete_singleFunctor_of_isAdicComplete

/-- Derived completion of a module with regular scalar action, in degree zero. -/
def derivedCompletionSingleIso (h : IsSMulRegular M x) :
    (derivedCompletion (Ideal.span {x}) (Submodule.fg_span_singleton x)).obj
      ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) ≅
    (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (AdicCompletion (Ideal.span {x}) M)) :=
  have := isIso_derivedCompletion_map_single_of h
  have := isIso_unit_single_completion x M
  asIso ((derivedCompletion (Ideal.span {x}) (Submodule.fg_span_singleton x)).map
    ((singleFunctor (ModuleCat.{u} R) 0).map (ModuleCat.ofHom (of (Ideal.span {x}) M)))) ≪≫
    (asIso ((derivedCompletionUnit (Ideal.span {x}) (Submodule.fg_span_singleton x)).app _)).symm

@[reassoc]
theorem derivedCompletionUnit_comp_derivedCompletionSingleIso_hom (h : IsSMulRegular M x) :
    (derivedCompletionUnit (Ideal.span {x}) (Submodule.fg_span_singleton x)).app _ ≫
      (derivedCompletionSingleIso h).hom =
    (singleFunctor (ModuleCat.{u} R) 0).map (ModuleCat.ofHom (of (Ideal.span {x}) M)) := by
  have := isIso_unit_single_completion x M
  simp only [derivedCompletionSingleIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
  rw [← Category.assoc, ← NatTrans.naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rfl

end TauCeti
