/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.RegularSingle
public import TauCeti.RingTheory.AdicCompletion.TorsionQuotient

/-!
# The derived completion comparison for scalar torsion quotients

The unit map into ordinary completion induces a map on quotients by
`t`-torsion. The target is derived complete, so this map factors uniquely
through derived completion. For completion along a regular action of `x`,
the resulting morphism is represented by the ordinary comparison in degree
zero. This is the comparison on degree-zero representatives in the warning
following BMS1 Lemma 6.19.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Submodule

universe w u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {I : Ideal R} {x : R} (t : R)

lemma IsSMulRegular.quotient_torsionBy (h : IsSMulRegular M x) :
    IsSMulRegular (M ⧸ torsionBy R M t) x := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro a ha
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mem_torsionBy_iff, smul_comm] at ha
  rw [Submodule.Quotient.mk_eq_zero, mem_torsionBy_iff]
  exact h (ha.trans (smul_zero x).symm)

namespace TauCeti

lemma IsDerivedComplete.quotient_torsionBy (h : IsDerivedComplete I M) :
    IsDerivedComplete I (M ⧸ torsionBy R M t) := by
  have hk : IsDerivedComplete I (torsionBy R M t) := h.ker h (DistribSMul.toLinearMap R M t)
  exact (hk.quotient_range h (torsionBy R M t).subtype).of_linearEquiv
    (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype _))

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] (M) (hI : I.FG)

/-- Quotienting the completion unit by scalar torsion. -/
def completionOfModTorsion (I : Ideal R) :
    (M ⧸ torsionBy R M t) →ₗ[R]
      AdicCompletion I M ⧸ torsionBy R (AdicCompletion I M) t :=
  (torsionBy R M t).mapQ _ (AdicCompletion.of I M) fun a ha ↦ by
    rw [mem_comap, mem_torsionBy_iff, ← map_smul, (mem_torsionBy_iff _ _).mp ha, map_zero]

include hI in
private theorem complete_target :
    derivedComplete I ((singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R (AdicCompletion I M ⧸ torsionBy R (AdicCompletion I M) t))) := by
  have : IsAdicComplete I (AdicCompletion I M) := AdicCompletion.isAdicComplete hI
  exact derivedComplete_singleFunctor_iff.mpr
    (IsDerivedComplete.quotient_torsionBy t
      (IsDerivedComplete.of_isAdicComplete (I := I) (M := AdicCompletion I M)))

/-- The unique extension of the quotient map through the derived completion unit. -/
def derivedTorsionComparison :
    (derivedCompletion I hI).obj
      ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (M ⧸ torsionBy R M t))) ⟶
    (singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R (AdicCompletion I M ⧸ torsionBy R (AdicCompletion I M) t)) :=
  ((derivedComplete.bijective_derivedCompletionUnit_app_comp hI _ (complete_target M t hI)).2
    ((singleFunctor (ModuleCat.{u} R) 0).map
      (ModuleCat.ofHom (completionOfModTorsion M t I)))).choose

@[reassoc]
theorem derivedCompletionUnit_comp_derivedTorsionComparison :
    (derivedCompletionUnit I hI).app _ ≫ derivedTorsionComparison M t hI =
      (singleFunctor (ModuleCat.{u} R) 0).map
        (ModuleCat.ofHom (completionOfModTorsion M t I)) :=
  ((derivedComplete.bijective_derivedCompletionUnit_app_comp hI _ (complete_target M t hI)).2
    ((singleFunctor (ModuleCat.{u} R) 0).map
      (ModuleCat.ofHom (completionOfModTorsion M t I)))).choose_spec

variable {M}

theorem derivedTorsionComparison_eq (h : IsSMulRegular M x) :
    derivedTorsionComparison (I := Ideal.span {x}) M t (Submodule.fg_span_singleton x) =
      (derivedCompletionSingleIso (h.quotient_torsionBy t)).hom ≫
        (singleFunctor (ModuleCat.{u} R) 0).map (ModuleCat.ofHom
          (AdicCompletion.torsionQuotientComparison (Ideal.span {x}) M t)) := by
  apply (derivedComplete.bijective_derivedCompletionUnit_app_comp _ _
    (complete_target (I := Ideal.span {x}) M t (Submodule.fg_span_singleton x))).1
  dsimp only
  rw [derivedCompletionUnit_comp_derivedTorsionComparison (I := Ideal.span {x}) M t
    (Submodule.fg_span_singleton x),
    derivedCompletionUnit_comp_derivedCompletionSingleIso_hom_assoc (h.quotient_torsionBy t),
    ← Functor.map_comp]
  congr 1
  ext a
  exact (AdicCompletion.torsionQuotientComparison_of_mkQ (Ideal.span {x}) M t a).symm

theorem isIso_derivedTorsionComparison_iff (h : IsSMulRegular M x) :
    IsIso (derivedTorsionComparison (I := Ideal.span {x}) M t (Submodule.fg_span_singleton x)) ↔
      Function.Bijective (AdicCompletion.torsionQuotientComparison (Ideal.span {x}) M t) := by
  rw [derivedTorsionComparison_eq t h, isIso_comp_left_iff, isIso_iff_of_reflects_iso,
    ConcreteCategory.isIso_iff_bijective]
  rfl

end TauCeti
