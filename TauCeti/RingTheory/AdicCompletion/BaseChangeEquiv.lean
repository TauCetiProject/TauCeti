/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.BaseChangeMap
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Completed scalar extension and completion of the source

Let `J` be the extension of a finitely generated ideal `I`. Completing
the source module before extending scalars has no effect on the final
`J`-adic completion. The equivalence is linear over the completed
coefficient ring. It applies in particular to any module exhibited as
a scalar extension by `IsBaseChange`.
-/

public noncomputable section

open scoped TensorProduct

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S} (h : I.map (algebraMap R S) = J) (hI : I.FG)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Remove the completion inside the completed tensor product. -/
@[expose] def baseChangeOfEquiv :
    AdicCompletion J (S ⊗[R] AdicCompletion I M) ≃ₗ[AdicCompletion J S]
      AdicCompletion J (S ⊗[R] M) :=
  (LinearEquiv.ofBijective _ (map_baseChange_of_bijective h hI M)).symm

theorem baseChangeOfEquiv_symm_apply (x : AdicCompletion J (S ⊗[R] M)) :
    (baseChangeOfEquiv h hI M).symm x = map J ((of I M).baseChange S) x := rfl

@[simp] theorem baseChangeOfEquiv_symm_of (s : S) (x : M) :
    (baseChangeOfEquiv h hI M).symm (of J _ (s ⊗ₜ[R] x)) = of J _ (s ⊗ₜ[R] of I M x) := by
  rw [baseChangeOfEquiv_symm_apply, map_of, LinearMap.baseChange_tmul]

@[simp] theorem baseChangeOfEquiv_of (s : S) (x : M) :
    baseChangeOfEquiv h hI M (of J _ (s ⊗ₜ[R] of I M x)) = of J _ (s ⊗ₜ[R] x) :=
  (baseChangeOfEquiv h hI M).eq_symm_apply.mp
    (baseChangeOfEquiv_symm_of h hI M s x).symm

variable {M} {N : Type*} [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)

/-- A base change isomorphism on modules induces one on completed scalar extensions. -/
@[expose] def completedBaseChangeEquiv :
    AdicCompletion J (S ⊗[R] AdicCompletion I M) ≃ₗ[AdicCompletion J S]
      AdicCompletion J N :=
  (baseChangeOfEquiv h hI M).trans (congr J hf.equiv)

@[simp] theorem completedBaseChangeEquiv_of (s : S) (x : M) :
    completedBaseChangeEquiv h hI hf (of J _ (s ⊗ₜ[R] of I M x)) =
      of J N (s • f x) := by
  rw [completedBaseChangeEquiv, LinearEquiv.trans_apply, baseChangeOfEquiv_of,
    congr_apply, map_of, LinearEquiv.coe_toLinearMap, hf.equiv_tmul]

theorem completedBaseChangeEquiv_symm_of (s : S) (x : M) :
    (completedBaseChangeEquiv h hI hf).symm (of J N (s • f x)) =
      of J _ (s ⊗ₜ[R] of I M x) :=
  (completedBaseChangeEquiv h hI hf).symm_apply_eq.mpr
    (completedBaseChangeEquiv_of h hI hf s x).symm

end AdicCompletion
