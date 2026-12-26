/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.CompletedScalars
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Completing a finite scalar extension

Suppose that the base change of an `R`-module `M` to a Huber ring `A` is a finite module `N`
with its natural topology. If `A` has a noetherian ring of definition, the separated completion
of `N` is the base change of `M` directly to the completed ring. This uses
`PairOfDefinition.completionTensorLinearEquiv` and cancellation of the intermediate base change.
In particular, for an uncompleted rational localization `A` one can compute sections with
coefficients in `M` by completing the localized module.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, Lemma 2.3(iii) and the passage from (**) to (*) on p. 527.
-/

public section

open TensorProduct UniformSpace

namespace TauCeti.Huber.PairOfDefinition

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [UniformContinuousConstSMul R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N] [Module.Finite A N] [UniformSpace N] [IsUniformAddGroup N]
  [IsModuleTopology A N] [UniformContinuousConstSMul A N]
  [TopologicalSpace (Completion A ⊗[R] M)]
  [IsModuleTopology (Completion A) (Completion A ⊗[R] M)]
  (P : PairOfDefinition A) [IsNoetherianRing P.ringOfDefinition]
  {g : M →ₗ[R] N} (hg : IsBaseChange A g)

/-- When `g` exhibits `N` as a finite scalar extension of `M`, completing `N` amounts to
extending scalars on `M` to the completed ring, with the natural module topology. -/
noncomputable def completedBaseChangeEquiv :
    letI := P.completionModule (M := N)
    Completion A ⊗[R] M ≃L[Completion A] Completion N := by
  letI := P.completionModule (M := N)
  have := P.isModuleTopology_completionModule (M := N)
  exact ((AlgebraTensorModule.cancelBaseChange R A (Completion A) (Completion A) M).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl (Completion A) (Completion A)) hg.equiv ≪≫ₗ
    P.completionTensorLinearEquiv).toContinuousLinearEquivOfIsModuleTopology

/-- On elementary tensors the comparison is the completed action on the image of `g`. -/
@[simp]
theorem completedBaseChangeEquiv_tmul (a : Completion A) (m : M) :
    letI := P.completionModule (M := N)
    P.completedBaseChangeEquiv hg (a ⊗ₜ[R] m) = a • (g m : Completion N) := by
  let := P.completionModule (M := N)
  simp only [completedBaseChangeEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, IsBaseChange.equiv_tmul, one_smul,
    completionTensorLinearEquiv_apply, smul_coe_eq_ofTensorProduct P]

/-- The inverse comparison sends an original generator to its scalar extension. -/
@[simp]
theorem completedBaseChangeEquiv_symm_coe (m : M) :
    letI := P.completionModule (M := N)
    (P.completedBaseChangeEquiv hg).symm (g m : Completion N) = 1 ⊗ₜ[R] m := by
  let := P.completionModule (M := N)
  rw [ContinuousLinearEquiv.symm_apply_eq, completedBaseChangeEquiv_tmul, one_smul]

/-- A scalar multiple before completion gives the corresponding pure tensor.
This form lets one rewrite on the original module without installing the action on its
completion, for instance when the uniformity is supplied by a localization topology. -/
theorem completedBaseChangeEquiv_symm_coe_smul (a : A) (m : M) :
    letI := P.completionModule (M := N)
    (P.completedBaseChangeEquiv hg).symm (↑(a • g m) : Completion N) =
      (a : Completion A) ⊗ₜ[R] m := by
  let := P.completionModule (M := N)
  rw [ContinuousLinearEquiv.symm_apply_eq, completedBaseChangeEquiv_tmul, P.coe_smul_completion,
    Completion.coe_smul]

end TauCeti.Huber.PairOfDefinition
