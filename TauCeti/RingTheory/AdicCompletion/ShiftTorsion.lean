/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.AdicCompletion.AEval
public import TauCeti.RingTheory.AdicCompletion.ShiftKernel

/-!
# Polynomial torsion created by adic completion

Let the variable `t` act on a countably generated free `R`-module by
the backward shift minus `x`. If `x` is regular and belongs to a proper
ideal `I`, then `t` is regular before completion along `I R[t]`, while
after completion its kernel is a copy of the completed ring.
-/

public section

noncomputable section

open Polynomial Module Finsupp

namespace AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (I : Ideal R) (f : Module.End R M)

lemma isSMulRegular_X_aeval_iff :
    IsSMulRegular (AEval' f) (X : R[X]) ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    apply (AEval'.of f).injective
    apply h
    dsimp only
    rw [AEval'.X_smul_of, AEval'.X_smul_of, hab]
  · intro h a b hab
    dsimp only at hab
    apply (AEval'.of f).symm.injective
    apply h
    rw [← AEval'.of_symm_X_smul, ← AEval'.of_symm_X_smul, hab]

lemma isSMulRegular_X_completion_aeval_iff :
    IsSMulRegular (AdicCompletion (I.map (algebraMap R R[X])) (AEval' f)) (X : R[X]) ↔
      Function.Injective (map I f) := by
  constructor
  · intro h a b hab
    apply (aevalEquiv I f).injective
    apply h
    dsimp only
    rw [← aevalEquiv_map, ← aevalEquiv_map, hab]
  · intro h a b hab
    dsimp only at hab
    obtain ⟨a, rfl⟩ := (aevalEquiv I f).surjective a
    obtain ⟨b, rfl⟩ := (aevalEquiv I f).surjective b
    rw [← aevalEquiv_map, ← aevalEquiv_map] at hab
    exact congrArg _ (h ((aevalEquiv I f).injective hab))

/-- The variable torsion after completion is the kernel of the completed endomorphism. -/
def kerEquivTorsionByX :
    LinearMap.ker (map I f) ≃ₗ[R] Submodule.torsionBy R[X]
      (AdicCompletion (I.map (algebraMap R R[X])) (AEval' f)) X := by
  refine (aevalEquiv I f).ofSubmodules (LinearMap.ker (map I f) |>.restrictScalars R)
    ((Submodule.torsionBy R[X] _ X).restrictScalars R) ?_
  ext y
  obtain ⟨a, rfl⟩ := (aevalEquiv I f).surjective y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Submodule.restrictScalars_mem, Submodule.mem_torsionBy_iff,
    ← aevalEquiv_map, LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]

variable {I} {x : R}

/-- The torsion introduced by completion, expressed over the original coefficient ring. -/
def shiftTorsionEquiv (hx : x ∈ I) :
    Submodule.torsionBy R[X]
      (AdicCompletion (I.map (algebraMap R R[X])) (AEval' (shiftSub x))) X ≃ₗ[R]
        AdicCompletion I R :=
  (kerEquivTorsionByX I (shiftSub x)).symm.trans
    ((shiftSubKernelEquiv hx).restrictScalars R)

theorem shiftSub_completion_counterexample (hx : IsLeftRegular x) (hi : x ∈ I) (hI : I ≠ ⊤) :
    IsSMulRegular (AEval' (shiftSub x)) (X : R[X]) ∧
      ¬ IsSMulRegular (AdicCompletion (I.map (algebraMap R R[X])) (AEval' (shiftSub x)))
        (X : R[X]) := by
  rw [isSMulRegular_X_aeval_iff, isSMulRegular_X_completion_aeval_iff]
  exact ⟨shiftSub_injective x hx, not_injective_map_shiftSub hi hI⟩

end AdicCompletion
