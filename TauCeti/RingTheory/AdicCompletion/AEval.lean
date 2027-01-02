/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.RingTheory.AdicCompletion.Extended
public import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Completion of a module with an endomorphism

If the polynomial variable acts by an endomorphism `f`, it acts on the
completion along the extended ideal by the completion of `f`.
-/

public section

noncomputable section

open Polynomial Module

namespace AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (I : Ideal R) (f : Module.End R M)

/-- Regard a completed module as the completion of its polynomial module. -/
def aevalEquiv :
    AdicCompletion I M ≃ₗ[R] AdicCompletion (I.map (algebraMap R R[X])) (AEval' f) :=
  ((congr I (AEval'.of f)).restrictScalars R).trans
    (mapAlgebraMapLinearEquiv I R[X] (AEval' f))

lemma aevalEquiv_of (m : M) :
    aevalEquiv I f (of I M m) =
      of (I.map (algebraMap R R[X])) _ (AEval'.of f m) := by
  simp only [aevalEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    congr_apply, map_of, mapAlgebraMapLinearEquiv_of]
  rfl

lemma aevalEquiv_map (a : AdicCompletion I M) :
    aevalEquiv I f (map I f a) = (X : R[X]) • aevalEquiv I f a := by
  let g := (X : R[X]) • (LinearMap.id : Module.End R[X] (AEval' f))
  have h : (AEval'.of f).toLinearMap ∘ₗ f = g.restrictScalars R ∘ₗ (AEval'.of f).toLinearMap :=
    LinearMap.ext fun m ↦ (AEval'.X_smul_of f m).symm
  simp only [aevalEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    congr_apply, map_comp_apply, h]
  rw [← map_comp_apply, mapAlgebraMapLinearEquiv_map_restrictScalars]
  have hg := map_comp_map_eq_smul_id (I.map (algebraMap R R[X]))
    (f := LinearMap.id) (g := g) (r := X) (by rfl)
  rw [map_id] at hg
  exact LinearMap.congr_fun hg _

end AdicCompletion
