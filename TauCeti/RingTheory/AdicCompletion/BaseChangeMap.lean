/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CompleteTest
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Extending a map bijective on adic completions

Extending scalars from `R` to `S` takes maps bijective on `I`-adic
completions to maps bijective on `IS`-adic completions, provided the
extended ideal is finitely generated. This uses the tensor product
universal property, without flatness or finite presentation of `S`.
-/

public noncomputable section

open scoped TensorProduct

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S} (h : I.map (algebraMap R S) = J)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {f : M →ₗ[R] N} (hf : Function.Bijective (map I f))

include h hf in
theorem bijective_comp_baseChange (Z : Type*) [AddCommGroup Z] [Module S Z]
    [IsAdicComplete J Z] :
    Function.Bijective (fun g : S ⊗[R] N →ₗ[S] Z ↦ g ∘ₗ f.baseChange S) := by
  let := Module.compHom Z (algebraMap R S)
  let : IsScalarTower R S Z := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsAdicComplete I Z := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := S), h]
    infer_instance
  let e := LinearMap.liftBaseChangeEquiv (R := R) (M := N) (N := Z) S
  let d := LinearMap.liftBaseChangeEquiv (R := R) (M := M) (N := Z) S
  have he : (fun g : S ⊗[R] N →ₗ[S] Z ↦ g ∘ₗ f.baseChange S) =
      d ∘ (fun g : N →ₗ[R] Z ↦ g ∘ₗ f) ∘ e.symm := by
    funext g
    change g ∘ₗ f.baseChange S = ((e.symm g).comp f).liftBaseChange S
    rw [LinearMap.liftBaseChange_comp]
    exact congrArg (fun l ↦ l ∘ₗ f.baseChange S) (e.apply_symm_apply g).symm
  rw [he]
  exact d.bijective.comp ((bijective_comp_of_map_bijective hf).comp e.symm.bijective)

include h hf in
/-- Scalar extension preserves equivalences on completion at extended ideals. -/
theorem map_baseChange_bijective (hJ : J.FG) :
    Function.Bijective (map J (f.baseChange S)) := by
  let := isAdicComplete (M := S ⊗[R] M) hJ
  let := isAdicComplete (M := S ⊗[R] N) hJ
  exact map_bijective_of_complete_tests hJ (f.baseChange S)
    ((bijective_comp_baseChange h hf (AdicCompletion J (S ⊗[R] M))).2 (of J _))
    (bijective_comp_baseChange h hf (AdicCompletion J (S ⊗[R] N))).1

include h in
/-- Completing a module first gives the same completed scalar extension. -/
theorem map_baseChange_of_bijective (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Bijective (map J ((of I M).baseChange S)) :=
  map_baseChange_bijective h (bijective_map_of hI) (h ▸ hI.map _)

end AdicCompletion
