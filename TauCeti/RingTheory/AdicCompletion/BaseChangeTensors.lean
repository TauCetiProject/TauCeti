/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.BaseChangeEquiv

/-!
# Evaluating completed scalar extension on tensors

When a base change map has been extended to the completed modules, its
extension computes the canonical base change equivalence on tensors
involving arbitrary completed elements. Maps from the completed tensor
product to separated modules are already determined on the original
module.
-/

public noncomputable section

open scoped TensorProduct

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S} (h : I.map (algebraMap R S) = J) (hI : I.FG)
  {M : Type*} [AddCommGroup M] [Module R M]

include h hI in
/-- The original module suffices to test equality on completed scalar extensions. -/
theorem completedBaseChange_ext {P : Type*} [AddCommGroup P] [Module S P] [IsHausdorff J P]
    {a b : AdicCompletion J (S ⊗[R] AdicCompletion I M) →ₗ[S] P}
    (hab : ∀ x : M, a (of J _ ((1 : S) ⊗ₜ[R] of I M x)) =
      b (of J _ ((1 : S) ⊗ₜ[R] of I M x))) :
    a = b := by
  have hJ : J.FG := h ▸ hI.map _
  apply injective_comp_of_map_surjective (bijective_map_of hJ).2
  apply injective_comp_of_map_surjective (map_baseChange_of_bijective h hI M).2
  let := Module.compHom P (algebraMap R S)
  let : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  apply (LinearMap.liftBaseChangeEquiv S).symm.injective
  apply LinearMap.ext
  intro x
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
    LinearMap.baseChange_tmul]
  exact hab x

variable {N : Type*} [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)

/-- Formula on a pure tensor whose second component is an arbitrary completed element. -/
theorem completedBaseChangeEquiv_tmul
    (g : AdicCompletion I M →ₗ[R] AdicCompletion J N)
    (hg : ∀ x, g (of I M x) = of J N (f x)) (s : S) (z : AdicCompletion I M) :
    completedBaseChangeEquiv h hI hf (of J _ (s ⊗ₜ[R] z)) = s • g z := by
  have : IsHausdorff I (AdicCompletion J N) := by
    rw [← IsHausdorff.map_algebraMap_iff (S := S), h]
    infer_instance
  let e := (completedBaseChangeEquiv h hI hf).toLinearMap.restrictScalars S
  let l := (e ∘ₗ of J _).restrictScalars R ∘ₗ TensorProduct.mk R S (AdicCompletion I M) s
  have he : l = s • g := by
    apply injective_comp_of_map_surjective (bijective_map_of hI).2
    apply LinearMap.ext
    intro x
    change completedBaseChangeEquiv h hI hf (of J _ (s ⊗ₜ[R] of I M x)) = s • g (of I M x)
    rw [completedBaseChangeEquiv_of, hg, map_smul]
  exact LinearMap.congr_fun he z

end AdicCompletion
