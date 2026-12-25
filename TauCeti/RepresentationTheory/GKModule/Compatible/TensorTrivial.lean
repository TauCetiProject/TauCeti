/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Compatible.Constructions
public import TauCeti.RepresentationTheory.GKModule.TensorTrivial

/-!
# Compatibility on the tensor product with a trivial factor

In a representation factored into the archimedean and finite parts, the
differential of the compact action on the tensor product can be tested on
the archimedean factor alone, provided the second factor is nonzero.
Tensoring with a fixed nonzero vector in this factor gives the injective
morphism needed for the converse.
-/

public section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.GKModule

variable {k L : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing L]
  [LieAlgebra k L] [Module ℝ L] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {Ad : Representation k K L} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule L V] [LieModule k L V] {M : GKModule Ad V}
  {ι : GroupLieAlgebra I K →ₗ[ℝ] L} {U : Type*} [AddCommGroup U] [Module k U]

local notation "T" => TrivialLieModule k L U

/-- Compatibility passes to tensor products with arbitrary trivial factors. -/
theorem IsCompatible.tensorTrivial (h : M.IsCompatible ι) (U : Type*)
    [AddCommGroup U] [Module k U] : (M.tensorTrivial U).IsCompatible ι := by
  apply IsCompatible.of_span_eq_top (TensorProduct.span_tmul_eq_top k V _)
  · rintro f _ ⟨v, u, rfl⟩
    simp only [tensorTrivial_ρ_apply_tmul]
    exact h.contMDiff (f.comp ((TensorProduct.mk k V _).flip u)) v
  · rintro f _ ⟨v, u, rfl⟩ X
    rw [show (fun g ↦ f ((M.tensorTrivial U).ρ g (v ⊗ₜ[k] u))) = fun g ↦
      f (M.ρ g v ⊗ₜ[k] u) from funext fun g ↦ congrArg f (tensorTrivial_ρ_apply_tmul M g v u)]
    rw [TensorProduct.LieModule.lie_tmul_of_isTrivial_right]
    exact h.mfderiv_apply (f.comp ((TensorProduct.mk k V _).flip u)) v X

/-- A nonzero trivial tensor factor also reflects compatibility. -/
theorem isCompatible_tensorTrivial_iff [Nontrivial U] :
    (M.tensorTrivial U).IsCompatible ι ↔ M.IsCompatible ι := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.tensorTrivial U⟩
  have : Nontrivial T := (TrivialLieModule.equiv k L U).toEquiv.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : T)
  exact h.of_injective (Hom.tmulRight M u) (Hom.tmulRight_injective M hu)

end TauCeti.GKModule
