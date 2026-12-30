/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Local factors of finite-dimensional unitary representations

For a single action operator the spectral theorem supplies a common list of eigenvalues
for the character and the reciprocal characteristic polynomial. This lets us pass from
determinant Euler products to sums of characters while keeping the local roots on the
unit circle.
-/

public section

namespace ContRepresentation

variable {G V : Type*} [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The character is the sum of the same unit-modulus eigenvalues that factor the
polynomial `det(1 - z • π g)`, with multiplicities. -/
theorem exists_character_eq_sum_and_det_eq_prod (π : ContRepresentation ℂ G V)
    (hπ : Continuous π) (hu : π.IsUnitary)
    (g : G) :
    ∃ α : Fin (Module.finrank ℂ V) → ℂ, (∀ j, ‖α j‖ = 1) ∧
      π.character hπ g = ∑ j, α j ∧
      ∀ z : ℂ, LinearMap.det (1 - z • (π g : V →ₗ[ℂ] V)) = ∏ j, (1 - α j * z) := by
  let T := (π g : V →ₗ[ℂ] V)
  have hT : IsStarNormal T := by
    let := FiniteDimensional.completeSpace ℂ V
    have h : star T * T = 1 := by
      unfold T
      rw [← ContinuousLinearMap.toLinearMap_star, ContinuousLinearMap.star_eq_adjoint]
      exact congrArg ContinuousLinearMap.toLinearMap (hu.adjoint_comp_self g)
    have hT : T ∈ unitary _ := ⟨h, mul_eq_one_comm.mp h⟩
    exact isStarNormal_of_mem_unitary hT
  obtain ⟨b, α, hb⟩ := T.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (Fintype.card_fin _)
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal α := by
    ext i j
    by_cases h : i = j <;> simp [LinearMap.toMatrix_apply, hb, h]
  refine ⟨α, fun j ↦ ?_, ?_, fun z ↦ ?_⟩
  · have hn : ‖T (b j)‖ = ‖b j‖ := hu.norm_map g _
    simpa only [hb, norm_smul, b.orthonormal.1 j, mul_one] using hn
  · rw [character_apply, LinearMap.trace_eq_matrix_trace ℂ b.toBasis, hmat,
      Matrix.trace_diagonal]
  · rw [← LinearMap.det_toMatrix b.toBasis, map_sub, map_smul, LinearMap.toMatrix_one, hmat]
    have hd : (1 : Matrix _ _ ℂ) - z • Matrix.diagonal α =
        Matrix.diagonal (fun j ↦ 1 - α j * z) := by
      ext i j
      by_cases h : i = j <;> simp [h, mul_comm]
    rw [hd, Matrix.det_diagonal]

end ContRepresentation
