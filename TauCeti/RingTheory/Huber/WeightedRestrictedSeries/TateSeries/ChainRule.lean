/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete

/-!
# The chain rule for restricted power series

A continuous `A`-algebra homomorphism `φ : A⟨T₁, …, T_M⟩ →ₐ[A] A⟨T₁, …, T_N⟩` substitutes the
series `φ(Tₗ)` for the variables. This file proves that the formal partial derivatives obey the
chain rule for such substitutions, and deduces the multiplicativity of the Jacobian.

## Main results

* `TauCeti.Huber.tateSeries.pderiv_algHom_apply`: the chain rule
  `∂ⱼ(φ f) = ∑ₗ φ(∂ₗ f) * ∂ⱼ(φ Tₗ)`.
* `TauCeti.Huber.tateSeries.jacobianMatrix_algHom_comp` and
  `TauCeti.Huber.tateSeries.jacobian_algHom_comp`: its matrix and determinant forms.
* `TauCeti.Huber.tateSeries.apply_jacobian_symm_mul_jacobian`: the Jacobians of a continuous
  automorphism and of its inverse cancel.
-/

public section

namespace TauCeti.Huber

variable {N : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

variable [T0Space A] {M : ℕ} {ι : Type*} {φ : tateSeries M A →ₐ[A] tateSeries N A}

/-- **Chain rule** for a continuous `A`-algebra homomorphism
`φ : A⟨T₁, …, T_M⟩ →ₐ[A] A⟨T₁, …, T_N⟩`. -/
theorem tateSeries.pderiv_algHom_apply (hφ : Continuous φ) (j : Fin N) (f : tateSeries M A) :
    tateSeries.pderiv j (φ f) =
      ∑ l, φ (tateSeries.pderiv l f) * tateSeries.pderiv j (φ (tateSeries.X M A l)) := by
  have hDM := tateSeries.continuous_pderiv (N := M) (A := A)
  have hDN := tateSeries.continuous_pderiv (N := N) (A := A)
  refine (dense_weightedPolynomials isWeightFamily_one_weight).induction
    (P := fun f ↦ tateSeries.pderiv j (φ f) =
      ∑ l, φ (tateSeries.pderiv l f) * tateSeries.pderiv j (φ (tateSeries.X M A l)))
    ?_ (isClosed_eq ((hDN j).comp hφ)
      (continuous_finsetSum _ fun l _ ↦ (hφ.comp (hDM l)).mul continuous_const)) f
  intro x hx
  obtain ⟨p, rfl⟩ : ∃ p, weightedPolynomialHom _ isWeightFamily_one_weight p = x :=
    ⟨(weightedPolynomialsEquiv isWeightFamily_one_weight).symm ⟨x, hx⟩, by
      rw [← coe_weightedPolynomialsEquiv, RingEquiv.apply_symm_apply]⟩
  clear hx
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [weightedPolynomialHom_C, ← algebraMap_weightedRestrictedSubring]
    rw [AlgHom.commutes]
    simp only [tateSeries.pderiv_algebraMap, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, weightedPolynomialHom_X, ← tateSeries.X_eq_weightedX]
    simp only [map_mul, tateSeries.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, ← hp]
    simp [tateSeries.pderiv_X, Pi.single_apply, apply_ite φ, ite_mul]

/-- The chain rule for Jacobian matrices: `J(φ ∘ F) = φ(J F) * J(φ ∘ T)`, for a family `F` of series
in `M` variables indexed by any type. -/
theorem tateSeries.jacobianMatrix_algHom_comp (hφ : Continuous φ)
    (F : ι → tateSeries M A) :
    tateSeries.jacobianMatrix (fun i ↦ φ (F i)) =
      (tateSeries.jacobianMatrix F).map φ *
        tateSeries.jacobianMatrix fun l ↦ φ (tateSeries.X M A l) := by
  ext i j : 1
  simp [Matrix.mul_apply, tateSeries.pderiv_algHom_apply hφ j (F i)]

/-- The chain rule for Jacobian determinants: `det J(φ ∘ F) = φ(det J F) * det J(φ ∘ T)`. -/
theorem tateSeries.jacobian_algHom_comp {φ : tateSeries N A →ₐ[A] tateSeries N A}
    (hφ : Continuous φ) (F : Fin N → tateSeries N A) :
    tateSeries.jacobian (fun i ↦ φ (F i)) =
      φ (tateSeries.jacobian F) *
        tateSeries.jacobian fun l ↦ φ (tateSeries.X N A l) := by
  rw [tateSeries.jacobian_def, tateSeries.jacobian_def, tateSeries.jacobian_def,
    tateSeries.jacobianMatrix_algHom_comp hφ F, Matrix.det_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply]

/-- The Jacobians of a continuous automorphism `θ` and of its inverse cancel:
`θ (det J(θ⁻¹ T)) * det J(θ T) = 1`. -/
theorem tateSeries.apply_jacobian_symm_mul_jacobian (θ : tateSeries N A ≃A[A] tateSeries N A) :
    θ (tateSeries.jacobian fun l ↦ θ.symm (tateSeries.X N A l)) *
      tateSeries.jacobian (fun l ↦ θ (tateSeries.X N A l)) = 1 := by
  have h := tateSeries.jacobian_algHom_comp (φ := θ.toAlgEquiv.toAlgHom) θ.continuous
    fun l ↦ θ.symm (tateSeries.X N A l)
  have hX : (fun l ↦ θ.toAlgEquiv.toAlgHom (θ.symm (tateSeries.X N A l))) =
      tateSeries.X N A := funext fun l ↦ θ.apply_symm_apply _
  beta_reduce at h
  rw [hX, tateSeries.jacobian_X] at h
  exact h.symm

end TauCeti.Huber
