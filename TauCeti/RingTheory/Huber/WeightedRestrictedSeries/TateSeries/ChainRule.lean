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

A continuous `A`-algebra endomorphism `φ` of `A⟨T₁, …, T_N⟩` substitutes the series `φ(Tₗ)` for the
variables. This file proves that the formal partial derivatives obey the chain rule for such
substitutions, and deduces the multiplicativity of the Jacobian.

## Main results

* `TauCeti.Huber.tateSeries.continuous_pderiv`: formal partial derivatives are continuous.
* `TauCeti.Huber.tateSeries.pderiv_algHom_apply`: the chain rule
  `∂ⱼ(φ f) = ∑ₗ φ(∂ₗ f) * ∂ⱼ(φ Tₗ)`.
* `TauCeti.Huber.tateSeries.jacobianMatrix_algHom_comp` and
  `TauCeti.Huber.tateSeries.jacobian_algHom_comp`: its matrix and determinant forms.
-/

public section

namespace TauCeti.Huber

variable {N : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- Formal partial differentiation of restricted series is continuous. -/
theorem tateSeries.continuous_pderiv (j : Fin N) :
    Continuous (tateSeries.pderiv (A := A) j) := by
  refine continuous_of_continuousAt_zero (tateSeries.pderiv (A := A) j) ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff]
  intro U _
  filter_upwards [(isOpen_weightedNhd isWeightFamily_one_weight U.isOpen).mem_nhds
    (zero_mem _)] with f hf
  refine mem_weightedNhd.mpr fun ν ↦ ?_
  have h := mem_weightedNhd.mp hf (ν + Finsupp.single j 1)
  rw [weightMul_one_weight] at h ⊢
  rw [tateSeries.coe_pderiv, MvPowerSeries.coeff_pderiv, ← Nat.cast_succ, mul_comm,
    ← nsmul_eq_mul]
  exact nsmul_mem h _

/-- The Jacobian matrix of the coordinate tuple is the identity. -/
@[simp]
theorem tateSeries.jacobianMatrix_X :
    tateSeries.jacobianMatrix (tateSeries.X N A) = 1 := by
  ext i j : 1
  simp [tateSeries.pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The Jacobian determinant of the coordinate tuple is `1`. -/
@[simp]
theorem tateSeries.jacobian_X : tateSeries.jacobian (tateSeries.X N A) = 1 := by
  rw [tateSeries.jacobian_def, tateSeries.jacobianMatrix_X, Matrix.det_one]

variable [T0Space A] {φ : tateSeries N A →ₐ[A] tateSeries N A}

/-- **Chain rule** for a continuous `A`-algebra endomorphism `φ` of `A⟨T₁, …, T_N⟩`. -/
theorem tateSeries.pderiv_algHom_apply (hφ : Continuous φ) (j : Fin N) (f : tateSeries N A) :
    tateSeries.pderiv j (φ f) =
      ∑ l, φ (tateSeries.pderiv l f) * tateSeries.pderiv j (φ (tateSeries.X N A l)) := by
  have hD := tateSeries.continuous_pderiv (N := N) (A := A)
  refine (dense_weightedPolynomials isWeightFamily_one_weight).induction
    (P := fun f ↦ tateSeries.pderiv j (φ f) =
      ∑ l, φ (tateSeries.pderiv l f) * tateSeries.pderiv j (φ (tateSeries.X N A l)))
    ?_ (isClosed_eq ((hD j).comp hφ)
      (continuous_finsetSum _ fun l _ ↦ (hφ.comp (hD l)).mul continuous_const)) f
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

/-- The chain rule for Jacobian matrices: `J(φ ∘ F) = φ(J F) * J(φ ∘ T)`. -/
theorem tateSeries.jacobianMatrix_algHom_comp (hφ : Continuous φ)
    (F : Fin N → tateSeries N A) :
    tateSeries.jacobianMatrix (fun i ↦ φ (F i)) =
      (tateSeries.jacobianMatrix F).map φ *
        tateSeries.jacobianMatrix fun l ↦ φ (tateSeries.X N A l) := by
  ext i j : 1
  simp [Matrix.mul_apply, tateSeries.pderiv_algHom_apply hφ j (F i)]

/-- The chain rule for Jacobian determinants: `det J(φ ∘ F) = φ(det J F) * det J(φ ∘ T)`. -/
theorem tateSeries.jacobian_algHom_comp (hφ : Continuous φ) (F : Fin N → tateSeries N A) :
    tateSeries.jacobian (fun i ↦ φ (F i)) =
      φ (tateSeries.jacobian F) *
        tateSeries.jacobian fun l ↦ φ (tateSeries.X N A l) := by
  rw [tateSeries.jacobian_def, tateSeries.jacobian_def, tateSeries.jacobian_def,
    tateSeries.jacobianMatrix_algHom_comp hφ F, Matrix.det_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply]

end TauCeti.Huber
