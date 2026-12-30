/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Gaussian observation potentials

## Main definitions

* `TauCeti.gaussianPotential Γ G u y`: the Gaussian potential `½ ⟪y - G u, Γ⁻¹ (y - G u)⟫`.

## Main results

* `TauCeti.gaussianPotential_eq_dotProduct`, `TauCeti.gaussianPotential_nonneg`,
  `TauCeti.gaussianPotential_apply_self`: the potential as a quadratic form of the matrix `Γ⁻¹`,
  its sign and its value at exact data.
* `TauCeti.continuous_gaussianPotential`: for a continuous observation map the potential is
  continuous in the unknown, and `TauCeti.measurable_gaussianPotential`: for a measurable
  observation map it is measurable in the unknown.
-/

public section

noncomputable section

open Matrix ContinuousLinearMap WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The Gaussian potential** `Φ(u; y) = ½ ⟪y - G u, Γ⁻¹ (y - G u)⟫` of an observation map `G`
and a noise covariance `Γ`. -/
def gaussianPotential {X : Type*} (Γ : Matrix κ κ ℝ) (G : X → EuclideanSpace ℝ κ) (u : X)
    (y : EuclideanSpace ℝ κ) : ℝ :=
  ⟪y - G u, (Γ⁻¹).toEuclideanLin (y - G u)⟫ / 2

section GaussianPotential

variable {X : Type*} (Γ : Matrix κ κ ℝ) (G : X → EuclideanSpace ℝ κ) (u : X)
  (y : EuclideanSpace ℝ κ)

/-- The defining formula of `TauCeti.gaussianPotential`. -/
theorem gaussianPotential_def :
    gaussianPotential Γ G u y = ⟪y - G u, (Γ⁻¹).toEuclideanLin (y - G u)⟫ / 2 :=
  (rfl)

/-- The Gaussian potential as the quadratic form of the matrix `Γ⁻¹` at the residual `y - G u`. -/
theorem gaussianPotential_eq_dotProduct :
    gaussianPotential Γ G u y = ofLp (y - G u) ⬝ᵥ Γ⁻¹ *ᵥ ofLp (y - G u) / 2 := by
  rw [gaussianPotential_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, Matrix.ofLp_toLpLin]

/-- The Gaussian potential vanishes at exact data `y = G u`. -/
@[simp]
theorem gaussianPotential_apply_self : gaussianPotential Γ G u (G u) = 0 := by
  simp [gaussianPotential_def]

variable {Γ} in
/-- The Gaussian potential of a positive semidefinite noise covariance is nonnegative. For a
singular `Γ` the matrix inverse `Γ⁻¹` is `0` and the potential vanishes. -/
theorem gaussianPotential_nonneg (hΓ : Γ.PosSemidef) : 0 ≤ gaussianPotential Γ G u y := by
  rw [gaussianPotential_eq_dotProduct]
  have h := hΓ.inv.dotProduct_mulVec_nonneg (ofLp (y - G u))
  simp only [star_trivial] at h
  positivity

end GaussianPotential

/-- The Gaussian potential of a continuous observation map is continuous in the unknown. -/
theorem continuous_gaussianPotential {X : Type*} [TopologicalSpace X] (Γ : Matrix κ κ ℝ)
    {G : X → EuclideanSpace ℝ κ} (hG : Continuous G) (y : EuclideanSpace ℝ κ) :
    Continuous fun u ↦ gaussianPotential Γ G u y := by
  have hΓ : Continuous (Γ⁻¹).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  simp only [gaussianPotential_def]
  fun_prop

/-- The Gaussian potential of a measurable observation map is measurable in the unknown. -/
theorem measurable_gaussianPotential {X : Type*} [MeasurableSpace X] (Γ : Matrix κ κ ℝ)
    {G : X → EuclideanSpace ℝ κ} (hG : Measurable G) (y : EuclideanSpace ℝ κ) :
    Measurable fun u ↦ gaussianPotential Γ G u y := by
  -- The potential of `G` is the potential of the identity, composed with `G`.
  have h : (fun u ↦ gaussianPotential Γ G u y) = (fun v ↦ gaussianPotential Γ id v y) ∘ G := by
    ext u
    simp only [Function.comp_apply, gaussianPotential_def, id]
  rw [h]
  exact (continuous_gaussianPotential Γ continuous_id y).measurable.comp hG

end TauCeti
