/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Control.Isotropic
import TauCeti.LinearAlgebra.Matrix.QuadraticForm

/-!
# The MAP estimator of a linear Gaussian inverse problem

For an observation `y = G u + η` with Gaussian noise `η ∼ N(0, Γ)` and positive definite `Γ`,
the negative log-likelihood is, up to an additive constant in `u`, the *Gaussian potential*
`Φ(u; y) = ½ ⟪y - G u, Γ⁻¹ (y - G u)⟫`. With a linear observation map `A` and a Gaussian prior
`N(0, C)`, for positive definite `C` and `Γ`, the negative log-density of the posterior with
respect to Lebesgue measure is, up to an additive constant in `u`, the generalized Tikhonov
functional `½ ⟪y - A u, Γ⁻¹ (y - A u)⟫ + ½ ⟪u, C⁻¹ u⟫`.
It has exactly one minimizer, the maximum a posteriori estimator,
and this is `K y` with the Kalman gain `K = C Aᵀ (A C Aᵀ + Γ)⁻¹`: the minimizer solves
`(C⁻¹ + Aᵀ Γ⁻¹ A) u = Aᵀ Γ⁻¹ y`, and the information form of the measurement update rewrites
`(C⁻¹ + Aᵀ Γ⁻¹ A)⁻¹ Aᵀ Γ⁻¹` as the gain. For isotropic covariances `C = c I` and `Γ = γ I` with
`c > 0` and `γ > 0`, the Kalman gain is the Tikhonov operator of `A` with parameter `γ / c`.

## Main definitions

* `TauCeti.gaussianPotential Γ G u y`: the Gaussian potential `½ ⟪y - G u, Γ⁻¹ (y - G u)⟫`.

## Main results

* `TauCeti.gaussianPotential_eq_dotProduct`, `TauCeti.gaussianPotential_nonneg`,
  `TauCeti.gaussianPotential_apply_self`: the potential as a quadratic form of the matrix `Γ⁻¹`,
  its sign and its value at exact data.
* `TauCeti.continuous_gaussianPotential`: for a continuous observation map the potential is
  continuous in the unknown, and `TauCeti.measurable_gaussianPotential`: for a measurable
  observation map it is measurable in the unknown.
* `TauCeti.exists_inner_div_two_add_gaussianPotential_eq`: completion of the square; for positive
  definite `C` and `Γ`, `½ ⟪u - m, C⁻¹ (u - m)⟫ + Φ(u; y)` is, up to a constant, the quadratic form
  of the inverse of the measurement update `P⁺` at `u` minus the filtered mean `m + K (y - A m)`.
* `TauCeti.minimizer_generalizedTikhonov_iff`: `u` minimizes the generalized Tikhonov functional
  exactly when `u = K y`.
* `TauCeti.kalmanGain_smul_one_eq_tikhonov`: for `C = c I` and `Γ = γ I` with `c ≠ 0` and
  `γ ≠ 0`, the Kalman gain is `TauCeti.tikhonov A (γ / c)`.

## References

* A. M. Stuart, Inverse problems: a Bayesian perspective, *Acta Numerica* 19 (2010), 451–559,
  (2.12), p. 460, and Theorem 2.4, (2.17a), p. 464.
* K. Law, A. Stuart and K. Zygalakis, *Data Assimilation: A Mathematical Introduction*, Texts in
  Applied Mathematics 62, Springer, 2015, §3.3, p. 65.
-/

public section

noncomputable section

open Matrix ContinuousLinearMap WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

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

section MAP

variable [DecidableEq ι]

/-- **The MAP estimator of a linear Gaussian problem.** For positive definite `C` and `Γ`, the
generalized Tikhonov functional `½ ⟪y - A u, Γ⁻¹ (y - A u)⟫ + ½ ⟪u, C⁻¹ u⟫` has exactly one
minimizer, `K y` with `K` the Kalman gain `C Aᵀ (A C Aᵀ + Γ)⁻¹`. -/
theorem minimizer_generalizedTikhonov_iff (A : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosDef)
    (C : Matrix ι ι ℝ) (hC : C.PosDef) (y : EuclideanSpace ℝ κ) (u : EuclideanSpace ℝ ι) :
    (∀ v, gaussianPotential Γ A.toEuclideanLin u y + ⟪u, (C⁻¹).toEuclideanLin u⟫ / 2 ≤
        gaussianPotential Γ A.toEuclideanLin v y + ⟪v, (C⁻¹).toEuclideanLin v⟫ / 2) ↔
      u = (kalmanGain A Γ C).toEuclideanLin y := by
  have hsymm : (Γ⁻¹).IsSymm := by simpa using hΓ.inv.isHermitian
  have hJ (v : EuclideanSpace ℝ ι) :
      gaussianPotential Γ A.toEuclideanLin v y + ⟪v, (C⁻¹).toEuclideanLin v⟫ / 2 =
        ofLp v ⬝ᵥ (C⁻¹ + Aᵀ * Γ⁻¹ * A) *ᵥ ofLp v / 2 - ((Aᵀ * Γ⁻¹) *ᵥ ofLp y) ⬝ᵥ ofLp v +
          ofLp y ⬝ᵥ Γ⁻¹ *ᵥ ofLp y / 2 := by
    simp only [gaussianPotential_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Matrix.ofLp_toLpLin, ofLp_sub]
    rw [dotProduct_comm (C⁻¹ *ᵥ _), hsymm.dotProduct_sub_mulVec_div_two_add]
  have hM : (C⁻¹ + Aᵀ * Γ⁻¹ * A).PosDef := by
    rw [← inv_measurementUpdate hC hΓ]
    exact (hC.measurementUpdate hΓ A).inv
  have hK : (C⁻¹ + Aᵀ * Γ⁻¹ * A) *ᵥ (kalmanGain A Γ C *ᵥ ofLp y) = (Aᵀ * Γ⁻¹) *ᵥ ofLp y := by
    have h := inv_measurementUpdate_mulVec_add_kalmanGain (C := A) hC hΓ 0 (ofLp y)
    simpa [inv_measurementUpdate hC hΓ] using h
  have hsol : (C⁻¹ + Aᵀ * Γ⁻¹ * A) *ᵥ ofLp u = (Aᵀ * Γ⁻¹) *ᵥ ofLp y ↔
      u = (kalmanGain A Γ C).toEuclideanLin y := by
    calc
      _ ↔ ofLp u = kalmanGain A Γ C *ᵥ ofLp y := by
        rw [← hK, (mulVec_injective_of_isUnit hM.isUnit).eq_iff]
      _ ↔ u = (kalmanGain A Γ C).toEuclideanLin y := by
        rw [← Matrix.ofLp_toLpLin 2 2, (WithLp.ofLp_injective 2).eq_iff]
  simp only [hJ, add_le_add_iff_right, (WithLp.toLp_surjective 2).forall]
  exact (hM.posSemidef.forall_dotProduct_mulVec_div_two_sub_le_iff _ _).trans hsol

variable {Γ : Matrix κ κ ℝ} {C : Matrix ι ι ℝ} in
/-- **Completion of the square.** For positive definite `C` and `Γ`, the negative log-density of the
prior `N(m, C)` plus the Gaussian potential of `A` is, up to an additive constant, the negative
log-density of the Gaussian law with the filtered mean `m + K (y - A m)` and the covariance
`P⁺`. -/
theorem exists_inner_div_two_add_gaussianPotential_eq (hΓ : Γ.PosDef) (hC : C.PosDef)
    (A : Matrix κ ι ℝ) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∃ c : ℝ, ∀ u, ⟪u - m, (C⁻¹).toEuclideanLin (u - m)⟫ / 2 +
        gaussianPotential Γ A.toEuclideanLin u y =
      ⟪u - (m + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m)),
        ((measurementUpdate A Γ C)⁻¹).toEuclideanLin
          (u - (m + (kalmanGain A Γ C).toEuclideanLin (y - A.toEuclideanLin m)))⟫ / 2 + c := by
  have hΓs : (Γ⁻¹).IsSymm := by simpa using hΓ.inv.isHermitian
  have hMs : ((measurementUpdate A Γ C)⁻¹).IsSymm := by
    simpa using (hC.measurementUpdate hΓ A).inv.isHermitian
  -- With `v = u - m` and `r = y - A m`, the sum is `½ v·M v - (Aᵀ Γ⁻¹ r)·v + const`, where `M` is
  -- the inverse of the measurement update, and `w = K r` solves `M w = Aᵀ Γ⁻¹ r`.
  set r : κ → ℝ := ofLp y - A *ᵥ ofLp m with hr
  have hw := inv_measurementUpdate_mulVec_add_kalmanGain (C := A) hC hΓ 0 r
  simp only [mulVec_zero, sub_zero, zero_add] at hw
  set M := (measurementUpdate A Γ C)⁻¹ with hM
  set w := kalmanGain A Γ C *ᵥ r
  refine ⟨w ⬝ᵥ M *ᵥ w / 2 - ((Aᵀ * Γ⁻¹) *ᵥ r) ⬝ᵥ w + r ⬝ᵥ Γ⁻¹ *ᵥ r / 2, fun u ↦ ?_⟩
  have h1 := hΓs.dotProduct_sub_mulVec_div_two_add A C⁻¹ r (ofLp u - ofLp m)
  have h2 := hMs.dotProduct_mulVec_div_two_sub_sub hw (ofLp u - ofLp m)
  have h3 : r - A *ᵥ (ofLp u - ofLp m) = ofLp y - A *ᵥ ofLp u := by
    rw [mulVec_sub, hr]
    abel
  rw [← inv_measurementUpdate hC hΓ, ← hM, h3] at h1
  simp only [gaussianPotential_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.ofLp_toLpLin, ofLp_sub, ← sub_sub]
  rw [dotProduct_comm (C⁻¹ *ᵥ _), dotProduct_comm (M *ᵥ _)]
  linarith

end MAP

section Tikhonov

variable [DecidableEq ι]

/-- **The Kalman gain of isotropic covariances is a Tikhonov operator.** For `C = c I` and
`Γ = γ I` with `c ≠ 0` and `γ ≠ 0`, the Kalman gain `c Aᵀ (c A Aᵀ + γ I)⁻¹` is the Tikhonov
operator `((γ / c) I + Aᵀ A)⁻¹ Aᵀ` of `A` with parameter `γ / c`. When `-γ / c` is an eigenvalue
of `Aᵀ A` neither inverse exists and both sides are `0`. -/
theorem kalmanGain_smul_one_eq_tikhonov (A : Matrix κ ι ℝ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    LinearMap.toContinuousLinearMap
        (kalmanGain A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ))).toEuclideanLin =
      tikhonov (𝕜 := ℝ) (LinearMap.toContinuousLinearMap A.toEuclideanLin) (γ / c) := by
  set S := innovationCov A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ))
  set T := LinearMap.toContinuousLinearMap A.toEuclideanLin
  -- The regularized normal operator of `T` is the map of the matrix `(γ / c) I + Aᵀ A`.
  have hbr : (RCLike.ofReal (γ / c) : ℝ) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) +
      adjoint T ∘L T = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((γ / c) • 1 + Aᵀ * A) := by
    rw [smul_one_add_adjoint_comp_eq_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq]
  have hU : IsUnit ((RCLike.ofReal (γ / c) : ℝ) •
      (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) + adjoint T ∘L T) ↔ IsUnit S := by
    rw [hbr, isUnit_map_iff, isUnit_innovationCov_smul_one_iff A hc hγ]
  by_cases hS : IsUnit S
  · ext y : 1
    refine eq_tikhonov_of_smul_add_adjoint_apply_eq (α := γ / c) _ (hU.mpr hS) ?_
    have happly := DFunLike.congr_fun hbr
      (LinearMap.toContinuousLinearMap (kalmanGain A (γ • 1) (c • 1)).toEuclideanLin y)
    rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at happly
    rw [happly, adjoint_toContinuousLinearMap_toEuclideanLin, conjTranspose_eq_transpose_of_trivial]
    refine (WithLp.ofLp_injective 2) ?_
    simp only [ofLp_toEuclideanCLM, LinearMap.coe_toContinuousLinearMap',
      Matrix.ofLp_toLpLin, mulVec_mulVec, smul_one_add_transpose_mul_self_mul_kalmanGain A hc hS]
  · rw [kalmanGain_of_not_isUnit hS, tikhonov_def,
      Ring.inverse_non_unit _ (fun h ↦ hS (hU.mp h)), map_zero, map_zero, zero_comp]

end Tikhonov

end TauCeti
