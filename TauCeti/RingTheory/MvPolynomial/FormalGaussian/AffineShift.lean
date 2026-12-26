/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.MvPolynomial.FormalGaussian.Basic
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.RingTheory.MvPowerSeries.BaseChange
import TauCeti.RingTheory.PowerSeries.Exp.Basic

/-!
# Completing the square in the formal Gaussian functional

For a Gaussian integral with weight `exp (-½ vᵀ M v)` the translation `v ↦ v + u g` gives

`⟨exp (-u gᵀ M v) P(v + u g)⟩_M = exp (½ u² gᵀ M g) ⟨P⟩_M`.

This file proves the identity for the formal Gaussian functional `Matrix.formalGaussian`, with `u` a
formal parameter. The left-hand side is a power series in `u` whose coefficients are polynomials in
`v`, and the functional is applied to each coefficient: this is `Matrix.formalGaussianSeries C`, an
`R`-linear map `R[Xᵢ : i ∈ σ]⟦u⟧ → R⟦u⟧`. The formula makes no claim about the value at `u = 1`,
where the exponential is not a polynomial and the functional is not defined.

In terms of the covariance `C = M⁻¹` and the vector `w = M g`, the translation is by `u C w` and the
exponent on the right is `½ u² wᵀ C w`. This form does not need `C` to be invertible, and the
formula for `M` follows from it.

## Main definitions

* `Matrix.formalGaussianSeries C`: the formal Gaussian functional, applied coefficientwise to a
  power series with polynomial coefficients.

## Main results

* `Matrix.formalGaussianSeries_rescale_exp`: the moment generating function
  `⟨exp (u w · X)⟩ = exp (½ u² wᵀ C w)`.
* `Matrix.IsSymm.formalGaussianSeries_rescale_exp_mul_aeval`: completing the square, in terms of
  the covariance.
* `Matrix.IsSymm.formalGaussianSeries_nonsing_inv_rescale_exp_mul_aeval`: completing the square, in
  terms of the quadratic matrix `M`.

## References

* S. Garoufalidis, M. Storzer, C. Wheeler, *Perturbative invariants of cusped hyperbolic
  3-manifolds*, Lemma 3.1.
-/

public section

open Finset MvPolynomial
open scoped Nat PowerSeries

namespace Matrix

variable {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- The formal Gaussian functional of covariance `C`, applied to every coefficient of a power series
whose coefficients are polynomials. -/
noncomputable def formalGaussianSeries (C : Matrix σ σ R) :
    (MvPolynomial σ R)⟦X⟧ →ₗ[R] R⟦X⟧ :=
  MvPowerSeries.mapLinearMap Unit C.formalGaussian

/-- The coefficients of `C.formalGaussianSeries F` are the values on the coefficients of `F`. -/
@[simp]
theorem coeff_formalGaussianSeries (C : Matrix σ σ R) (F : (MvPolynomial σ R)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (C.formalGaussianSeries F) = C.formalGaussian (PowerSeries.coeff n F) := by
  have h : Finsupp.single () n () = n := Finsupp.single_eq_same
  rw [PowerSeries.coeff_def h, PowerSeries.coeff_def h]
  exact MvPowerSeries.coeff_mapLinearMap _ _ _

/-- On constant series the coefficientwise functional is the formal Gaussian functional. -/
@[simp]
theorem formalGaussianSeries_C (C : Matrix σ σ R) (P : MvPolynomial σ R) :
    C.formalGaussianSeries (PowerSeries.C P) = PowerSeries.C (C.formalGaussian P) := by
  ext n
  simp [PowerSeries.coeff_C, apply_ite C.formalGaussian]

/-- The coefficientwise functional is linear over the power series with scalar coefficients. -/
theorem formalGaussianSeries_map_C_mul (C : Matrix σ σ R) (f : R⟦X⟧)
    (F : (MvPolynomial σ R)⟦X⟧) :
    C.formalGaussianSeries (PowerSeries.map MvPolynomial.C f * F) =
      f * C.formalGaussianSeries F := by
  ext n
  simp only [coeff_formalGaussianSeries, PowerSeries.coeff_mul, PowerSeries.coeff_map, map_sum,
    ← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- **Integration by parts** for the coefficientwise functional. -/
theorem IsSymm.formalGaussianSeries_C_X_mul {C : Matrix σ σ R} (hC : C.IsSymm) (i : σ)
    (F : (MvPolynomial σ R)⟦X⟧) :
    C.formalGaussianSeries (PowerSeries.C (X i) * F) =
      ∑ j, C i j • C.formalGaussianSeries ((pderiv j).mapCoeffsPowerSeries F) := by
  ext n
  simp [PowerSeries.coeff_C_mul, hC.formalGaussian_X_mul]

/-- **The moment generating function** of a linear form: `⟨exp (u v · X)⟩ = exp (½ u² vᵀ C v)`. -/
theorem formalGaussianSeries_rescale_exp (C : Matrix σ σ R) (v : σ → R) :
    C.formalGaussianSeries (PowerSeries.rescale (∑ i, v i • X i) (PowerSeries.exp _)) =
      PowerSeries.expand 2 two_ne_zero
        (PowerSeries.rescale ((2⁻¹ : ℚ) • (v ⬝ᵥ C *ᵥ v)) (PowerSeries.exp R)) := by
  ext n
  rw [coeff_formalGaussianSeries, PowerSeries.coeff_rescale_exp, map_rat_smul]
  obtain ⟨r, rfl | rfl⟩ := n.even_or_odd'
  · have hfac : (1 / (2 * r)! : ℚ) * (2 * r - 1)‼ = 2⁻¹ ^ r * (1 / r !) := by
      rw [Nat.factorial_two_mul_eq_mul_doubleFactorial]
      have := (2 * r - 1).doubleFactorial_pos.ne'
      push_cast
      rw [inv_pow]
      field_simp
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale_exp, smul_pow, smul_smul,
      mul_comm (1 / _), ← hfac, formalGaussian_sum_smul_X_pow_two_mul, ← nsmul_eq_mul]
    module
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega),
      ((mem_homogeneousSubmodule _ _).1 (TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule v _)
        |>.formalGaussian_eq_zero_of_odd (by simp)), smul_zero]

/-- **Completing the square**, in terms of the covariance: for symmetric `C`,
`⟨exp (-u v · X) P(X + u C v)⟩ = exp (½ u² vᵀ C v) ⟨P⟩` as power series in `u`. -/
theorem IsSymm.formalGaussianSeries_rescale_exp_mul_aeval {C : Matrix σ σ R} (hC : C.IsSymm)
    (v : σ → R) (P : MvPolynomial σ R) :
    C.formalGaussianSeries
        (PowerSeries.rescale (-∑ i, v i • X i) (PowerSeries.exp (MvPolynomial σ R)) *
          aeval (fun i ↦ PowerSeries.C (X i) + PowerSeries.C (MvPolynomial.C ((C *ᵥ v) i)) *
            PowerSeries.X) P) =
      PowerSeries.expand 2 two_ne_zero
          (PowerSeries.rescale ((2⁻¹ : ℚ) • (v ⬝ᵥ C *ᵥ v)) (PowerSeries.exp R)) *
        PowerSeries.C (C.formalGaussian P) := by
  classical
  set E := PowerSeries.rescale (-∑ i, v i • X i) (PowerSeries.exp (MvPolynomial σ R)) with hE
  set T : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)⟦X⟧ :=
    aeval (fun i ↦ PowerSeries.C (X i) + PowerSeries.C (MvPolynomial.C ((C *ᵥ v) i)) *
            PowerSeries.X) with hT
  -- `E = exp (-u v · X)` and `T Q = Q(X + u C v)`. Both sides, as functions of `P`, satisfy
  -- integration by parts, so it is enough to differentiate `E` and `T Q` and to compare at `P = 1`.
  have hdE (j : σ) : (pderiv j).mapCoeffsPowerSeries E =
      PowerSeries.map MvPolynomial.C (PowerSeries.C (-v j) * PowerSeries.X) * E := by
    rw [hE, Derivation.mapCoeffsPowerSeries_rescale_exp]
    simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]
  have hdT (j : σ) (Q : MvPolynomial σ R) :
      (pderiv j).mapCoeffsPowerSeries (T Q) = T (pderiv j Q) := by
    rw [hT, Derivation.map_aeval_eq_sum]
    simp [pderiv_X, Pi.single_apply, Derivation.leibniz, apply_ite PowerSeries.C]
  let g : MvPolynomial σ R →ₗ[R] R⟦X⟧ :=
    C.formalGaussianSeries ∘ₗ LinearMap.mulLeft R E ∘ₗ T.toLinearMap
  have hg (Q : MvPolynomial σ R) : g Q = C.formalGaussianSeries (E * T Q) := by simp [g]
  have key := C.eq_formalGaussian_smul_of_forall_X_mul g (fun i Q ↦ ?_) P
  · rw [← hg, key, hg, map_one, mul_one, hE, ← sum_neg_distrib]
    simp only [← neg_smul]
    have := C.formalGaussianSeries_rescale_exp (-v)
    simp only [Pi.neg_apply] at this
    rw [this, PowerSeries.smul_eq_C_mul, mul_comm]
    simp [mulVec_neg]
  · have hTX : E * T (X i * Q) = PowerSeries.C (X i) * (E * T Q) +
        PowerSeries.map MvPolynomial.C (PowerSeries.C ((C *ᵥ v) i) * PowerSeries.X) *
          (E * T Q) := by
      simp only [hT, map_mul, aeval_X, PowerSeries.map_C, PowerSeries.map_X]
      ring
    rw [hg, hTX, map_add, hC.formalGaussianSeries_C_X_mul, formalGaussianSeries_map_C_mul]
    simp only [Derivation.leibniz, hdE, hdT, smul_eq_mul, map_add, hg, smul_add, sum_add_distrib,
      mul_left_comm (T Q), formalGaussianSeries_map_C_mul, mul_comm (T Q)]
    have hv : ∑ j, C i j • (PowerSeries.C (-v j) * PowerSeries.X *
          C.formalGaussianSeries (E * T Q)) =
        -(PowerSeries.C ((C *ᵥ v) i) * PowerSeries.X * C.formalGaussianSeries (E * T Q)) := by
      simp only [PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, ← sum_mul, ← map_sum]
      simp [mulVec, dotProduct]
    rw [hv, neg_add_cancel_right]

/-- **Completing the square**, in terms of the quadratic matrix: for symmetric invertible `M`,
`⟨exp (-u gᵀ M X) P(X + u g)⟩_M = exp (½ u² gᵀ M g) ⟨P⟩_M` as power series in `u`, where `⟨·⟩_M` is
the formal Gaussian functional of covariance `M⁻¹`. -/
theorem IsSymm.formalGaussianSeries_nonsing_inv_rescale_exp_mul_aeval [DecidableEq σ]
    {M : Matrix σ σ R} (hM : M.IsSymm) (hdet : IsUnit M.det) (g : σ → R) (P : MvPolynomial σ R) :
    M⁻¹.formalGaussianSeries
        (PowerSeries.rescale (-∑ i, (M *ᵥ g) i • X i) (PowerSeries.exp (MvPolynomial σ R)) *
          aeval (fun i ↦ PowerSeries.C (X i) + PowerSeries.C (MvPolynomial.C (g i)) *
            PowerSeries.X) P) =
      PowerSeries.expand 2 two_ne_zero
          (PowerSeries.rescale ((2⁻¹ : ℚ) • (g ⬝ᵥ M *ᵥ g)) (PowerSeries.exp R)) *
        PowerSeries.C (M⁻¹.formalGaussian P) := by
  have hg : M⁻¹ *ᵥ (M *ᵥ g) = g := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have h := hM.inv.formalGaussianSeries_rescale_exp_mul_aeval (M *ᵥ g) P
  rwa [hg, dotProduct_comm] at h

end Matrix
