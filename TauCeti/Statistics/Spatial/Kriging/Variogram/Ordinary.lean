/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal
public import TauCeti.Statistics.Spatial.Kriging.Variogram.Basic
import TauCeti.Data.Matrix.DotProduct

/-!
# Variogram kriging agrees with ordinary kriging

Let `Z` be intrinsically stationary and integrable at the target under a finite nonzero measure.
In the model `Z_β(t) = β + (Z(t) - P[Z t])`, the residual is
a constant shift of `Z` and is centred when `P` is a probability measure. By
`TauCeti.isUnbiasedPredictor_one_iff`, the same coefficients predict without bias for every
`β` exactly when the intercept vanishes and the weights sum to one. The shift then cancels
from the error, so `TauCeti.integral_sq_sub_eq_variogramMSE` gives the objective.

`TauCeti.isMinOn_variogramMSE_iff_isBLUP_of_isIntrinsicallyStationary` identifies the feasible
minimizers with ordinary kriging weights for intrinsically stationary fields with one integrable
coordinate. `TauCeti.isMinOn_variogramMSE_iff_isBLUP` specializes this to second-order stationarity.
`TauCeti.variogram_kriging_system_iff_ordinary` identifies the two systems under a probability
measure, with opposite signs for their multipliers.

## References

* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd edition,
  Wiley, 2012, p. 164.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, p. 45.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

variable {G : Type*} [AddCommGroup G] {Z : G → Ω → ℝ}

/-- With unit-sum weights, a constant shift of the field cancels from the ordinary
kriging error for every trend parameter, leaving the variogram objective. -/
theorem ukMSE_eq_variogramMSE (hZ : IsIntrinsicallyStationary Z P)
    (x : ι → G) (x₀ : G) (c : ℝ) {w : ι → ℝ} (hw : ∑ i, w i = 1) (β : Fin 1 → ℝ) :
    ukMSE P (fun t ω ↦ Z t ω - c) (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ β 0 w =
      variogramMSE (semivariogram Z P) x x₀ w := by
  have hF : (designMatrix (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x)ᵀ *ᵥ w = fun _ ↦ 1 := by
    simp [hw]
  rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P _ hF β, affineMSE_def,
    ← integral_sq_sub_eq_variogramMSE hZ x x₀ hw]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [sub_zero]
  rw [sum_mul_sub_eq_dotProduct_sub hw (fun i ↦ Z (x i) ω),
    sub_sub_sub_cancel_right, dotProduct]

/-- For a second-order stationary field under a probability measure, unit-sum weights
solve the variogram system with multiplier `μ` exactly when they solve the ordinary
kriging system for the centred field with multiplier `-μ`. -/
theorem variogram_kriging_system_iff_ordinary [IsProbabilityMeasure P]
    (hZ : IsSecondOrderStationary Z P) (x : ι → G) (x₀ : G)
    {w : ι → ℝ} (hw : ∑ i, w i = 1) (μ : ℝ) :
    (∀ i, ∑ j, w j * semivariogram Z P (x i - x j) + μ = semivariogram Z P (x₀ - x i)) ↔
      obsCov P (fun t ω ↦ Z t ω - P[Z t]) x *ᵥ w +
        designMatrix (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x *ᵥ (fun _ ↦ -μ) =
      crossCov P (fun t ω ↦ Z t ω - P[Z t]) x x₀ := by
  have hi (t : G) := (hZ.isSecondOrderField.memLp t).integrable one_le_two
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, mulVec, dotProduct, obsCov_apply, designMatrix_apply,
    crossCov_apply, covariance_sub_const_left (hi _), covariance_sub_const_right (hi _),
    hZ.isIntrinsicallyStationary.2, mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul,
    Fin.sum_univ_one]
  rw [covariance_comm (Z (x i)) (Z x₀)]
  simp only [hZ.covariance_eq, mul_comm (w _)]
  constructor <;> intro h <;> linarith

/-- For an intrinsically stationary field integrable at the target, feasible variogram
minimizers are exactly the BLUP weights for `Z_β(t) = β + (Z(t) - P[Z t])` for every `β`. -/
theorem isMinOn_variogramMSE_iff_isBLUP_of_isIntrinsicallyStationary
    [IsFiniteMeasure P] [NeZero P]
    (hZ : IsIntrinsicallyStationary Z P)
    (x : ι → G) (x₀ : G) (hi : Integrable (Z x₀) P) (lam : ι → ℝ) :
    (IsMinOn (variogramMSE (semivariogram Z P) x x₀) {l | ∑ i, l i = 1} lam ∧
        ∑ i, lam i = 1) ↔
      IsBLUP P (fun t ω ↦ Z t ω - P[Z t]) (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ lam := by
  set ε : G → Ω → ℝ := fun t ω ↦ Z t ω - P[Z t]
  have hZi (t : G) : Integrable (Z t) P := by
    have hd : Integrable (Z t - Z x₀) P := (hZ.memLp_sub' t x₀).integrable one_le_two
    simpa only [sub_add_cancel] using hd.add hi
  have heq (s t : G) : P[Z s] = P[Z t] := by
    have h := hZ.integral_sub_eq_zero' s t
    rwa [integral_sub (hZi s) (hZi t), sub_eq_zero] at h
  have hε (t : G) : Integrable (ε t) P := (hZi t).sub (integrable_const _)
  have hm (s t : G) : P[ε s] = P[ε t] := by
    simp only [ε]
    rw [integral_sub (hZi s) (integrable_const _), integral_sub (hZi t) (integrable_const _),
      heq s t]
  have hmse (w : ι → ℝ) (hw : ∑ i, w i = 1) (β : Fin 1 → ℝ) :
      ukMSE P ε (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ β 0 w =
        variogramMSE (semivariogram Z P) x x₀ w := by
    simpa only [ε, heq _ x₀] using ukMSE_eq_variogramMSE hZ x x₀ (P[Z x₀]) hw β
  rw [isBLUP_iff_isMinOn_of_ukMSE_eq x x₀ (isUnbiasedPredictor_one_iff x x₀ hε hm) hmse,
    and_comm]

/-- For second-order stationary `Z`, unit-sum variogram minimizers are exactly the ordinary
kriging weights for `Z_β(t) = β + (Z(t) - P[Z t])` for every `β`. The shifted residual is
centred when `P` is a probability measure. -/
theorem isMinOn_variogramMSE_iff_isBLUP [IsFiniteMeasure P] [NeZero P]
    (hZ : IsSecondOrderStationary Z P) (x : ι → G) (x₀ : G) (lam : ι → ℝ) :
    (IsMinOn (variogramMSE (semivariogram Z P) x x₀) {l | ∑ i, l i = 1} lam ∧
        ∑ i, lam i = 1) ↔
      IsBLUP P (fun t ω ↦ Z t ω - P[Z t]) (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ lam := by
  exact isMinOn_variogramMSE_iff_isBLUP_of_isIntrinsicallyStationary
    hZ.isIntrinsicallyStationary.1 x x₀ ((hZ.isSecondOrderField.memLp x₀).integrable one_le_two) lam

end TauCeti
