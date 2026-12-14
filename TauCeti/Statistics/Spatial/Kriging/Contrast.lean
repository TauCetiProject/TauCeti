/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal

/-!
# Contrasts in universal kriging

For the field `Z_β(t) = f(t) ⬝ β + ε(t)` with a centred second-order residual field `ε`, a
*contrast* of the observations is a linear combination `∑ cᵢ Z_β(xᵢ)` whose trend part vanishes
for every `β`, that is `𝐅ᵀc = 0` with `𝐅 = designMatrix f x`. More generally a contrast of
`(Z(x₀), 𝐙)` is `c₀ Z(x₀) + ∑ cᵢ Z(xᵢ)` with `c₀ f(x₀) + 𝐅ᵀc = 0`; its variance depends only on
the residual field.

The error `Z_β(x₀) - ∑ wᵢ Z_β(xᵢ)` of a best linear unbiased predictor is such a contrast: it
has mean zero for every `β`, and it is uncorrelated with every contrast of the observations.
Conversely, best linear unbiased prediction depends on the residual field only through the
variances of contrasts: two residual fields with equal contrast variances have the same best
linear unbiased predictors, with the same mean squared errors. This is what makes kriging with
a variogram, which determines only the variances of contrasts, possible.

## Main results

* `TauCeti.isBLUP_iff_forall_variance_le`: `w` gives a best linear unbiased predictor exactly
  when `𝐅ᵀw = f(x₀)` and `w` minimises the variance of `ε(x₀) - ∑ vᵢ ε(xᵢ)` among such weights.
* `TauCeti.IsBLUP.error_contrast`: the error of a best linear unbiased predictor has mean zero
  and is uncorrelated with every contrast of the observations.
* `TauCeti.isBLUP_iff_of_contrastVariance_eq`: residual fields with equal contrast variances
  have the same best linear unbiased predictors, with the same mean squared errors.

The statements and proofs are adapted from `MSSS/Geostatistics/Kriging.lean` of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>): `IsBLUP.error_contrast`,
`isBLUP_iff_of_contrastVariance_eq` and `isBLUP_iff_min_residual_variance`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §1.5, pp. 8–9.
* A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial
  Statistics*, Chapman & Hall/CRC, 2010, Chapter 6 (M. L. Stein, *Asymptotics for spatial
  processes*), p. 82.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι] {p : ℕ} {P : Measure Ω}
  {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} {x : ι → T} {x₀ : T}

/-- For a centred second-order residual field under a finite measure, the variance of
`ε(x₀) - ∑ vᵢ ε(xᵢ)` is the mean squared error of `∑ vᵢ ε(xᵢ)` as a predictor of `ε(x₀)`. -/
private theorem variance_sub_sum_eq_affineMSE [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (v : ι → ℝ) :
    Var[fun ω ↦ ε x₀ ω - ∑ i, v i * ε (x i) ω; P] =
      affineMSE P (fun i ↦ ε (x i)) (ε x₀) 0 v := by
  have hS : MemLp (fun ω ↦ ∑ i, v i * ε (x i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hε.memLp (x i)).const_mul (v i)
  have hmean : P[fun ω ↦ ε x₀ ω - ∑ i, v i * ε (x i) ω] = 0 := by
    rw [integral_sub ((hε.memLp x₀).integrable one_le_two) (hS.integrable one_le_two),
      integral_sum_mul (fun i ↦ (hε.memLp (x i)).integrable one_le_two)]
    simp [hc]
  rw [variance_of_integral_eq_zero (X := fun ω ↦ ε x₀ ω - ∑ i, v i * ε (x i) ω)
    ((hε.memLp x₀).sub hS).aemeasurable hmean, affineMSE_def]
  simp only [sub_zero]

/-- **Best linear unbiased predictors minimise the residual variance.** For a centred
second-order residual field under a finite nonzero measure, `w` gives a best linear unbiased
predictor exactly when `𝐅ᵀw = f(x₀)` and the variance of `ε(x₀) - ∑ wᵢ ε(xᵢ)` is least among all
weights `v` with `𝐅ᵀv = f(x₀)`. -/
theorem isBLUP_iff_forall_variance_le [IsFiniteMeasure P] [NeZero P]
    (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    IsBLUP P ε f x x₀ w ↔ (designMatrix f x)ᵀ *ᵥ w = f x₀ ∧
      ∀ v, (designMatrix f x)ᵀ *ᵥ v = f x₀ →
        Var[fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω; P] ≤
          Var[fun ω ↦ ε x₀ ω - ∑ i, v i * ε (x i) ω; P] := by
  simp only [variance_sub_sum_eq_affineMSE hε hc, affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc,
    isBLUP_iff_isMinOn x x₀ hε hc, isMinOn_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- **The error is a contrast.** For a centred second-order residual field under a finite
measure, the error `Z_β(x₀) - ∑ wᵢ Z_β(xᵢ)` of a best linear unbiased predictor has mean zero for
every `β`, and it is uncorrelated with every contrast `∑ cᵢ Z_β(xᵢ)`, `𝐅ᵀc = 0`, of the
observations. -/
theorem IsBLUP.error_contrast [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) {w : ι → ℝ} (h : IsBLUP P ε f x x₀ w) (β : Fin p → ℝ) :
    (∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P) = 0 ∧
      ∀ c : ι → ℝ, (designMatrix f x)ᵀ *ᵥ c = 0 →
        cov[fun ω ↦ f x₀ ⬝ᵥ β + ε x₀ ω - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω),
          fun ω ↦ ∑ i, c i * (f (x i) ⬝ᵥ β + ε (x i) ω); P] = 0 := by
  refine ⟨by simpa only [sub_zero] using
    isUnbiasedPredictor_iff_forall_integral_eq_zero.1 h.isUnbiasedPredictor β, fun c hc' ↦ ?_⟩
  rcases eq_zero_or_neZero P with rfl | _
  · simp [covariance]
  obtain ⟨μ, hμ, hw⟩ := (isBLUP_iff x x₀ hε hc w).1 h
  -- The trend parts cancel: the error is `ε(x₀) - W` and the contrast is `C`.
  set W : Ω → ℝ := fun ω ↦ ∑ i, w i * ε (x i) ω
  set C : Ω → ℝ := fun ω ↦ ∑ i, c i * ε (x i) ω
  have htrend (v : ι → ℝ) (ω : Ω) : ∑ i, v i * (f (x i) ⬝ᵥ β + ε (x i) ω) =
      ((designMatrix f x)ᵀ *ᵥ v) ⬝ᵥ β + ∑ i, v i * ε (x i) ω := by
    rw [transpose_designMatrix_mulVec_dotProduct]
    simp only [mul_add, Finset.sum_add_distrib]
  simp only [htrend, hw, hc', zero_dotProduct, zero_add, add_sub_add_left_eq_sub]
  have hLp (z : ι → ℝ) (i : ι) : MemLp (fun ω ↦ z i * ε (x i) ω) 2 P :=
    (hε.memLp (x i)).const_mul _
  have hW : MemLp W 2 P := memLp_finsetSum Finset.univ fun i _ ↦ hLp w i
  have hC : MemLp C 2 P := memLp_finsetSum Finset.univ fun i _ ↦ hLp c i
  have hCross : cov[ε x₀, C; P] = c ⬝ᵥ crossCov P ε x x₀ := by
    rw [covariance_comm, covariance_fun_sum_left (hLp c) (hε.memLp x₀)]
    simp only [covariance_const_mul_left, dotProduct, crossCov_apply]
  have hObs : cov[W, C; P] = c ⬝ᵥ (obsCov P ε x *ᵥ w) := by
    rw [covariance_comm, covariance_fun_sum_fun_sum (hLp c) (hLp w)]
    simp only [dotProduct, mulVec, obsCov_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_comm (w j)]
  rw [covariance_fun_sub_left (hε.memLp x₀) hW hC, hCross, hObs, ← dotProduct_sub,
    ← eq_sub_of_add_eq' hμ, dotProduct_mulVec, ← mulVec_transpose, hc', zero_dotProduct]

/-- **Dependence on contrasts only.** Let `ε` and `ε'` be centred second-order residual fields
under finite nonzero measures `P` and `P'`, such that every contrast `c₀ ε(x₀) + ∑ cᵢ ε(xᵢ)`,
`c₀ f(x₀) + 𝐅ᵀc = 0`, has the same variance under both. Then the two fields have the same best
linear unbiased predictors, with the same mean squared errors. -/
theorem isBLUP_iff_of_contrastVariance_eq [IsFiniteMeasure P] [NeZero P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsFiniteMeasure P'] [NeZero P'] {ε' : T → Ω' → ℝ}
    (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0) (hε' : IsSecondOrderField ε' P')
    (hc' : ∀ t, P'[ε' t] = 0)
    (hvar : ∀ (c₀ : ℝ) (c : ι → ℝ), c₀ • f x₀ + (designMatrix f x)ᵀ *ᵥ c = 0 →
      Var[fun ω ↦ c₀ * ε x₀ ω + ∑ i, c i * ε (x i) ω; P] =
        Var[fun ω ↦ c₀ * ε' x₀ ω + ∑ i, c i * ε' (x i) ω; P'])
    (w : ι → ℝ) :
    (IsBLUP P ε f x x₀ w ↔ IsBLUP P' ε' f x x₀ w) ∧
      (IsBLUP P ε f x x₀ w → ∀ β, ukMSE P ε f x x₀ β 0 w = ukMSE P' ε' f x x₀ β 0 w) := by
  -- For weights with `𝐅ᵀv = f(x₀)`, the residual error `ε(x₀) - ∑ vᵢ ε(xᵢ)` is a contrast.
  have hV (v : ι → ℝ) (hv : (designMatrix f x)ᵀ *ᵥ v = f x₀) :
      Var[fun ω ↦ ε x₀ ω - ∑ i, v i * ε (x i) ω; P] =
        Var[fun ω ↦ ε' x₀ ω - ∑ i, v i * ε' (x i) ω; P'] := by
    have h := hvar 1 (-v) (by rw [mulVec_neg, hv, one_smul, add_neg_cancel])
    simpa only [one_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      using h
  have hEq : IsBLUP P ε f x x₀ w ↔ IsBLUP P' ε' f x x₀ w := by
    rw [isBLUP_iff_forall_variance_le hε hc, isBLUP_iff_forall_variance_le hε' hc']
    refine and_congr_right fun hw ↦ forall₂_congr fun v hv ↦ ?_
    rw [hV w hw, hV v hv]
  refine ⟨hEq, fun h β ↦ ?_⟩
  have hw := ((isBLUP_iff_forall_variance_le hε hc w).1 h).1
  rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hw,
    ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P' ε' hw,
    ← variance_sub_sum_eq_affineMSE hε hc, ← variance_sub_sum_eq_affineMSE hε' hc', hV w hw]

end TauCeti
