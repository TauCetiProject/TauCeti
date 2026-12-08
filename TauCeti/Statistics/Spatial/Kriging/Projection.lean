/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Statistics.Spatial.Kriging.Simple

/-!
# Best affine prediction as an orthogonal projection

Let `c + ∑ wᵢ Yᵢ` be an affine predictor of a square-integrable random variable `ψ` from finitely
many square-integrable observations `Yᵢ` on a probability space. This file gives the geometric
form of the characterization of best affine predictors (`TauCeti.IsBestAffinePredictor`): the
predictor is best exactly when its error is uncorrelated with every observation and has mean
zero, the variance of `ψ` then splits into the variance of the predictor and the mean squared
error, best affine predictors depend linearly on the predictand, and in `L²(P)` the centred best
affine predictor is the orthogonal projection of the centred predictand onto the span of the
centred observations.

## Main results

* `TauCeti.inner_toLp_sub_integral`: the `L²(P)` inner product of two centred square-integrable
  random variables is their covariance.
* `TauCeti.covariance_sub_sub_sum_mul_right`,
  `TauCeti.covariance_sub_sub_sum_mul_eq_crossCov_sub`: the covariance of `X` with the error
  `ψ − c − ∑ wⱼ Yⱼ` is `Cov(X, ψ) − ∑ wⱼ Cov(X, Yⱼ)`; for an observation `X = Z(xᵢ)` of a field
  it is the entry `(𝐤 − 𝐊w)ᵢ`.
* `TauCeti.isBestAffinePredictor_iff_cov_eq_zero`,
  `TauCeti.isBestAffinePredictor_iff_cov_eq_zero_of_memLp`: orthogonality characterization.
* `TauCeti.IsBestAffinePredictor.variance_eq_add`,
  `TauCeti.IsBestAffinePredictor.variance_eq_add_of_memLp`: Pythagoras,
  `Var ψ = Var(∑ wᵢ Yᵢ) + E(ψ − c − ∑ wᵢ Yᵢ)²`.
* `TauCeti.IsBestAffinePredictor.add_smul`: linearity in the predictand, for a finite measure;
  `TauCeti.isBestAffinePredictor_smul_measure_iff`: best affine predictors do not change when the
  measure is scaled.
* `TauCeti.starProjection_span_eq_of_isBestAffinePredictor`,
  `TauCeti.starProjection_span_eq_of_isBestAffinePredictor_of_memLp`: the projection in `L²(P)`.

The forms without `_of_memLp` are stated for a second-order field `Z` observed at sites `x i`
with predictand `Z x₀`; the others for arbitrary square-integrable `Y` and `ψ`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §1.3,
  pp. 4–5.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- In `L²(P)`, the inner product of the centred versions of two square-integrable random
variables is their covariance. -/
theorem inner_toLp_sub_integral [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) :
    ⟪(hX.sub (memLp_const P[X])).toLp, (hY.sub (memLp_const P[Y])).toLp⟫ = cov[X, Y; P] := by
  rw [L2.inner_def, covariance]
  refine integral_congr_ae ?_
  filter_upwards [(hX.sub (memLp_const P[X])).coeFn_toLp,
    (hY.sub (memLp_const P[Y])).coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, Real.inner_apply]

variable [Fintype ι]

/-- Scaling the measure by `r` scales the mean squared error by `r` (by `0` for `r = ∞`). -/
theorem affineMSE_smul_measure (r : ENNReal) (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ)
    (w : ι → ℝ) : affineMSE (r • P) Y ψ c w = r.toReal * affineMSE P Y ψ c w := by
  rw [affineMSE_def, affineMSE_def, integral_smul_measure, smul_eq_mul]

/-- Best affine predictors do not change when the measure is scaled by a positive finite
constant. -/
theorem isBestAffinePredictor_smul_measure_iff {r : ENNReal} (hr : r ≠ 0) (hr' : r ≠ ⊤)
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ} {w : ι → ℝ} :
    IsBestAffinePredictor (r • P) Y ψ c w ↔ IsBestAffinePredictor P Y ψ c w := by
  simp only [isBestAffinePredictor_iff_forall_le, affineMSE_smul_measure]
  exact forall₂_congr fun c' w' ↦ mul_le_mul_iff_right₀ (ENNReal.toReal_pos hr hr')

/-- Linearity in the predictand, on a probability space. -/
private theorem IsBestAffinePredictor.add_smul_of_isProbabilityMeasure [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ ψ' : Ω → ℝ} (hψ : MemLp ψ 2 P) (hψ' : MemLp ψ' 2 P) {c c' : ℝ} {w w' : ι → ℝ}
    (h : IsBestAffinePredictor P Y ψ c w) (h' : IsBestAffinePredictor P Y ψ' c' w') (a b : ℝ) :
    IsBestAffinePredictor P Y (fun ω ↦ a * ψ ω + b * ψ' ω) (a * c + b * c')
      (a • w + b • w') := by
  obtain ⟨hw, rfl⟩ := (isBestAffinePredictor_iff_of_memLp hY hψ c w).1 h
  obtain ⟨hw', rfl⟩ := (isBestAffinePredictor_iff_of_memLp hY hψ' c' w').1 h'
  have ha := hψ.const_mul a
  have hb := hψ'.const_mul b
  refine (isBestAffinePredictor_iff_of_memLp hY (ha.add hb) _ _).2 ⟨?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hw, hw']
    ext i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← covariance_const_mul_right, ← covariance_const_mul_right,
      ← covariance_add_right (hY i) ha hb]
  · rw [integral_add' (ha.integrable one_le_two) (hb.integrable one_le_two), integral_const_mul,
      integral_const_mul, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    ring

/-- **Linearity in the predictand**: for a finite measure, best affine predictors of `ψ` and `ψ'`
from the same observations combine to a best affine predictor of `a ψ + b ψ'`. -/
theorem IsBestAffinePredictor.add_smul [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {ψ ψ' : Ω → ℝ} (hψ : MemLp ψ 2 P) (hψ' : MemLp ψ' 2 P)
    {c c' : ℝ} {w w' : ι → ℝ} (h : IsBestAffinePredictor P Y ψ c w)
    (h' : IsBestAffinePredictor P Y ψ' c' w') (a b : ℝ) :
    IsBestAffinePredictor P Y (fun ω ↦ a * ψ ω + b * ψ' ω) (a * c + b * c')
      (a • w + b • w') := by
  obtain rfl | hP := eq_or_ne P 0
  · refine isBestAffinePredictor_iff_forall_le.2 fun c'' w'' ↦ ?_
    simp only [affineMSE_def, integral_zero_measure, le_refl]
  -- Normalize `P` to a probability measure: this does not change the best affine predictors.
  have : NeZero P := ⟨hP⟩
  have hr : (P Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P Set.univ)
  have hr' : (P Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (NeZero.ne _)
  rw [← isBestAffinePredictor_smul_measure_iff hr hr'] at h h' ⊢
  exact h.add_smul_of_isProbabilityMeasure (fun i ↦ (hY i).smul_measure hr')
    (hψ.smul_measure hr') (hψ'.smul_measure hr') h' a b

/-- The covariance of `X` with the error `ψ − c − ∑ wⱼ Yⱼ` of an affine predictor is
`Cov(X, ψ) − ∑ wⱼ Cov(X, Yⱼ)`. -/
theorem covariance_sub_sub_sum_mul_right [IsProbabilityMeasure P] {X ψ : Ω → ℝ}
    {Y : ι → Ω → ℝ} (hX : MemLp X 2 P) (hψ : MemLp ψ 2 P) (hY : ∀ j, MemLp (Y j) 2 P) (c : ℝ)
    (w : ι → ℝ) :
    cov[X, fun ω ↦ ψ ω - c - ∑ j, w j * Y j ω; P] = cov[X, ψ; P] - ∑ j, w j * cov[X, Y j; P] := by
  have hS : MemLp (fun ω ↦ ∑ j, w j * Y j ω) 2 P :=
    memLp_finsetSum _ fun j _ ↦ (hY j).const_mul (w j)
  have hψc : MemLp (fun ω ↦ ψ ω - c) 2 P := hψ.sub (memLp_const c)
  rw [covariance_fun_sub_right hX hψc hS,
    covariance_fun_sum_right (fun j ↦ (hY j).const_mul (w j)) hX]
  simp only [covariance_const_mul_right]
  rw [← covariance_sub_const_right (hψ.integrable one_le_two) c]

variable [IsProbabilityMeasure P] {Z : T → Ω → ℝ} (x : ι → T) (x₀ : T)

/-- The covariance of an observation with the error of an affine predictor is the corresponding
entry of `𝐤 − 𝐊w`. -/
theorem covariance_sub_sub_sum_mul_eq_crossCov_sub (hZ : IsSecondOrderField Z P) (c : ℝ)
    (w : ι → ℝ) (i : ι) :
    cov[Z (x i), fun ω ↦ Z x₀ ω - c - ∑ j, w j * Z (x j) ω; P] =
      crossCov P Z x x₀ i - (obsCov P Z x *ᵥ w) i := by
  rw [covariance_sub_sub_sum_mul_right (hZ.memLp (x i)) (hZ.memLp x₀) fun j ↦ hZ.memLp (x j),
    crossCov_apply, mulVec, dotProduct_comm, dotProduct]
  simp only [obsCov_apply]

/-- **Orthogonality characterization of best affine predictors**: `c + ∑ wⱼ Z(xⱼ)` is a best
affine predictor of `Z x₀` if and only if its error is uncorrelated with every observation and
`c = m(x₀) − wᵀ𝐦`. -/
theorem isBestAffinePredictor_iff_cov_eq_zero (hZ : IsSecondOrderField Z P) (c : ℝ)
    (w : ι → ℝ) :
    IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w ↔
      (∀ i, cov[Z (x i), fun ω ↦ Z x₀ ω - c - ∑ j, w j * Z (x j) ω; P] = 0) ∧
        c = P[Z x₀] - w ⬝ᵥ fun i ↦ P[Z (x i)] := by
  rw [isBestAffinePredictor_iff x x₀ hZ, funext_iff]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [covariance_sub_sub_sum_mul_eq_crossCov_sub x x₀ hZ, sub_eq_zero, eq_comm]

/-- **Orthogonality characterization of best affine predictors** for arbitrary square-integrable
observations `Y` and predictand `ψ`: `c + ∑ wⱼ Yⱼ` is best if and only if its error is
uncorrelated with every `Yᵢ` and `c = E ψ − ∑ wᵢ E Yᵢ`. -/
theorem isBestAffinePredictor_iff_cov_eq_zero_of_memLp {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P Y ψ c w ↔
      (∀ i, cov[Y i, fun ω ↦ ψ ω - c - ∑ j, w j * Y j ω; P] = 0) ∧
        c = P[ψ] - w ⬝ᵥ fun i ↦ P[Y i] :=
  -- `(Y, ψ)` is the second-order field `Sum.elim Y (fun _ ↦ ψ)` on `ι ⊕ Unit`, observed at
  -- `Sum.inl` with predictand at `Sum.inr ()`; `Sum.elim` reduces on these constructors.
  isBestAffinePredictor_iff_cov_eq_zero Sum.inl (Sum.inr ())
    ((isSecondOrderField_iff.2 hY).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hψ)) c w

/-- **Pythagoras for best affine prediction**: for a best affine predictor `c + ∑ wᵢ Z(xᵢ)` of
`Z x₀`, the variance of `Z x₀` is the variance of the predictor plus the mean squared error. -/
theorem IsBestAffinePredictor.variance_eq_add (hZ : IsSecondOrderField Z P) {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w) :
    Var[Z x₀; P] = Var[fun ω ↦ ∑ i, w i * Z (x i) ω; P] +
      affineMSE P (fun i ↦ Z (x i)) (Z x₀) c w := by
  obtain ⟨hw, rfl⟩ := (isBestAffinePredictor_iff x x₀ hZ c w).1 h
  rw [affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hw, ← dotProduct_obsCov_mulVec hZ, hw,
    add_sub_cancel]

/-- **Pythagoras for best affine prediction**, for arbitrary square-integrable observations `Y`
and predictand `ψ`. -/
theorem IsBestAffinePredictor.variance_eq_add_of_memLp {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) {c : ℝ} {w : ι → ℝ}
    (h : IsBestAffinePredictor P Y ψ c w) :
    Var[ψ; P] = Var[fun ω ↦ ∑ i, w i * Y i ω; P] + affineMSE P Y ψ c w :=
  -- The same encoding of `(Y, ψ)` as a field on `ι ⊕ Unit` as in
  -- `isBestAffinePredictor_iff_cov_eq_zero_of_memLp`.
  IsBestAffinePredictor.variance_eq_add Sum.inl (Sum.inr ())
    ((isSecondOrderField_iff.2 hY).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hψ)) h

/-- **The best affine predictor is an orthogonal projection**, for arbitrary square-integrable
observations `Y` and predictand `ψ`: in `L²(P)`, the projection of the centred predictand
`ψ − E ψ` onto the span of the centred observations `Yᵢ − E Yᵢ` is the centred best affine
predictor `∑ wᵢ (Yᵢ − E Yᵢ)`. -/
theorem starProjection_span_eq_of_isBestAffinePredictor_of_memLp {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) {c : ℝ} {w : ι → ℝ}
    (h : IsBestAffinePredictor P Y ψ c w) :
    (LinearMap.range (Fintype.linearCombination ℝ
        fun i ↦ ((hY i).sub (memLp_const P[Y i])).toLp)).starProjection
      ((hψ.sub (memLp_const P[ψ])).toLp) =
      ∑ i, w i • ((hY i).sub (memLp_const P[Y i])).toLp := by
  have hw := ((isBestAffinePredictor_iff_of_memLp hY hψ c w).1 h).1
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨w, ?_⟩ ?_
  · rw [Fintype.linearCombination_apply]
  · rintro _ ⟨v, rfl⟩
    rw [Fintype.linearCombination_apply, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : ∑ i, w i * cov[Y i, Y j; P] = cov[ψ, Y j; P] := by
      have h := congrFun hw j
      rw [mulVec, dotProduct_comm, dotProduct] at h
      simp only [obsCov_apply, id_eq] at h
      rw [covariance_comm ψ, ← h]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [covariance_comm]
    rw [inner_smul_right, inner_sub_left, sum_inner, inner_toLp_sub_integral hψ (hY j)]
    simp only [inner_smul_left, inner_toLp_sub_integral (hY _) (hY j), conj_trivial]
    rw [hj, sub_self, mul_zero]

/-- **The best affine predictor is an orthogonal projection**: in `L²(P)`, the projection of the
centred predictand `Z(x₀) − m(x₀)` onto the span of the centred observations `Z(xᵢ) − m(xᵢ)` is
the centred best affine predictor `∑ wᵢ (Z(xᵢ) − m(xᵢ))`. The span is the range of
`Fintype.linearCombination`. -/
theorem starProjection_span_eq_of_isBestAffinePredictor (hZ : IsSecondOrderField Z P) {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w) :
    let e : T → Lp ℝ 2 P := fun t ↦ ((hZ.memLp t).sub (memLp_const P[Z t])).toLp
    (LinearMap.range (Fintype.linearCombination ℝ fun i ↦ e (x i))).starProjection (e x₀) =
      ∑ i, w i • e (x i) :=
  starProjection_span_eq_of_isBestAffinePredictor_of_memLp (fun i ↦ hZ.memLp (x i))
    (hZ.memLp x₀) h

end TauCeti
