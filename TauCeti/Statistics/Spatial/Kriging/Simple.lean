/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.Matrix.PosSemidef.Block
public import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
public import TauCeti.MeasureTheory.Integral.Bochner.Finset
public import TauCeti.Probability.RandomField.Basic

/-!
# Simple kriging: best affine prediction from finitely many observations

This file treats the prediction of a square-integrable random variable `ψ` by an affine
combination `c + ∑ wᵢ Yᵢ` of finitely many square-integrable observations, when the means and
covariances are known. For a random field `Z : T → Ω → ℝ` observed at sites `x : ι → T`, with
predictand `Z x₀`, write `𝐊 = obsCov P Z x` for the covariance matrix of the observations,
`𝐤 = crossCov P Z x x₀` for their covariances with the predictand, `k₀ = Var Z(x₀)` and `𝐦` for the
vector of means.

## Main definitions

* `TauCeti.affineMSE P Y ψ c w`: the mean squared error `E(ψ − c − ∑ wᵢ Yᵢ)²`.
* `TauCeti.IsBestAffinePredictor P Y ψ c w`: `c + ∑ wᵢ Yᵢ` has least mean squared error among
  all affine predictors of `ψ`.
* `TauCeti.bestAffineWeights P Y ψ`: a chosen best affine predictor (intercept and weights),
  and `TauCeti.predictionError P Y ψ`: its error `ψ − c − ∑ wᵢ Yᵢ`.
* `TauCeti.obsCov P Z x` and `TauCeti.crossCov P Z x x₀`: the matrix `𝐊` and the vector `𝐤`.

## Main results

* `TauCeti.affineMSE_smul_measure`, `TauCeti.isBestAffinePredictor_smul_measure_iff`: scaling
  the measure scales the mean squared error and, for a positive finite factor, preserves the
  best affine predictors.
* `TauCeti.affineMSE_eq`: `E(Z(x₀) − c − wᵀ𝐙)² = (m(x₀) − c − wᵀ𝐦)² + k₀ − 2wᵀ𝐤 + wᵀ𝐊w`.
* `TauCeti.exists_obsCov_mulVec_eq_crossCov`: `𝐤` lies in the column space of `𝐊`, whatever
  the rank of `𝐊`.
* `TauCeti.isBestAffinePredictor_iff`: `(c, w)` is best if and only if `𝐊w = 𝐤` and
  `c = m(x₀) − wᵀ𝐦`; `TauCeti.isBestAffinePredictor_iff_of_memLp` is the same characterization
  for arbitrary square-integrable observations `Y` and predictand `ψ`.
* `TauCeti.exists_isBestAffinePredictor`, `TauCeti.IsBestAffinePredictor.ae_eq`: a best affine
  predictor exists, and any two agree almost surely, for every covariance matrix;
  `TauCeti.exists_isBestAffinePredictor_of_memLp` gives existence for general `Y` and `ψ`.
* `TauCeti.isBestAffinePredictor_bestAffineWeights`, `TauCeti.integral_predictionError`: the
  chosen predictor is best, and its error has mean zero; under `P` its error has mean square at
  most that of the predictor chosen under any other law (`TauCeti.integral_predictionError_sq_le`).
* `TauCeti.exists_predictionError_eq_add_sum`: for centred variables the error of the chosen
  predictor is a combination `ψ + ∑ cᵢ Yᵢ`.
* `TauCeti.IsBestAffinePredictor.integral_mul_eq_zero`,
  `TauCeti.integral_predictionError_mul`: the normal equations, the error of a best affine
  predictor is orthogonal to every affine combination of the observations; for centred variables
  the intercept is zero (`TauCeti.IsBestAffinePredictor.eq_zero_of_integral_eq_zero`).
* `TauCeti.isBestAffinePredictor_simpleKriging`: for nonsingular `𝐊` the best affine predictor
  is `m(x₀) + 𝐤ᵀ𝐊⁻¹(𝐙 − 𝐦)`, with mean squared error the simple kriging variance
  `k₀ − 𝐤ᵀ𝐊⁻¹𝐤 ≤ k₀`.

Every theorem about mean squared errors assumes square integrability: for a non-integrable
square the Bochner integral is the junk value `0`, and every predictor would be "best".

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §1.2,
  pp. 2–3.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Proposition 1.9,
  p. 43.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman and
  Hall/CRC, 2019, Theorem 2.2, p. 27.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω]

section Covariances

/-- The covariance matrix `𝐊 = (Cov(Z(xᵢ), Z(xⱼ)))ᵢⱼ` of the observations of a field `Z` at the
sites `x`. -/
noncomputable def obsCov (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ cov[Z (x i), Z (x j); P]

/-- The cross-covariance vector `𝐤 = (Cov(Z(xᵢ), Z(x₀)))ᵢ` of the observations of a field `Z` at
the sites `x` with the predictand `Z x₀`. -/
noncomputable def crossCov (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (x₀ : T) : ι → ℝ :=
  fun i ↦ cov[Z (x i), Z x₀; P]

@[simp]
theorem obsCov_apply (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (i j : ι) :
    obsCov P Z x i j = cov[Z (x i), Z (x j); P] :=
  (rfl)

@[simp]
theorem crossCov_apply (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (x₀ : T) (i : ι) :
    crossCov P Z x x₀ i = cov[Z (x i), Z x₀; P] :=
  (rfl)

/-- If the covariance of `Z` is invariant under the translation by `h`, the observation
covariance matrix at the sites `xᵢ + h` is the one at the sites `xᵢ`. -/
theorem obsCov_add_const {G : Type*} [Add G] {P : Measure Ω} {Z : G → Ω → ℝ} {h : G}
    (hcov : ∀ s t, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]) (x : ι → G) :
    obsCov P Z (fun i ↦ x i + h) = obsCov P Z x := by
  ext i j
  simp only [obsCov_apply, hcov]

/-- If the covariance of `Z` is invariant under the translation by `h`, the cross-covariance
vector at the sites `xᵢ + h` and `x₀ + h` is the one at the sites `xᵢ` and `x₀`. -/
theorem crossCov_add_const {G : Type*} [Add G] {P : Measure Ω} {Z : G → Ω → ℝ} {h : G}
    (hcov : ∀ s t, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]) (x : ι → G) (x₀ : G) :
    crossCov P Z (fun i ↦ x i + h) (x₀ + h) = crossCov P Z x x₀ := by
  ext i
  simp only [crossCov_apply, hcov]

/-- The covariance matrix of the observations is symmetric, with no integrability hypothesis. -/
@[simp]
theorem obsCov_transpose (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) :
    (obsCov P Z x)ᵀ = obsCov P Z x :=
  Matrix.ext fun _ _ ↦ covariance_comm _ _

/-- The covariance matrix of the observations of a second-order field is positive
semidefinite. -/
theorem posSemidef_obsCov [Finite ι] {P : Measure Ω} [IsFiniteMeasure P] {Z : T → Ω → ℝ}
    (hZ : IsSecondOrderField Z P) (x : ι → T) : (obsCov P Z x).PosSemidef :=
  posSemidef_covariance fun i ↦ hZ.memLp (x i)

/-- A nonsingular observation covariance matrix of a second-order field is positive definite. -/
theorem posDef_obsCov_of_isUnit_det [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : T → Ω → ℝ} (hZ : IsSecondOrderField Z P) (x : ι → T)
    (hK : IsUnit (obsCov P Z x).det) : (obsCov P Z x).PosDef :=
  (posSemidef_obsCov hZ x).posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hK)

/-- The quadratic form of the covariance matrix at `w` is the variance of `∑ wᵢ Z(xᵢ)`. -/
theorem dotProduct_obsCov_mulVec [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : T → Ω → ℝ} (hZ : IsSecondOrderField Z P) (x : ι → T) (w : ι → ℝ) :
    w ⬝ᵥ obsCov P Z x *ᵥ w = Var[fun ω ↦ ∑ i, w i * Z (x i) ω; P] :=
  (variance_fun_sum_mul (fun i ↦ hZ.memLp (x i)) w).symm

end Covariances

variable [Fintype ι]

/-- The **mean squared error** `E(ψ − c − ∑ wᵢ Yᵢ)²` of the affine predictor `c + ∑ wᵢ Yᵢ` of
`ψ` from the observations `Y`. -/
noncomputable def affineMSE (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ) (w : ι → ℝ) :
    ℝ :=
  ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ^ 2 ∂P

theorem affineMSE_def (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ) (w : ι → ℝ) :
    affineMSE P Y ψ c w = ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ^ 2 ∂P :=
  (rfl)

/-- Scaling the measure by `r` scales the mean squared error by `r` (by `0` for `r = ∞`). -/
theorem affineMSE_smul_measure (r : ENNReal) (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ)
    (w : ι → ℝ) : affineMSE (r • P) Y ψ c w = r.toReal * affineMSE P Y ψ c w := by
  rw [affineMSE_def, affineMSE_def, integral_smul_measure, smul_eq_mul]

/-- `c + ∑ wᵢ Yᵢ` is a **best affine predictor** of `ψ`: its mean squared error is least among
all affine predictors `c' + ∑ w'ᵢ Yᵢ`. -/
def IsBestAffinePredictor (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ) (w : ι → ℝ) :
    Prop :=
  ∀ c' w', affineMSE P Y ψ c w ≤ affineMSE P Y ψ c' w'

theorem isBestAffinePredictor_iff_forall_le {P : Measure Ω} {Y : ι → Ω → ℝ} {ψ : Ω → ℝ}
    {c : ℝ} {w : ι → ℝ} :
    IsBestAffinePredictor P Y ψ c w ↔ ∀ c' w', affineMSE P Y ψ c w ≤ affineMSE P Y ψ c' w' :=
  Iff.rfl

/-- Best affine predictors do not change when the measure is scaled by a positive finite
constant. -/
theorem isBestAffinePredictor_smul_measure_iff {P : Measure Ω} {r : ENNReal} (hr : r ≠ 0)
    (hr' : r ≠ ⊤)
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ} {w : ι → ℝ} :
    IsBestAffinePredictor (r • P) Y ψ c w ↔ IsBestAffinePredictor P Y ψ c w := by
  simp only [isBestAffinePredictor_iff_forall_le, affineMSE_smul_measure]
  exact forall₂_congr fun c' w' ↦ mul_le_mul_iff_right₀ (ENNReal.toReal_pos hr hr')

/-- A chosen best affine predictor of `ψ` from `Y`, as intercept and weights. It is best for
square-integrable `Y` and `ψ` by `isBestAffinePredictor_bestAffineWeights`; the choice is
determined only up to predictors that agree almost surely. -/
noncomputable def bestAffineWeights (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) :
    ℝ × (ι → ℝ) :=
  Classical.epsilon fun p : ℝ × (ι → ℝ) ↦ IsBestAffinePredictor P Y ψ p.1 p.2

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : T → Ω → ℝ} (x : ι → T) (x₀ : T)

/-- **Expansion of the mean squared error** of an affine predictor of `Z x₀` from the
observations `Z (x i)` of a second-order field:
`E(Z(x₀) − c − wᵀ𝐙)² = (m(x₀) − c − wᵀ𝐦)² + k₀ − 2wᵀ𝐤 + wᵀ𝐊w`. -/
theorem affineMSE_eq (hZ : IsSecondOrderField Z P) (c : ℝ) (w : ι → ℝ) :
    affineMSE P (fun i ↦ Z (x i)) (Z x₀) c w =
      (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)]) ^ 2 + Var[Z x₀; P] -
        2 * (w ⬝ᵥ crossCov P Z x x₀) + w ⬝ᵥ (obsCov P Z x *ᵥ w) := by
  have hY : ∀ i, MemLp (Z (x i)) 2 P := fun i ↦ hZ.memLp (x i)
  have hS : MemLp (fun ω ↦ ∑ i, w i * Z (x i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)
  have hD : MemLp (fun ω ↦ Z x₀ ω - ∑ i, w i * Z (x i) ω) 2 P := (hZ.memLp x₀).sub hS
  have he : MemLp (fun ω ↦ Z x₀ ω - c - ∑ i, w i * Z (x i) ω) 2 P :=
    ((hZ.memLp x₀).sub (memLp_const c)).sub hS
  -- The second moment of the error is its variance plus the square of its mean.
  have hmom := variance_eq_sub he
  have hmean := integral_sub_sub_sum_mul (fun i ↦ (hY i).integrable one_le_two)
    ((hZ.memLp x₀).integrable one_le_two) c w
  have hvar : Var[fun ω ↦ Z x₀ ω - c - ∑ i, w i * Z (x i) ω; P] =
      Var[Z x₀; P] - 2 * (w ⬝ᵥ crossCov P Z x x₀) + w ⬝ᵥ (obsCov P Z x *ᵥ w) := by
    have hfun : (fun ω ↦ Z x₀ ω - c - ∑ i, w i * Z (x i) ω) =
        fun ω ↦ (Z x₀ ω - ∑ i, w i * Z (x i) ω) - c := by
      ext ω
      ring
    rw [hfun, variance_sub_const hD.aestronglyMeasurable, variance_fun_sub (hZ.memLp x₀) hS,
      covariance_fun_sum_right (fun i ↦ (hY i).const_mul (w i)) (hZ.memLp x₀),
      dotProduct_obsCov_mulVec hZ]
    simp [covariance_const_mul_left, covariance_comm (Z x₀), dotProduct]
  rw [affineMSE_def]
  simp only [Pi.pow_apply] at hmom
  rw [hmean] at hmom
  linarith

omit [IsProbabilityMeasure P] in
/-- **The mean squared error of a centred field**: for a centred second-order
field `ε` under a finite measure, `E(ε(x₀) − wᵀε)² = k₀ − 2wᵀ𝐤 + wᵀ𝐊w`. -/
theorem affineMSE_zero_eq_of_integral_eq_zero [IsFiniteMeasure P] {ε : T → Ω → ℝ}
    (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    affineMSE P (fun i ↦ ε (x i)) (ε x₀) 0 w =
      Var[ε x₀; P] - 2 * (w ⬝ᵥ crossCov P ε x x₀) + w ⬝ᵥ obsCov P ε x *ᵥ w := by
  have hY : ∀ i, MemLp (ε (x i)) 2 P := fun i ↦ hε.memLp (x i)
  have hS : MemLp (fun ω ↦ ∑ i, w i * ε (x i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)
  have hmean : P[fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω] = 0 := by
    rw [integral_sub ((hε.memLp x₀).integrable one_le_two) (hS.integrable one_le_two),
      integral_sum_mul (fun i ↦ (hY i).integrable one_le_two)]
    simp [hc]
  rw [affineMSE_def]
  simp only [sub_zero]
  rw [← variance_of_integral_eq_zero (X := fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω)
      ((hε.memLp x₀).sub hS).aemeasurable hmean,
    variance_fun_sub (hε.memLp x₀) hS,
    covariance_fun_sum_right (fun i ↦ (hY i).const_mul (w i)) (hε.memLp x₀),
    ← dotProduct_obsCov_mulVec hε]
  simp [covariance_const_mul_left, covariance_comm (ε x₀), dotProduct]

/-- **Completing the square**: if `𝐊v = 𝐤`, the mean squared error of `c + wᵀ𝐙` is
`(m(x₀) − c − wᵀ𝐦)² + (k₀ − vᵀ𝐤) + (w − v)ᵀ𝐊(w − v)`. -/
theorem affineMSE_eq_add_of_obsCov_mulVec_eq (hZ : IsSecondOrderField Z P) {v : ι → ℝ}
    (hv : obsCov P Z x *ᵥ v = crossCov P Z x x₀) (c : ℝ) (w : ι → ℝ) :
    affineMSE P (fun i ↦ Z (x i)) (Z x₀) c w =
      (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)]) ^ 2 + (Var[Z x₀; P] - v ⬝ᵥ crossCov P Z x x₀) +
        (w - v) ⬝ᵥ (obsCov P Z x *ᵥ (w - v)) := by
  -- `vᵀ𝐊w = (𝐊v)ᵀw = 𝐤ᵀw`, by symmetry of `𝐊`.
  have hvw : v ⬝ᵥ (obsCov P Z x *ᵥ w) = w ⬝ᵥ crossCov P Z x x₀ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, obsCov_transpose, hv, dotProduct_comm]
  have hvv : v ⬝ᵥ (obsCov P Z x *ᵥ v) = v ⬝ᵥ crossCov P Z x x₀ := by rw [hv]
  rw [affineMSE_eq x x₀ hZ, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hvw, hvv,
    hv]
  ring

/-- At a solution `v` of `𝐊v = 𝐤`, the affine predictor `m(x₀) + vᵀ(𝐙 − 𝐦)` has mean squared
error `k₀ − vᵀ𝐤`. -/
theorem affineMSE_eq_sub_of_obsCov_mulVec_eq (hZ : IsSecondOrderField Z P) {v : ι → ℝ}
    (hv : obsCov P Z x *ᵥ v = crossCov P Z x x₀) :
    affineMSE P (fun i ↦ Z (x i)) (Z x₀) (P[Z x₀] - v ⬝ᵥ fun i ↦ P[Z (x i)]) v =
      Var[Z x₀; P] - v ⬝ᵥ crossCov P Z x x₀ := by
  rw [affineMSE_eq_add_of_obsCov_mulVec_eq x x₀ hZ hv]
  simp

omit [IsProbabilityMeasure P] in
/-- **The cross-covariance lies in the column space** of the covariance matrix: `𝐊v = 𝐤` has a
solution for every second-order field, whatever the rank of `𝐊`. -/
theorem exists_obsCov_mulVec_eq_crossCov [IsFiniteMeasure P] (hZ : IsSecondOrderField Z P) :
    ∃ v, obsCov P Z x *ᵥ v = crossCov P Z x x₀ := by
  classical
  -- The joint covariance matrix of `(Z(x₀), 𝐙)`, indexed by `Unit ⊕ ι`, is positive
  -- semidefinite; its lower-left block is `𝐤` and its lower-right block is `𝐊`.
  let Y : Unit ⊕ ι → Ω → ℝ := Sum.elim (fun _ ↦ Z x₀) fun i ↦ Z (x i)
  let S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.of fun a b ↦ cov[Y a, Y b; P]
  have hS : S.PosSemidef := posSemidef_covariance
    ((isSecondOrderField_iff.2 fun _ : Unit ↦ hZ.memLp x₀).sumElim
      (isSecondOrderField_iff.2 fun i ↦ hZ.memLp (x i))).memLp
  have h₂₂ : S.toBlocks₂₂ = obsCov P Z x := by
    ext i j
    simp [S, Y, toBlocks₂₂]
  have h₂₁ : S.toBlocks₂₁ *ᵥ (fun _ ↦ 1) = crossCov P Z x x₀ := by
    ext i
    simp [S, Y, toBlocks₂₁, mulVec, dotProduct]
  obtain ⟨y, hy⟩ := hS.range_toEuclideanLin_toBlocks₂₁_le
    (LinearMap.mem_range_self _ (WithLp.toLp 2 fun _ ↦ 1))
  refine ⟨WithLp.ofLp y, ?_⟩
  have := congrArg WithLp.ofLp hy
  simp only [ofLp_toLpLin] at this
  rwa [h₂₂, h₂₁] at this

/-- **Characterization of best affine predictors**: `c + wᵀ𝐙` is a best affine predictor of
`Z x₀` if and only if `𝐊w = 𝐤` and `c = m(x₀) − wᵀ𝐦`. No nonsingularity of `𝐊` is needed. -/
theorem isBestAffinePredictor_iff (hZ : IsSecondOrderField Z P) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w ↔
      obsCov P Z x *ᵥ w = crossCov P Z x x₀ ∧ c = P[Z x₀] - w ⬝ᵥ fun i ↦ P[Z (x i)] := by
  have hq : ∀ u, 0 ≤ u ⬝ᵥ (obsCov P Z x *ᵥ u) := fun u ↦ by
    rw [dotProduct_obsCov_mulVec hZ]
    exact variance_nonneg _ _
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_crossCov x x₀ hZ
    -- Compare with the predictor built from a solution `v` of `𝐊v = 𝐤`: both nonnegative
    -- excess terms in the completed square must vanish.
    have hle := h (P[Z x₀] - v ⬝ᵥ fun i ↦ P[Z (x i)]) v
    rw [affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hv,
      affineMSE_eq_add_of_obsCov_mulVec_eq x x₀ hZ hv] at hle
    have hsq := sq_nonneg (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)])
    have hwv := hq (w - v)
    have hK : (w - v) ⬝ᵥ (obsCov P Z x *ᵥ (w - v)) = 0 := by linarith
    refine ⟨?_, ?_⟩
    · have hK0 := (posSemidef_obsCov hZ x).dotProduct_mulVec_zero_iff.1
        (by rwa [star_trivial])
      rwa [mulVec_sub, sub_eq_zero, hv] at hK0
    · have : (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)]) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this]
  · rintro ⟨hw, rfl⟩ c' w'
    rw [affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hw,
      affineMSE_eq_add_of_obsCov_mulVec_eq x x₀ hZ hw]
    nlinarith [sq_nonneg (P[Z x₀] - c' - w' ⬝ᵥ fun i ↦ P[Z (x i)]), hq (w' - w)]

/-- **A best affine predictor exists** for every second-order field, whatever the rank of the
covariance matrix of the observations. -/
theorem exists_isBestAffinePredictor (hZ : IsSecondOrderField Z P) :
    ∃ c w, IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w := by
  obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_crossCov x x₀ hZ
  exact ⟨_, v, (isBestAffinePredictor_iff x x₀ hZ _ v).2 ⟨hv, rfl⟩⟩

/-- **Uniqueness of the best affine predictor**: any two best affine predictors agree almost
surely, although their weights need not agree when `𝐊` is singular. -/
theorem IsBestAffinePredictor.ae_eq (hZ : IsSecondOrderField Z P) {c c' : ℝ} {w w' : ι → ℝ}
    (h : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w)
    (h' : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c' w') :
    (fun ω ↦ c + ∑ i, w i * Z (x i) ω) =ᵐ[P] fun ω ↦ c' + ∑ i, w' i * Z (x i) ω := by
  obtain ⟨hw, rfl⟩ := (isBestAffinePredictor_iff x x₀ hZ c w).1 h
  obtain ⟨hw', rfl⟩ := (isBestAffinePredictor_iff x x₀ hZ c' w').1 h'
  have hY : ∀ i, MemLp (Z (x i)) 2 P := fun i ↦ hZ.memLp (x i)
  -- `𝐊(w − w') = 0`, so `∑ (wᵢ − w'ᵢ) Z(xᵢ)` has variance `0` and is almost surely its mean.
  have hvar : Var[fun ω ↦ ∑ i, (w - w') i * Z (x i) ω; P] = 0 := by
    rw [← dotProduct_obsCov_mulVec hZ, mulVec_sub, hw, hw', sub_self, dotProduct_zero]
  have hmean := integral_sum_mul (fun i ↦ (hY i).integrable one_le_two) (w - w')
  filter_upwards [ae_eq_integral_of_variance_eq_zero
    (memLp_finsetSum _ fun i _ ↦ (hY i).const_mul ((w - w') i)) hvar] with ω hω
  rw [hmean] at hω
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_dotProduct] at hω
  linarith

/-- **Characterization of best affine predictors** for arbitrary square-integrable observations
`Y` and predictand `ψ`: `c + ∑ wᵢ Yᵢ` is best if and only if `(Cov(Yᵢ, Yⱼ))ᵢⱼ w = (Cov(Yᵢ, ψ))ᵢ`
and `c = E ψ − ∑ wᵢ E Yᵢ`. -/
theorem isBestAffinePredictor_iff_of_memLp {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P Y ψ c w ↔
      obsCov P Y id *ᵥ w = (fun i ↦ cov[Y i, ψ; P]) ∧ c = P[ψ] - w ⬝ᵥ fun i ↦ P[Y i] :=
  -- `(Y, ψ)` is the second-order field `Sum.elim Y (fun _ ↦ ψ)` on `ι ⊕ Unit`, observed at
  -- `Sum.inl` with predictand at `Sum.inr ()`; `Sum.elim` reduces on these constructors.
  isBestAffinePredictor_iff Sum.inl (Sum.inr ())
    ((isSecondOrderField_iff.2 hY).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hψ)) c w

/-- **A best affine predictor exists** for arbitrary square-integrable observations `Y` and
predictand `ψ`. -/
theorem exists_isBestAffinePredictor_of_memLp {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) : ∃ c w, IsBestAffinePredictor P Y ψ c w :=
  -- The same encoding of `(Y, ψ)` as a field on `ι ⊕ Unit` as in
  -- `isBestAffinePredictor_iff_of_memLp`.
  exists_isBestAffinePredictor Sum.inl (Sum.inr ())
    ((isSecondOrderField_iff.2 hY).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hψ))

/-- **The chosen predictor is best**: for square-integrable observations `Y` and predictand
`ψ`, `bestAffineWeights P Y ψ` is a best affine predictor of `ψ`. -/
theorem isBestAffinePredictor_bestAffineWeights {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) :
    IsBestAffinePredictor P Y ψ (bestAffineWeights P Y ψ).1 (bestAffineWeights P Y ψ).2 := by
  obtain ⟨c, w, h⟩ := exists_isBestAffinePredictor_of_memLp hY hψ
  exact Classical.epsilon_spec (p := fun p : ℝ × (ι → ℝ) ↦ IsBestAffinePredictor P Y ψ p.1 p.2)
    ⟨(c, w), h⟩

/-- **Simple kriging**: for a nonsingular covariance matrix `𝐊`, the best affine predictor of
`Z x₀` is `m(x₀) + 𝐤ᵀ𝐊⁻¹(𝐙 − 𝐦)`, and its mean squared error is the simple kriging variance
`k₀ − 𝐤ᵀ𝐊⁻¹𝐤`, which is at most `k₀ = Var Z(x₀)`. -/
theorem isBestAffinePredictor_simpleKriging [DecidableEq ι] (hZ : IsSecondOrderField Z P)
    (hK : IsUnit (obsCov P Z x).det) :
    let K := obsCov P Z x
    let k := crossCov P Z x x₀
    IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀)
        (P[Z x₀] - (K⁻¹ *ᵥ k) ⬝ᵥ fun i ↦ P[Z (x i)]) (K⁻¹ *ᵥ k) ∧
      affineMSE P (fun i ↦ Z (x i)) (Z x₀)
          (P[Z x₀] - (K⁻¹ *ᵥ k) ⬝ᵥ fun i ↦ P[Z (x i)]) (K⁻¹ *ᵥ k) =
        Var[Z x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) ∧
      Var[Z x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) ≤ Var[Z x₀; P] := by
  intro K k
  have hw : K *ᵥ (K⁻¹ *ᵥ k) = k := by rw [mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  have hmse := affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hw
  -- `𝐤ᵀ𝐊⁻¹𝐤 = (𝐊⁻¹𝐤)ᵀ𝐊(𝐊⁻¹𝐤)` is a variance, hence nonnegative.
  have hnonneg : 0 ≤ k ⬝ᵥ (K⁻¹ *ᵥ k) := by
    have := variance_nonneg (fun ω ↦ ∑ i, (K⁻¹ *ᵥ k) i * Z (x i) ω) P
    rwa [← dotProduct_obsCov_mulVec hZ, hw, dotProduct_comm] at this
  refine ⟨(isBestAffinePredictor_iff x x₀ hZ _ _).2 ⟨hw, rfl⟩, ?_, by linarith⟩
  rw [hmse, dotProduct_comm]

/-- The error `ψ − c − ∑ wᵢ Yᵢ` of the chosen best affine predictor `bestAffineWeights P Y ψ`
of `ψ` from `Y`. -/
noncomputable def predictionError (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (ω : Ω) : ℝ :=
  ψ ω - (bestAffineWeights P Y ψ).1 - ∑ i, (bestAffineWeights P Y ψ).2 i * Y i ω

omit [IsProbabilityMeasure P] in
theorem predictionError_apply (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (ω : Ω) :
    predictionError P Y ψ ω =
      ψ ω - (bestAffineWeights P Y ψ).1 - ∑ i, (bestAffineWeights P Y ψ).2 i * Y i ω :=
  (rfl)

omit [IsProbabilityMeasure P] in
/-- Under `P`, the second moment of the prediction error of the predictor chosen under `P'`
is its mean squared error. -/
theorem integral_predictionError_sq (P P' : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) :
    ∫ ω, predictionError P' Y ψ ω ^ 2 ∂P =
      affineMSE P Y ψ (bestAffineWeights P' Y ψ).1 (bestAffineWeights P' Y ψ).2 :=
  (rfl)

/-- The error of the best affine predictor has mean zero. -/
theorem integral_predictionError {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) : ∫ ω, predictionError P Y ψ ω ∂P = 0 := by
  have hc := ((isBestAffinePredictor_iff_of_memLp hY hψ _ _).1
    (isBestAffinePredictor_bestAffineWeights hY hψ)).2
  simp only [predictionError_apply]
  rw [integral_sub_sub_sum_mul (fun i ↦ (hY i).integrable one_le_two)
    (hψ.integrable one_le_two), hc]
  ring

omit [IsProbabilityMeasure P] in
/-- The error of the best affine predictor chosen under any law `P'` is square integrable under
`P`, for observations and predictand that are square integrable under `P`. -/
theorem memLp_predictionError {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (P' : Measure Ω) :
    MemLp (predictionError P' Y ψ) 2 P :=
  memLp_sub_sub_sum_mul hY hψ _ _

omit [IsProbabilityMeasure P] in
/-- **The normal equations of best affine prediction**: the error of a best affine predictor is
orthogonal in `L²` to every affine combination `c' + ∑ uᵢ Yᵢ` of the observations. -/
theorem IsBestAffinePredictor.integral_mul_eq_zero [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    {ψ : Ω → ℝ} {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P Y ψ c w) (hY : ∀ i, MemLp (Y i) 2 P)
    (hψ : MemLp ψ 2 P) (c' : ℝ) (u : ι → ℝ) :
    ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) * (c' + ∑ i, u i * Y i ω) ∂P = 0 := by
  have hd : MemLp (fun ω ↦ c' + ∑ i, u i * Y i ω) 2 P :=
    memLp_const_add_sum_mul hY c' u
  refine (memLp_sub_sub_sum_mul hY hψ c w).integral_mul_eq_zero_of_forall_integral_sq_le hd
    fun t ↦ ?_
  -- Moving along the line is the change of predictor `(c - t c', w - t • u)`.
  refine (h (c - t * c') (w - t • u)).trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- The error of the chosen best affine predictor is orthogonal in `L²` to every affine
combination of the observations. -/
theorem integral_predictionError_mul {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) (c' : ℝ) (u : ι → ℝ) :
    ∫ ω, predictionError P Y ψ ω * (c' + ∑ i, u i * Y i ω) ∂P = 0 :=
  (isBestAffinePredictor_bestAffineWeights hY hψ).integral_mul_eq_zero hY hψ c' u

/-- A best affine predictor of a centred predictand from centred observations has zero
intercept. -/
theorem IsBestAffinePredictor.eq_zero_of_integral_eq_zero {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P Y ψ c w) (hY : ∀ i, MemLp (Y i) 2 P)
    (hψ : MemLp ψ 2 P) (hcY : ∀ i, P[Y i] = 0) (hcψ : P[ψ] = 0) : c = 0 := by
  rw [((isBestAffinePredictor_iff_of_memLp hY hψ c w).1 h).2, hcψ, funext hcY, dotProduct_zero',
    sub_zero]

/-- For a centred predictand and centred observations, the error of the chosen best affine
predictor is `ψ − ∑ wᵢ Yᵢ`, with no intercept. -/
theorem predictionError_apply_of_integral_eq_zero {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (hcY : ∀ i, P[Y i] = 0) (hcψ : P[ψ] = 0) (ω : Ω) :
    predictionError P Y ψ ω = ψ ω - ∑ i, (bestAffineWeights P Y ψ).2 i * Y i ω := by
  rw [predictionError_apply, (isBestAffinePredictor_bestAffineWeights hY
    hψ).eq_zero_of_integral_eq_zero hY hψ hcY hcψ, sub_zero]

/-- **Optimality of the chosen predictor**: under `P`, the error of the chosen best affine
predictor computed under `P` has mean square at most that of the chosen predictor computed under
any other law `P'`. -/
theorem integral_predictionError_sq_le {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) (P' : Measure Ω) :
    ∫ ω, predictionError P Y ψ ω ^ 2 ∂P ≤ ∫ ω, predictionError P' Y ψ ω ^ 2 ∂P := by
  rw [integral_predictionError_sq, integral_predictionError_sq]
  exact isBestAffinePredictor_iff_forall_le.1 (isBestAffinePredictor_bestAffineWeights hY hψ) _ _

/-- For a centred predictand and centred observations, the error of the chosen best affine
predictor is a linear combination `ψ + ∑ cᵢ Yᵢ` of the predictand and the observations. -/
theorem exists_predictionError_eq_add_sum {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (hcY : ∀ i, P[Y i] = 0) (hcψ : P[ψ] = 0) :
    ∃ c : ι → ℝ, ∀ ω, predictionError P Y ψ ω = ψ ω + ∑ i, c i * Y i ω :=
  ⟨-(bestAffineWeights P Y ψ).2, fun ω ↦ by
    simp [predictionError_apply_of_integral_eq_zero hY hψ hcY hcψ, sub_eq_add_neg]⟩

end TauCeti
