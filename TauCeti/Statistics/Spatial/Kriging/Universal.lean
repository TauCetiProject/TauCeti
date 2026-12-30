/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.Data.Matrix.DotProduct
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul

/-!
# Universal kriging: best linear unbiased prediction

This file treats the prediction of a random field with an unknown linear trend. The field is
`Z_β(t) = f(t) ⬝ β + ε(t)`, with known regressors `f : T → Fin p → ℝ`, an unknown parameter
`β : Fin p → ℝ` and a residual field `ε`. From the observations `Z_β(xᵢ)`
at the sites `x : ι → T` one predicts `Z_β(x₀)` by an affine combination `c + ∑ wᵢ Z_β(xᵢ)`.
Write `𝐅 = designMatrix f x` for the matrix with rows `f(xᵢ)`, `𝐊 = obsCov P ε x` for the
covariance matrix of the residuals at the sites, and `𝐤 = crossCov P ε x x₀` for their
covariances with `ε(x₀)`.

## Main definitions

* `TauCeti.designMatrix f x`: the design matrix `𝐅`.
* `TauCeti.ukMSE P ε f x x₀ β c w`: the mean squared error at the parameter `β` of the
  predictor `c + ∑ wᵢ Z_β(xᵢ)`.
* `TauCeti.IsUnbiasedPredictor P ε f x x₀ c w`: the error of `c + ∑ wᵢ Z_β(xᵢ)` has mean zero
  for every `β`.
* `TauCeti.IsBLUP P ε f x x₀ w`: `∑ wᵢ Z_β(xᵢ)` is unbiased and has, for every `β`, least mean
  squared error among the unbiased affine predictors.
* `TauCeti.blupWeights P ε f x x₀`: a chosen best linear unbiased predictor.

## Main results

* `TauCeti.isUnbiasedPredictor_iff_of_integrable` characterizes unbiasedness for
  integrable residuals without assuming centring. The weights reproduce the regressors and
  the intercept compensates for the difference in residual integrals.
* `TauCeti.isUnbiasedPredictor_one_iff` specializes this criterion to ordinary kriging. With
  a single constant regressor equal to one and a constant residual integral, unbiasedness
  is equivalent to a zero intercept and weights summing to one.
* `TauCeti.isUnbiasedPredictor_iff` treats centred second-order residuals. The predictor
  `c + wᵀ𝐙` is unbiased if and only if `c = 0` and `𝐅ᵀw = f(x₀)`.
  `TauCeti.isUnbiasedPredictor_iff_of_integrable_of_integral_eq_zero` gives the same criterion
  for integrable centred residuals.
* `TauCeti.exists_isUnbiasedPredictor_iff` applies to integrable residuals without centring.
  An unbiased affine predictor exists if and only if `f(x₀)` lies in the column space of `𝐅ᵀ`.
* `TauCeti.transpose_designMatrix_mulVec`: `𝐅ᵀw = ∑ wᵢ f(xᵢ)`.
* `TauCeti.ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq`: for weights with
  `𝐅ᵀw = f(x₀)` the mean squared error does not depend on `β`.
* `TauCeti.isBLUP_iff`: `w` gives a best linear unbiased predictor if and only if the bordered
  kriging system `𝐊w + 𝐅μ = 𝐤`, `𝐅ᵀw = f(x₀)` has a solution `μ`;
  `TauCeti.isBLUP_iff_isMinOn` is the variational form.
* `TauCeti.exists_krigingSystem`: the kriging system is solvable whenever `f(x₀)` lies in the
  column space of `𝐅ᵀ`, whatever the ranks of `𝐊` and `𝐅`.
* `TauCeti.isBLUP_of_krigingSystem`: every solution of the kriging system gives a best linear
  unbiased predictor, also under the zero measure; `TauCeti.ukMSE_eq_of_krigingSystem`: its mean
  squared error is `k₀ − wᵀ𝐤 − μᵀf(x₀)`.
* `TauCeti.isBLUP_blupWeights`: under a finite measure with a centred second-order residual
  field, the chosen weights are best whenever `f(x₀)` lies in the column space of `𝐅ᵀ`.
* `TauCeti.IsBLUP.ae_eq`: under a finite measure with a second-order residual field, any two
  best linear unbiased predictors agree almost surely for every `β`.

The unbiasedness criteria assume a finite nonzero measure and an integrable residual field.
The kriging-system theorems assume a finite measure and a second-order residual
field, with centring and a nonzero measure where stated. The algebraic identities for `ukMSE` impose
no measure or integrability assumptions. A probability measure is the case of interest; for a
non-integrable square the Bochner integral is the junk value `0`.

The definitions and the statements follow `MSSS/Geostatistics/Kriging.lean` of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>): `designMatrix`, `ukMSE`,
`IsUnbiasedPredictor`, `IsBLUP`, `blupWeights`, `isUnbiasedPredictor_iff`,
`exists_isUnbiasedPredictor_iff`, `isBLUP_iff`, `exists_krigingSystem`, `IsBLUP.ae_eq` and
`ukMSE_eq_of_krigingSystem` (the same name there, with the opposite multiplier sign). The
proofs of the unbiasedness criterion and of the kriging system are adapted from there.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §1.5, (8), p. 7, and (9), p. 8.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, Proposition 1.10, p. 44.
* J.-P. Chilès, P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, (3.17), p. 164.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] {p : ℕ}

section Design

/-- The **design matrix** `𝐅` of the regressors `f` at the sites `x`: its rows are the vectors
`f(xᵢ)`. -/
def designMatrix (f : T → Fin p → ℝ) (x : ι → T) : Matrix ι (Fin p) ℝ :=
  Matrix.of fun i j ↦ f (x i) j

@[simp]
theorem designMatrix_apply (f : T → Fin p → ℝ) (x : ι → T) (i : ι) (j : Fin p) :
    designMatrix f x i j = f (x i) j :=
  (rfl)

/-- If `f(t + h) = M f(t)`, the design matrix at the sites `xᵢ + h` is `𝐅Mᵀ`. -/
theorem designMatrix_add_const {G : Type*} [Add G] {f : G → Fin p → ℝ} {h : G}
    {M : Matrix (Fin p) (Fin p) ℝ} (hf : ∀ t, f (t + h) = M *ᵥ f t) (x : ι → G) :
    designMatrix f (fun i ↦ x i + h) = designMatrix f x * Mᵀ := by
  ext i j
  simp only [designMatrix_apply, hf, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The design matrix sends a trend parameter `β` to the trend values `f(xᵢ) ⬝ β` at the
sites. -/
@[simp]
theorem designMatrix_mulVec (f : T → Fin p → ℝ) (x : ι → T) (β : Fin p → ℝ) :
    designMatrix f x *ᵥ β = fun i ↦ f (x i) ⬝ᵥ β := by
  ext i
  simp only [mulVec, dotProduct, designMatrix_apply]

/-- `(𝐅ᵀw) ⬝ β = ∑ wᵢ (f(xᵢ) ⬝ β)`: the trend of the linear predictor with weights `w`. -/
theorem transpose_designMatrix_mulVec_dotProduct [Fintype ι] (f : T → Fin p → ℝ) (x : ι → T)
    (w : ι → ℝ) (β : Fin p → ℝ) :
    ((designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β = ∑ i, w i * (f (x i) ⬝ᵥ β) := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, designMatrix_mulVec, dotProduct]

/-- `𝐅ᵀw = ∑ wᵢ f(xᵢ)`: the transposed design matrix sends weights to the weighted sum of the
regressor values at the sites. -/
theorem transpose_designMatrix_mulVec [Fintype ι] (f : T → Fin p → ℝ) (x : ι → T) (w : ι → ℝ) :
    (designMatrix f x)ᵀ *ᵥ w = ∑ i, w i • f (x i) := by
  rw [mulVec_transpose]
  ext j
  simp only [vecMul, dotProduct, designMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Design

variable [Fintype ι]

/-- The **mean squared error**, at the trend parameter `β`, of the affine predictor
`c + ∑ wᵢ Z_β(xᵢ)` of `Z_β(x₀)`, where `Z_β(t) = f(t) ⬝ β + ε(t)`. -/
noncomputable def ukMSE (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) : ℝ :=
  ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ^ 2 ∂P

theorem ukMSE_def (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ukMSE P ε f x x₀ β c w =
      ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ^ 2 ∂P :=
  (rfl)

/-- `ukMSE` is the mean squared error `affineMSE` of an affine predictor of `Z_β(x₀)` from the
observations `Z_β(xᵢ)`, where `Z_β(t) = f(t) ⬝ β + ε(t)`. -/
theorem ukMSE_eq_affineMSE (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ukMSE P ε f x x₀ β c w =
      affineMSE P (fun i ω ↦ f (x i) ⬝ᵥ β + ε (x i) ω) (fun ω ↦ f x₀ ⬝ᵥ β + ε x₀ ω) c w := by
  rw [ukMSE_def, affineMSE_def]

/-- The affine predictor `c + ∑ wᵢ Z_β(xᵢ)` of `Z_β(x₀)` is **unbiased**: its error has mean
zero for every trend parameter `β`. -/
def IsUnbiasedPredictor (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) (c : ℝ) (w : ι → ℝ) : Prop :=
  ∀ β : Fin p → ℝ,
    ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P = 0

theorem isUnbiasedPredictor_iff_forall_integral_eq_zero {P : Measure Ω} {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} {x : ι → T} {x₀ : T} {c : ℝ} {w : ι → ℝ} :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ ∀ β : Fin p → ℝ,
      ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P = 0 :=
  Iff.rfl

/-- `∑ wᵢ Z_β(xᵢ)` is a **best linear unbiased predictor** of `Z_β(x₀)`: it is unbiased and, for
every `β`, its mean squared error is least among the unbiased affine predictors. -/
def IsBLUP (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    (w : ι → ℝ) : Prop :=
  IsUnbiasedPredictor P ε f x x₀ 0 w ∧ ∀ c' w', IsUnbiasedPredictor P ε f x x₀ c' w' →
    ∀ β, ukMSE P ε f x x₀ β 0 w ≤ ukMSE P ε f x x₀ β c' w'

theorem isBLUP_iff_isUnbiasedPredictor_and_forall_le {P : Measure Ω} {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} {x : ι → T} {x₀ : T} {w : ι → ℝ} :
    IsBLUP P ε f x x₀ w ↔ IsUnbiasedPredictor P ε f x x₀ 0 w ∧
      ∀ c' w', IsUnbiasedPredictor P ε f x x₀ c' w' →
        ∀ β, ukMSE P ε f x x₀ β 0 w ≤ ukMSE P ε f x x₀ β c' w' :=
  Iff.rfl

/-- A best linear unbiased predictor is unbiased. -/
theorem IsBLUP.isUnbiasedPredictor {P : Measure Ω} {ε : T → Ω → ℝ} {f : T → Fin p → ℝ}
    {x : ι → T} {x₀ : T} {w : ι → ℝ} (h : IsBLUP P ε f x x₀ w) :
    IsUnbiasedPredictor P ε f x x₀ 0 w :=
  h.1

/-- A best linear unbiased predictor has, at every `β`, mean squared error at most that of any
unbiased affine predictor. -/
theorem IsBLUP.ukMSE_le {P : Measure Ω} {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} {x : ι → T}
    {x₀ : T} {w : ι → ℝ} (h : IsBLUP P ε f x x₀ w) {c' : ℝ} {w' : ι → ℝ}
    (h' : IsUnbiasedPredictor P ε f x x₀ c' w') (β : Fin p → ℝ) :
    ukMSE P ε f x x₀ β 0 w ≤ ukMSE P ε f x x₀ β c' w' :=
  h.2 c' w' h' β

/-- A chosen best linear unbiased predictor of `Z_β(x₀)` (its weights). By `isBLUP_blupWeights`,
it is one for a centred second-order residual field under a finite measure whenever `f(x₀)`
lies in the column space of `𝐅ᵀ`; otherwise it is an arbitrary vector. -/
noncomputable def blupWeights (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) : ι → ℝ :=
  Classical.epsilon fun w ↦ IsBLUP P ε f x x₀ w

theorem blupWeights_def (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) : blupWeights P ε f x x₀ = Classical.epsilon fun w ↦ IsBLUP P ε f x x₀ w :=
  (rfl)

variable {P : Measure Ω} {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} (x : ι → T) (x₀ : T)

/-! ### The prediction error -/

omit [MeasurableSpace Ω] in
/-- The error of the affine predictor `c + ∑ wᵢ Z_β(xᵢ)` is the constant
`(f(x₀) − 𝐅ᵀw) ⬝ β − c` plus the error `ε(x₀) − ∑ wᵢ ε(xᵢ)` of the residual field. -/
private theorem ukError_eq (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) (ω : Ω) :
    f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω) =
      ((f x₀ - (designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β - c) + (ε x₀ ω - ∑ i, w i * ε (x i) ω) := by
  rw [sub_dotProduct, transpose_designMatrix_mulVec_dotProduct]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The error of an affine predictor is square integrable for a second-order residual field
and a finite measure. -/
private theorem memLp_ukError [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    MemLp (fun ω ↦ f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) 2 P :=
  (((memLp_const _).add (hε.memLp x₀)).sub (memLp_const c)).sub
    (memLp_finsetSum _ fun i _ ↦ ((memLp_const _).add (hε.memLp (x i))).const_mul (w i))

/-- The integrated prediction error splits into trend and residual terms. -/
private theorem integral_ukError [IsFiniteMeasure P] (hε : ∀ t, Integrable (ε t) P)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P =
      P.real Set.univ * ((f x₀ - (designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β - c) +
        (P[ε x₀] - w ⬝ᵥ (fun i ↦ P[ε (x i)])) := by
  have hS : Integrable (fun ω ↦ ∑ i, w i * ε (x i) ω) P :=
    integrable_finsetSum _ fun i _ ↦ (hε (x i)).const_mul (w i)
  have hE : Integrable (fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω) P := (hε x₀).sub hS
  simp only [ukError_eq]
  rw [integral_add (integrable_const _) hE, integral_const, integral_sub (hε x₀) hS,
    integral_sum_mul (fun i ↦ hε (x i)) w, smul_eq_mul]

/-! ### Unbiasedness -/

/-- For integrable residuals, possibly non-centred, `c + ∑ wᵢ Z_β(xᵢ)` predicts `Z_β(x₀)`
without bias for every `β` if and only if `𝐅ᵀw = f(x₀)` and
`P(Ω) c = P[ε(x₀)] − ∑ wᵢ P[ε(xᵢ)]`. -/
theorem isUnbiasedPredictor_iff_of_integrable [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ (designMatrix f x)ᵀ *ᵥ w = f x₀ ∧
      P.real Set.univ * c = P[ε x₀] - w ⬝ᵥ (fun i ↦ P[ε (x i)]) := by
  simp only [isUnbiasedPredictor_iff_forall_integral_eq_zero, integral_ukError x x₀ hε]
  constructor
  · intro h
    have hc := h 0
    simp only [dotProduct_zero, zero_sub, mul_neg, neg_add_eq_zero] at hc
    refine ⟨(sub_eq_zero.mp (dotProduct_eq_zero _ fun β ↦ ?_)).symm, hc⟩
    have hβ := h β
    rw [mul_sub, ← hc, sub_add_cancel] at hβ
    exact (mul_eq_zero.mp hβ).resolve_left measureReal_univ_ne_zero
  · rintro ⟨hw, hc⟩ β
    simp [hw, ← hc]

/-- With the single constant regressor, reproducing the design means the weights sum to one. -/
@[simp]
theorem transpose_designMatrix_one_mulVec_eq_one_iff (w : ι → ℝ) :
    (designMatrix (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x)ᵀ *ᵥ w = (fun _ ↦ 1) ↔
      ∑ i, w i = 1 := by
  rw [transpose_designMatrix_mulVec, funext_iff]
  simp [Finset.sum_apply]

/-- In the model `Z_β(t) = β + ε(t)` with constant residual integral, the same coefficients
`c, w` predict `Z_β(x₀)` without bias for every `β` iff `c = 0` and the weights sum to one. -/
theorem isUnbiasedPredictor_one_iff [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (hm : ∀ s t, P[ε s] = P[ε t]) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ c w ↔
      c = 0 ∧ ∑ i, w i = 1 := by
  rw [isUnbiasedPredictor_iff_of_integrable x x₀ hε,
    transpose_designMatrix_one_mulVec_eq_one_iff, @and_comm (c = 0) _]
  refine and_congr_right fun hw ↦ ?_
  simp [hm _ x₀, hw, measureReal_univ_ne_zero]

/-- **Unbiasedness** for an integrable centred residual field: `c + ∑ wᵢ Z_β(xᵢ)` is an
unbiased predictor of `Z_β(x₀)` if and only if `c = 0` and `𝐅ᵀw = f(x₀)`. -/
theorem isUnbiasedPredictor_iff_of_integrable_of_integral_eq_zero [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (hc : ∀ t, P[ε t] = 0) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ c = 0 ∧ (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  rw [isUnbiasedPredictor_iff_of_integrable x x₀ hε, and_comm]
  simp [hc, measureReal_univ_ne_zero]

/-- **Unbiasedness**: for a centred second-order residual field, `c + ∑ wᵢ Z_β(xᵢ)` is an
unbiased predictor of `Z_β(x₀)` if and only if `c = 0` and `𝐅ᵀw = f(x₀)`. -/
theorem isUnbiasedPredictor_iff [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ c = 0 ∧ (designMatrix f x)ᵀ *ᵥ w = f x₀ :=
  isUnbiasedPredictor_iff_of_integrable_of_integral_eq_zero x x₀
    (fun t ↦ (hε.memLp t).integrable one_le_two) hc c w

/-- For integrable residuals, an unbiased affine predictor exists if and only if `f(x₀)`
lies in the column space of `𝐅ᵀ`. The intercept can compensate for nonzero residual means. -/
theorem exists_isUnbiasedPredictor_iff [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) :
    (∃ c w, IsUnbiasedPredictor P ε f x x₀ c w) ↔ ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  simp only [isUnbiasedPredictor_iff_of_integrable x x₀ hε]
  constructor
  · rintro ⟨_, w, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨(P[ε x₀] - w ⬝ᵥ (fun i ↦ P[ε (x i)])) / P.real Set.univ, w, hw,
      mul_div_cancel₀ _ measureReal_univ_ne_zero⟩

/-! ### The mean squared error of unbiased weights -/

variable {x x₀} in
/-- For weights with `𝐅ᵀw = f(x₀)` the mean squared error of `∑ wᵢ Z_β(xᵢ)` does not depend on
`β`: it is the mean squared error of `∑ wᵢ ε(xᵢ)` as a predictor of `ε(x₀)`. -/
theorem ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq (P : Measure Ω) (ε : T → Ω → ℝ)
    {w : ι → ℝ} (hw : (designMatrix f x)ᵀ *ᵥ w = f x₀) (β : Fin p → ℝ) :
    ukMSE P ε f x x₀ β 0 w = affineMSE P (fun i ↦ ε (x i)) (ε x₀) 0 w := by
  rw [ukMSE_def, affineMSE_def]
  simp only [ukError_eq]
  simp only [hw, sub_self, zero_dotProduct, sub_zero, zero_add]

/-- Suppose `c + ∑ vᵢ Z_β(xᵢ)` is unbiased for every `β` if and only if `c = 0` and `v` is
feasible. Suppose also that for feasible `v` and zero intercept the mean squared error equals
`obj v` for every `β`. Then `w` gives a best linear unbiased predictor if and only if `w` is
feasible and minimizes `obj` over the feasible weights. -/
theorem isBLUP_iff_isMinOn_of_ukMSE_eq {feasible : (ι → ℝ) → Prop} {obj : (ι → ℝ) → ℝ}
    (hu : ∀ c v, IsUnbiasedPredictor P ε f x x₀ c v ↔ c = 0 ∧ feasible v)
    (hmse : ∀ v, feasible v → ∀ β, ukMSE P ε f x x₀ β 0 v = obj v) (w : ι → ℝ) :
    IsBLUP P ε f x x₀ w ↔ feasible w ∧ IsMinOn obj {v | feasible v} w := by
  simp only [isBLUP_iff_isUnbiasedPredictor_and_forall_le, hu, true_and,
    isMinOn_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hmin⟩
    refine ⟨hw, fun v hv ↦ ?_⟩
    simpa only [hmse w hw, hmse v hv] using hmin 0 v ⟨rfl, hv⟩ 0
  · rintro ⟨hw, hmin⟩
    refine ⟨hw, ?_⟩
    rintro _ v ⟨rfl, hv⟩ β
    rw [hmse w hw, hmse v hv]
    exact hmin v hv

/-! ### The kriging system -/

/-- For a centred second-order residual field, `w` gives a best linear unbiased predictor if and
only if `𝐅ᵀw = f(x₀)` and `w` minimizes `v ↦ vᵀ𝐊v − 2vᵀ𝐤` on the affine set `𝐅ᵀv = f(x₀)`. -/
theorem isBLUP_iff_isMinOn [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    IsBLUP P ε f x x₀ w ↔ (designMatrix f x)ᵀ *ᵥ w = f x₀ ∧
      IsMinOn (fun v ↦ v ⬝ᵥ obsCov P ε x *ᵥ v - 2 * (v ⬝ᵥ crossCov P ε x x₀))
        {v | (designMatrix f x)ᵀ *ᵥ v = f x₀} w := by
  have hR (v : ι → ℝ) (hv : (designMatrix f x)ᵀ *ᵥ v = f x₀) (β : Fin p → ℝ) :
      ukMSE P ε f x x₀ β 0 v =
        Var[ε x₀; P] + (v ⬝ᵥ obsCov P ε x *ᵥ v - 2 * (v ⬝ᵥ crossCov P ε x x₀)) := by
    rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hv β,
      affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc]
    ring
  rw [isBLUP_iff_isMinOn_of_ukMSE_eq x x₀ (isUnbiasedPredictor_iff x x₀ hε hc) hR]
  simp only [isMinOn_iff, add_le_add_iff_left]

/-- **The kriging system**: for a centred second-order residual field, `w` gives a best linear
unbiased predictor if and only if the bordered system `𝐊w + 𝐅μ = 𝐤`, `𝐅ᵀw = f(x₀)` has a
solution `μ`. No assumption is made on the ranks of `𝐊` and `𝐅`. -/
theorem isBLUP_iff [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    IsBLUP P ε f x x₀ w ↔ ∃ μ : Fin p → ℝ,
      obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀ ∧
        (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  rw [isBLUP_iff_isMinOn x x₀ hε hc]
  constructor
  · rintro ⟨hw, hmin⟩
    obtain ⟨μ, hμ⟩ := ((posSemidef_obsCov hε x).isMinOn_dotProduct_mulVec_sub_iff
      (designMatrix f x) (crossCov P ε x x₀) hw).1 hmin
    exact ⟨μ, hμ, hw⟩
  · rintro ⟨μ, hμ, hw⟩
    exact ⟨hw, ((posSemidef_obsCov hε x).isMinOn_dotProduct_mulVec_sub_iff
      (designMatrix f x) (crossCov P ε x x₀) hw).2 ⟨μ, hμ⟩⟩

/-- **Solvability of the kriging system**: for a second-order residual field the bordered
system `𝐊w + 𝐅μ = 𝐤`, `𝐅ᵀw = f(x₀)` has a solution whenever `f(x₀)` lies in the column space of
`𝐅ᵀ`, whatever the ranks of `𝐊` and `𝐅`. -/
theorem exists_krigingSystem [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hex : ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀) :
    ∃ (w : ι → ℝ) (μ : Fin p → ℝ),
      obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀ ∧
        (designMatrix f x)ᵀ *ᵥ w = f x₀ :=
  (posSemidef_obsCov hε x).exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq
    (designMatrix f x) (exists_obsCov_mulVec_eq_crossCov x x₀ hε) hex

/-- **Solutions of the kriging system are best**: for a centred second-order residual field
under a finite measure, if `𝐊w + 𝐅μ = 𝐤` and `𝐅ᵀw = f(x₀)` then `w` gives a best linear unbiased
predictor. Unlike `isBLUP_iff`, this allows the zero measure, under which every weight vector is
best. -/
theorem isBLUP_of_krigingSystem [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) {w : ι → ℝ} {μ : Fin p → ℝ}
    (hKw : obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀)
    (hw : (designMatrix f x)ᵀ *ᵥ w = f x₀) : IsBLUP P ε f x x₀ w := by
  rcases eq_zero_or_neZero P with rfl | hP
  · -- under the zero measure every integral is `0` and every weight vector is best
    exact ⟨fun β ↦ integral_zero_measure _, fun c' w' _ β ↦ by
      rw [ukMSE_def, ukMSE_def, integral_zero_measure, integral_zero_measure]⟩
  · exact (isBLUP_iff x x₀ hε hc w).2 ⟨μ, hKw, hw⟩

/-- **The mean squared error at a solution of the kriging system**: for a centred second-order
residual field under a finite measure, if `𝐊w + 𝐅μ = 𝐤` and `𝐅ᵀw = f(x₀)` then the mean squared
error of `∑ wᵢ Z_β(xᵢ)` is `k₀ − wᵀ𝐤 − μᵀf(x₀)` at every `β`. -/
theorem ukMSE_eq_of_krigingSystem [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) {w : ι → ℝ} {μ : Fin p → ℝ}
    (hKw : obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀)
    (hw : (designMatrix f x)ᵀ *ᵥ w = f x₀) (β : Fin p → ℝ) :
    ukMSE P ε f x x₀ β 0 w = Var[ε x₀; P] - w ⬝ᵥ crossCov P ε x x₀ - μ ⬝ᵥ f x₀ := by
  rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hw β,
    affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc, eq_sub_of_add_eq hKw, dotProduct_sub,
    ← dotProduct_transpose_mulVec, hw, dotProduct_comm μ]
  ring

/-- **The chosen weights are best**: for a centred second-order residual field, whenever
`f(x₀)` lies in the column space of `𝐅ᵀ` (that is, an unbiased predictor exists), `blupWeights`
gives a best linear unbiased predictor. -/
theorem isBLUP_blupWeights [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (hex : ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀) :
    IsBLUP P ε f x x₀ (blupWeights P ε f x x₀) := by
  rw [blupWeights_def]
  obtain ⟨w, μ, hKw, hw⟩ := exists_krigingSystem x x₀ hε hex
  exact Classical.epsilon_spec ⟨w, isBLUP_of_krigingSystem x x₀ hε hc hKw hw⟩

/-! ### Uniqueness -/

omit [MeasurableSpace Ω] in
/-- The error of the predictor with the mean of two weight vectors is the mean of the two
errors. -/
private theorem ukError_midpoint (β : Fin p → ℝ) (w w' : ι → ℝ) (ω : Ω) :
    f x₀ ⬝ᵥ β + ε x₀ ω - 0 -
        ∑ i, ((2 : ℝ)⁻¹ • (w + w')) i * (f (x i) ⬝ᵥ β + ε (x i) ω) =
      ((f x₀ ⬝ᵥ β + ε x₀ ω - 0 - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) +
        (f x₀ ⬝ᵥ β + ε x₀ ω - 0 - ∑ i, w' i * (f (x i) ⬝ᵥ β + ε (x i) ω))) / 2 := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, add_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

/-- **Uniqueness of the best linear unbiased predictor**: for a second-order residual field,
any two best linear unbiased predictors agree almost surely, for every `β`, although their
weights need not agree. -/
theorem IsBLUP.ae_eq [IsFiniteMeasure P] (hε : IsSecondOrderField ε P) {w w' : ι → ℝ}
    (h : IsBLUP P ε f x x₀ w) (h' : IsBLUP P ε f x x₀ w') (β : Fin p → ℝ) :
    (fun ω ↦ ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) =ᵐ[P]
      fun ω ↦ ∑ i, w' i * (f (x i) ⬝ᵥ β + ε (x i) ω) := by
  -- the mean of the two weight vectors is unbiased, so its mean squared error is not smaller
  have hU : IsUnbiasedPredictor P ε f x x₀ 0 ((2 : ℝ)⁻¹ • (w + w')) := fun β' ↦ by
    simp only [ukError_midpoint]
    rw [integral_div, integral_add ((memLp_ukError x x₀ hε β' 0 w).integrable one_le_two)
      ((memLp_ukError x x₀ hε β' 0 w').integrable one_le_two), h.1 β', h'.1 β', add_zero,
      zero_div]
  filter_upwards [ae_eq_of_integral_sq_le_integral_sq_midpoint
    (memLp_ukError (f := f) x x₀ hε β 0 w) (memLp_ukError x x₀ hε β 0 w')
    (by simpa only [ukMSE_def, ukError_midpoint] using h.ukMSE_le hU β)
    (by simpa only [ukMSE_def, ukError_midpoint] using h'.ukMSE_le hU β)] with ω hω
  linarith

end TauCeti
