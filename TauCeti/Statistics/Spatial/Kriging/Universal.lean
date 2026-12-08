/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained

/-!
# Universal kriging: best linear unbiased prediction

This file treats the prediction of a random field with an unknown linear trend. The field is
`Z_β(t) = f(t) ⬝ β + ε(t)`, with known regressors `f : T → Fin p → ℝ`, an unknown parameter
`β : Fin p → ℝ` and a centred second-order residual field `ε`. From the observations `Z_β(xᵢ)`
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

* `TauCeti.isUnbiasedPredictor_iff`: `c + wᵀ𝐙` is unbiased if and only if `c = 0` and
  `𝐅ᵀw = f(x₀)`; `TauCeti.isUnbiasedPredictor_iff_of_integrable` is the same statement for an
  integrable centred residual field, and `TauCeti.exists_isUnbiasedPredictor_iff` says that an
  unbiased predictor exists if and only if `f(x₀)` lies in the column space of `𝐅ᵀ`.
* `TauCeti.ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq`: for weights with
  `𝐅ᵀw = f(x₀)` the mean squared error does not depend on `β`.
* `TauCeti.affineMSE_zero_eq_of_integral_eq_zero`: for a centred second-order field, under any
  measure, `E(ε(x₀) − wᵀε)² = k₀ − 2wᵀ𝐤 + wᵀ𝐊w`.
* `TauCeti.isBLUP_iff`: `w` gives a best linear unbiased predictor if and only if the bordered
  kriging system `𝐊w + 𝐅μ = 𝐤`, `𝐅ᵀw = f(x₀)` has a solution `μ`;
  `TauCeti.isBLUP_iff_isMinOn` is the variational form.
* `TauCeti.exists_krigingSystem`: the kriging system is solvable whenever `f(x₀)` lies in the
  column space of `𝐅ᵀ`, whatever the ranks of `𝐊` and `𝐅`.
* `TauCeti.isBLUP_blupWeights`: the chosen weights are best whenever `f(x₀)` lies in the column
  space of `𝐅ᵀ`.
* `TauCeti.IsBLUP.ae_eq`: any two best linear unbiased predictors agree almost surely, for
  every `β`.

The measure is finite, and nonzero where the statement needs it; a probability measure is the
case of interest. Every theorem about mean squared errors assumes square integrability: for a
non-integrable square the Bochner integral is the junk value `0`.

The definitions and the statements follow `MSSS/Geostatistics/Kriging.lean` of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>): `designMatrix`, `ukMSE`,
`IsUnbiasedPredictor`, `IsBLUP`, `blupWeights`, `isUnbiasedPredictor_iff`,
`exists_isUnbiasedPredictor_iff`, `isBLUP_iff`, `exists_krigingSystem` and `IsBLUP.ae_eq`. The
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

/-- A chosen best linear unbiased predictor of `Z_β(x₀)` (its weights). It is one whenever an
unbiased predictor exists, by `isBLUP_blupWeights`; otherwise it is an arbitrary vector. -/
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

/-- The mean of the error of an affine predictor, for an integrable centred residual field:
`P(Ω) ((f(x₀) − 𝐅ᵀw) ⬝ β − c)`. -/
private theorem integral_ukError [IsFiniteMeasure P] (hε : ∀ t, Integrable (ε t) P)
    (hc : ∀ t, P[ε t] = 0) (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P =
      P.real Set.univ * ((f x₀ - (designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β - c) := by
  have hS : Integrable (fun ω ↦ ∑ i, w i * ε (x i) ω) P :=
    integrable_finsetSum _ fun i _ ↦ (hε (x i)).const_mul (w i)
  have hE : Integrable (fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω) P := (hε x₀).sub hS
  simp only [ukError_eq]
  rw [integral_add (integrable_const _) hE, integral_const, integral_sub (hε x₀) hS,
    integral_sum_mul (fun i ↦ hε (x i)) w, hc x₀]
  simp [hc]

/-! ### Unbiasedness -/

/-- **Unbiasedness** for an integrable centred residual field: `c + ∑ wᵢ Z_β(xᵢ)` is an
unbiased predictor of `Z_β(x₀)` if and only if `c = 0` and `𝐅ᵀw = f(x₀)`. -/
theorem isUnbiasedPredictor_iff_of_integrable [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (hc : ∀ t, P[ε t] = 0) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ c = 0 ∧ (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  simp only [isUnbiasedPredictor_iff_forall_integral_eq_zero, integral_ukError x x₀ hε hc,
    mul_eq_zero, measureReal_univ_ne_zero, false_or]
  constructor
  · intro h
    have hc0 : c = 0 := by simpa using h 0
    refine ⟨hc0, funext fun j ↦ ?_⟩
    have hj := h (Pi.single j 1)
    rw [hc0, sub_zero, dotProduct_single_one, Pi.sub_apply, sub_eq_zero] at hj
    exact hj.symm
  · rintro ⟨rfl, hw⟩ β
    rw [hw, sub_self, zero_dotProduct, sub_zero]

/-- **Unbiasedness**: for a centred second-order residual field, `c + ∑ wᵢ Z_β(xᵢ)` is an
unbiased predictor of `Z_β(x₀)` if and only if `c = 0` and `𝐅ᵀw = f(x₀)`. -/
theorem isUnbiasedPredictor_iff [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ c = 0 ∧ (designMatrix f x)ᵀ *ᵥ w = f x₀ :=
  isUnbiasedPredictor_iff_of_integrable x x₀ (fun t ↦ (hε.memLp t).integrable one_le_two) hc c w

/-- An unbiased affine predictor exists if and only if `f(x₀)` lies in the column space of
`𝐅ᵀ`. -/
theorem exists_isUnbiasedPredictor_iff [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (hc : ∀ t, P[ε t] = 0) :
    (∃ c w, IsUnbiasedPredictor P ε f x x₀ c w) ↔ ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  simp only [isUnbiasedPredictor_iff_of_integrable x x₀ hε hc]
  exact ⟨fun ⟨_, w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨0, w, rfl, hw⟩⟩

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

/-- **The mean squared error of a centred field**: for a second-order field `ε` that is centred
at `x₀` and at the sites, `E(ε(x₀) − wᵀε)² = k₀ − 2wᵀ𝐤 + wᵀ𝐊w`. The measure is arbitrary. -/
theorem affineMSE_zero_eq_of_integral_eq_zero (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    affineMSE P (fun i ↦ ε (x i)) (ε x₀) 0 w =
      Var[ε x₀; P] - 2 * (w ⬝ᵥ crossCov P ε x x₀) + w ⬝ᵥ obsCov P ε x *ᵥ w := by
  have hX : MemLp (ε x₀) 2 P := hε.memLp x₀
  have hY (i : ι) : MemLp (ε (x i)) 2 P := hε.memLp (x i)
  have hS : MemLp (fun ω ↦ ∑ i, w i * ε (x i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)
  -- for centred variables the variance and the covariances are plain second moments
  have hcov (g : Ω → ℝ) (hg : P[g] = 0) (i : ι) : cov[ε (x i), g; P] = ∫ ω, ε (x i) ω * g ω ∂P := by
    simp only [covariance, hc, hg, sub_zero]
  have hmul (g : Ω → ℝ) (hg : MemLp g 2 P) :
      ∫ ω, (∑ i, w i * ε (x i) ω) * g ω ∂P = ∑ i, w i * ∫ ω, ε (x i) ω * g ω ∂P := by
    have hI (i : ι) : Integrable (fun ω ↦ w i * (ε (x i) ω * g ω)) P :=
      ((hY i).integrable_mul hg).const_mul (w i)
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ ↦ hI i]
    simp only [integral_const_mul]
  have hSS : ∫ ω, (∑ i, w i * ε (x i) ω) ^ 2 ∂P = w ⬝ᵥ obsCov P ε x *ᵥ w := by
    simp only [sq, hmul _ hS, dotProduct, mulVec, obsCov_apply, hcov _ (hc _)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
    rw [integral_congr_ae (.of_forall fun ω ↦ mul_comm (ε (x i) ω) _), hmul _ (hY i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
    exact congrArg (· * w j) (integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _))
  have hXX : Integrable (fun ω ↦ ε x₀ ω ^ 2) P := hX.integrable_sq
  have hSX : Integrable (fun ω ↦ 2 * ((∑ i, w i * ε (x i) ω) * ε x₀ ω)) P :=
    (hS.integrable_mul hX).const_mul 2
  have hD : Integrable (fun ω ↦ ε x₀ ω ^ 2 - 2 * ((∑ i, w i * ε (x i) ω) * ε x₀ ω)) P :=
    hXX.sub hSX
  rw [affineMSE_def, variance_of_integral_eq_zero hX.aemeasurable (hc x₀), ← hSS]
  simp only [dotProduct, crossCov_apply, hcov _ (hc x₀), ← hmul _ hX, sub_zero]
  rw [← integral_const_mul, ← integral_sub hXX hSX, ← integral_add hD hS.integrable_sq]
  exact integral_congr_ae (.of_forall fun ω ↦ by ring)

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
  rw [isBLUP_iff_isUnbiasedPredictor_and_forall_le, isUnbiasedPredictor_iff x x₀ hε hc,
    isMinOn_iff]
  constructor
  · rintro ⟨⟨-, hw⟩, hmin⟩
    refine ⟨hw, fun v hv ↦ ?_⟩
    have h := hmin 0 v ((isUnbiasedPredictor_iff x x₀ hε hc 0 v).2 ⟨rfl, hv⟩) 0
    rw [hR w hw, hR v hv] at h
    exact le_of_add_le_add_left h
  · rintro ⟨hw, hmin⟩
    refine ⟨⟨rfl, hw⟩, fun c' w' hu β ↦ ?_⟩
    obtain ⟨rfl, hw'⟩ := (isUnbiasedPredictor_iff x x₀ hε hc c' w').1 hu
    rw [hR w hw, hR w' hw']
    exact add_le_add_right (hmin w' hw') _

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

/-- **The chosen weights are best**: for a centred second-order residual field, whenever
`f(x₀)` lies in the column space of `𝐅ᵀ` (that is, an unbiased predictor exists), `blupWeights`
gives a best linear unbiased predictor. -/
theorem isBLUP_blupWeights [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (hex : ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀) :
    IsBLUP P ε f x x₀ (blupWeights P ε f x x₀) := by
  rw [blupWeights_def]
  refine Classical.epsilon_spec (p := fun w ↦ IsBLUP P ε f x x₀ w) ?_
  rcases eq_zero_or_neZero P with rfl | hP
  · -- under the zero measure every integral is `0` and every weight vector is best
    exact ⟨0, fun β ↦ integral_zero_measure _, fun c' w' _ β ↦ by
      rw [ukMSE_def, ukMSE_def, integral_zero_measure, integral_zero_measure]⟩
  · obtain ⟨w, μ, h⟩ := exists_krigingSystem x x₀ hε hex
    exact ⟨w, (isBLUP_iff x x₀ hε hc w).2 ⟨μ, h⟩⟩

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
  -- by the parallelogram identity, two square-integrable functions agree almost everywhere when
  -- the second moment of each is at most that of their mean
  have key {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
      (h1 : ∫ ω, a ω ^ 2 ∂P ≤ ∫ ω, ((a ω + b ω) / 2) ^ 2 ∂P)
      (h2 : ∫ ω, b ω ^ 2 ∂P ≤ ∫ ω, a ω ^ 2 ∂P) : ∀ᵐ ω ∂P, a ω = b ω := by
    have I1 : Integrable (fun ω ↦ a ω ^ 2 / 2 + b ω ^ 2 / 2) P :=
      (ha.integrable_sq.div_const 2).add (hb.integrable_sq.div_const 2)
    have I3 : Integrable (fun ω ↦ (a ω - b ω) ^ 2) P := (ha.sub hb).integrable_sq
    have hpar : ∫ ω, ((a ω + b ω) / 2) ^ 2 ∂P =
        (∫ ω, a ω ^ 2 ∂P) / 2 + (∫ ω, b ω ^ 2 ∂P) / 2 - (∫ ω, (a ω - b ω) ^ 2 ∂P) / 4 := by
      rw [← integral_div, ← integral_div, ← integral_div,
        ← integral_add (ha.integrable_sq.div_const 2) (hb.integrable_sq.div_const 2),
        ← integral_sub I1 (I3.div_const 4)]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    have h0 : ∫ ω, (a ω - b ω) ^ 2 ∂P = 0 :=
      le_antisymm (by linarith) (integral_nonneg fun ω ↦ sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) I3).1 h0] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  -- the mean of the two weight vectors is unbiased, so its mean squared error is not smaller
  have hU : IsUnbiasedPredictor P ε f x x₀ 0 ((2 : ℝ)⁻¹ • (w + w')) := fun β' ↦ by
    simp only [ukError_midpoint]
    rw [integral_div, integral_add ((memLp_ukError x x₀ hε β' 0 w).integrable one_le_two)
      ((memLp_ukError x x₀ hε β' 0 w').integrable one_le_two), h.1 β', h'.1 β', add_zero,
      zero_div]
  filter_upwards [key (memLp_ukError (f := f) x x₀ hε β 0 w) (memLp_ukError x x₀ hε β 0 w')
    (by simpa only [ukMSE_def, ukError_midpoint] using h.ukMSE_le hU β)
    (by simpa only [ukMSE_def] using h'.ukMSE_le h.1 β)] with ω hω
  linarith

end TauCeti
