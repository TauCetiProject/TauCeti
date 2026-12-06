/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.SubGaussian.Vector
public import TauCeti.Statistics.HighDimensional.Lasso.Rates
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.LinearForms

/-!
# The probability of the lasso noise event

For a design `X : Matrix (Fin n) ι ℝ` with `p` columns and a random noise vector `ε`, the lasso
noise event `TauCeti.LassoNoiseEvent X ε λ` says that `2 |⟪X_j, ε⟫| / n ≤ λ` for every column
`X_j`; on it the lasso rates of `TauCeti.Statistics.HighDimensional.Lasso.Rates` hold. This file
bounds its probability: if the coordinates `εᵢ` are independent with sub-Gaussian variance proxy
`σ²` and every column satisfies `‖X_j‖² / n ≤ b`, then at

`λ = 2σ √(2b (log p + t) / n)`

the noise event has probability at least `1 - 2 e^{-t}`. Each `⟪X_j, ε⟫` has variance proxy
`∑ᵢ Xᵢⱼ² σ² ≤ n b σ²`, and the maximal inequality `TauCeti.measure_max_abs_gt_le` (a union bound
over the `p` columns) concludes. Gaussian noise `ε ~ N(0, σ² Iₙ)` is the case of independent
`N(0, σ²)` coordinates, which have proxy `σ²`. Column normalization is `b = 1`.

## Main definitions

* `Matrix.designCol X j`: the `j`-th column `Matrix.col X j` of `X`, as a vector of
  `EuclideanSpace 𝕜 m`.

## Main results

* `Matrix.designCol_apply`, `Matrix.norm_designCol_sq`, `Matrix.inner_designCol`: entries, squared
  norm and inner products of a column; `⟪X_j, ε⟫` is the `j`-th coordinate of `Xᵀε`.
* `TauCeti.lassoNoiseEvent_iff_inner_designCol`: the noise event in terms of the columns.
* `TauCeti.measure_lassoNoiseEvent_ge_of_isSubgaussianVector`: the noise event for a sub-Gaussian
  noise vector.
* `TauCeti.measure_lassoNoiseEvent_ge`: the noise event for noise with independent sub-Gaussian
  coordinates.
* `TauCeti.measure_lassoNoiseEvent_ge_of_hasLaw_gaussianReal`: the noise event for Gaussian noise.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Example 7.14, p. 211 (with `b = C²`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal RealInnerProductSpace Matrix

namespace Matrix

variable {𝕜 m ι : Type*}

/-- The `j`-th column `Matrix.col X j` of a design `X`, as a vector of `EuclideanSpace 𝕜 m`. -/
def designCol (X : Matrix m ι 𝕜) (j : ι) : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (X.col j)

/-- The `j`-th column of `X` is the column function `X.col j`, as a Euclidean vector. -/
theorem designCol_def (X : Matrix m ι 𝕜) (j : ι) : X.designCol j = WithLp.toLp 2 (X.col j) := by
  rfl

/-- The `i`-th entry of the `j`-th column of `X` is `X i j`. -/
@[simp]
theorem designCol_apply (X : Matrix m ι 𝕜) (j : ι) (i : m) : X.designCol j i = X i j := by
  rw [designCol_def, WithLp.ofLp_toLp, col_apply]

variable [Fintype m]

/-- The squared norm of a column is the sum of the squares of its entries. -/
theorem norm_designCol_sq (X : Matrix m ι ℝ) (j : ι) : ‖X.designCol j‖ ^ 2 = ∑ i, X i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- The inner product of the `j`-th column of `X` with `ε` is the `j`-th coordinate of `Xᵀε`. -/
theorem inner_designCol [DecidableEq m] (X : Matrix m ι ℝ) (j : ι) (ε : EuclideanSpace ℝ m) :
    ⟪X.designCol j, ε⟫ = toEuclideanLin Xᵀ ε j := by
  simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]

end Matrix

namespace TauCeti

variable {n : ℕ} {ι : Type*}

/-- The noise event in terms of the columns of the design: `2 |⟪X_j, ε⟫| / n ≤ λ` for every `j`. -/
theorem lassoNoiseEvent_iff_inner_designCol {X : Matrix (Fin n) ι ℝ}
    {ε : EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    LassoNoiseEvent X ε lam ↔ ∀ j, 2 * |⟪X.designCol j, ε⟫| / n ≤ lam := by
  simp only [Matrix.inner_designCol, lassoNoiseEvent_def]

variable [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The noise event for a sub-Gaussian noise vector**: if the noise `ε` is a sub-Gaussian vector
with variance proxy `σ²` (every `⟪u, ε⟫` has proxy `σ² ‖u‖²`), every column of the design satisfies
`‖X_j‖² / n ≤ b`, and `λ = 2σ √(2b (log p + t) / n)` with `p` the number of columns, then the noise
event `∀ j, 2 |⟪X_j, ε⟫| / n ≤ λ` has probability at least `1 - 2 e^{-t}`. The bound is trivial
for `log p + t < 0`, so `t` is any real number; with `n = 0` or no columns the event is sure. -/
theorem measure_lassoNoiseEvent_ge_of_isSubgaussianVector [IsProbabilityMeasure μ]
    {X : Matrix (Fin n) ι ℝ} {b : ℝ} (hX : ∀ j, ‖X.designCol j‖ ^ 2 / n ≤ b)
    {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0} (hε : IsSubgaussianVector ε (σ ^ 2) μ) (t : ℝ) :
    1 - 2 * Real.exp (-t) ≤ μ.real {ω | LassoNoiseEvent X (ε ω)
      (2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n))} := by
  set lam := 2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n)
  set E := {ω | LassoNoiseEvent X (ε ω) lam}
  -- `1 = μ(E ∪ Eᶜ) ≤ μ E + μ Eᶜ`, so it suffices to bound the complement
  have hcompl : 1 - μ.real Eᶜ ≤ μ.real E := by
    have h := measureReal_union_le (μ := μ) E Eᶜ
    rw [Set.union_compl_self, probReal_univ] at h
    linarith
  refine le_trans ?_ hcompl
  -- with no columns or no observations the event is sure
  by_cases hι : IsEmpty ι ∨ n = 0
  · have hE : Eᶜ = ∅ := by
      rcases hι with hι | rfl <;> ext ω <;> simp [E, lassoNoiseEvent_def, lam]
    rw [hE, measureReal_empty]
    linarith [Real.exp_pos (-t)]
  obtain ⟨hι, hn⟩ : Nonempty ι ∧ 0 < n := by
    simpa [not_or, not_isEmpty_iff, Nat.pos_iff_ne_zero] using hι
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ b := le_trans (by positivity) (hX (Classical.arbitrary ι))
  set c : ℝ≥0 := σ ^ 2 * (n * b).toNNReal
  have hc : (c : ℝ) = σ ^ 2 * (n * b) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_pow]
  -- each `(Xᵀε)ⱼ = ⟪X_j, ε⟫` has variance proxy `σ² ‖X_j‖² ≤ σ² n b`
  have hZ : ∀ j ∈ (univ : Finset ι),
      HasSubgaussianMGF (fun ω ↦ Matrix.toEuclideanLin Xᵀ (ε ω) j) c μ := by
    intro j _
    refine ((hε.hasSubgaussianMGF_inner (X.designCol j)).congr
      (Filter.Eventually.of_forall fun ω ↦ Matrix.inner_designCol X j (ε ω))).mono ?_
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, coe_nnNorm]
    have hj := hX j
    rw [div_le_iff₀ hn'] at hj
    gcongr
    linarith
  have hmax := measure_max_abs_gt_le univ_nonempty hZ t
  rw [card_univ] at hmax
  refine sub_le_sub_left ((measureReal_mono fun ω hω ↦ ?_).trans hmax) 1
  simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, lassoNoiseEvent_def, not_forall,
    not_le] at hω
  obtain ⟨j, hj⟩ := hω
  rw [Set.mem_ofPred_eq, Finset.lt_sup'_iff]
  refine ⟨j, mem_univ _, ?_⟩
  -- the threshold `√(2 c (log p + t))` is `n λ / 2`
  rw [show 2 * (c : ℝ) * (Real.log (Fintype.card ι) + t) =
      (σ * n) ^ 2 * (2 * b * (Real.log (Fintype.card ι) + t) / n) by rw [hc]; field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [lt_div_iff₀ hn'] at hj
  linarith

/-- **The noise event for sub-Gaussian noise**: if the coordinates `εᵢ` of the noise are
independent with variance proxy `σ²`, every column of the design satisfies `‖X_j‖² / n ≤ b`, and
`λ = 2σ √(2b (log p + t) / n)` with `p` the number of columns, then the noise event
`∀ j, 2 |⟪X_j, ε⟫| / n ≤ λ` has probability at least `1 - 2 e^{-t}`, for every real `t`. -/
theorem measure_lassoNoiseEvent_ge {X : Matrix (Fin n) ι ℝ} {b : ℝ}
    (hX : ∀ j, ‖X.designCol j‖ ^ 2 / n ≤ b) {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hind : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ ε ω i) (σ ^ 2) μ) (t : ℝ) :
    1 - 2 * Real.exp (-t) ≤ μ.real {ω | LassoNoiseEvent X (ε ω)
      (2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n))} :=
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  measure_lassoNoiseEvent_ge_of_isSubgaussianVector hX (hind.isSubgaussianVector hsub) t

/-- **The noise event for Gaussian noise**: if the coordinates of the noise are independent
`N(0, σ²)` variables (that is, `ε ~ N(0, σ² Iₙ)`), every column of the design satisfies
`‖X_j‖² / n ≤ b`, and `λ = 2σ √(2b (log p + t) / n)`, then the noise event has probability at
least `1 - 2 e^{-t}`. -/
theorem measure_lassoNoiseEvent_ge_of_hasLaw_gaussianReal {X : Matrix (Fin n) ι ℝ} {b : ℝ}
    (hX : ∀ j, ‖X.designCol j‖ ^ 2 / n ≤ b) {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hind : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hlaw : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (σ ^ 2)) μ) (t : ℝ) :
    1 - 2 * Real.exp (-t) ≤ μ.real {ω | LassoNoiseEvent X (ε ω)
      (2 * σ * √(2 * b * (Real.log (Fintype.card ι) + t) / n))} :=
  measure_lassoNoiseEvent_ge hX hind (fun i ↦ (hlaw i).hasSubgaussianMGF) t

end TauCeti
