/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.Statistics.Nonparametric.GaussianSequence.SoftThreshold
import TauCeti.Probability.Distributions.Gaussian.Isotropic

/-!
# The risk of vector soft thresholding

In the Gaussian location experiment `Y ~ N(θ, σ² I)` on `EuclideanSpace ℝ ι`, coordinatewise soft
thresholding at level `σ λ` has risk `E ‖η_{σλ}(Y) - θ‖² = σ² ∑ⱼ r(λ, θⱼ / σ)`, where
`r = TauCeti.softThresholdRisk` is the one-coordinate risk. The one-coordinate bounds
`r(λ, 0) ≤ e^{-λ²/2}` and `r(λ, μ) ≤ r(λ, 0) + min (μ², 1 + λ²)` then bound the risk over the
vectors `Θ_s` with at most `s` nonzero coordinates (Johnstone, *Gaussian Estimation: Sequence and
Wavelet Models*, §8.2–8.5).

## Main definitions

* `TauCeti.gaussianLocationKernel E σ`: the Gaussian location experiment `θ ↦ N(θ, σ² I)` on a
  finite-dimensional real inner product space, the law of `θ + σ Z` for a standard Gaussian `Z`.
* `TauCeti.softThresholdVec λ y`: coordinatewise soft thresholding of a Euclidean vector.
* `TauCeti.sparseVectors ι s`: the vectors `Θ_s` with at most `s` nonzero coordinates.

## Main results

* `TauCeti.integral_norm_softThresholdVec_sub_sq`: the coordinatewise risk identity.
* `TauCeti.softThreshold_vec_risk_le`: the identity together with the bound
  `σ² ∑ⱼ (e^{-λ²/2} + min (1 + λ², θⱼ² / σ²))`.
* `TauCeti.softThreshold_sparse_risk_le`: for `1 ≤ s`, `2 s ≤ p` and `θ ∈ Θ_s`, the threshold
  `σ √(2 log (p / s))` has risk at most `2 σ² s (1 + log (p / s))` and at most
  `(2 + 2 / log 2) σ² s log (p / s)` (Johnstone, (8.44)); the first bound needs only `s ≤ p`
  (`TauCeti.softThreshold_sparse_risk_le_mul_one_add_log`).
* `TauCeti.softThreshold_universal_risk_le`: for `θ ∈ Θ_s`, the universal threshold
  `σ √(2 log p)` has risk at most `σ² (1 + s (1 + 2 log p))`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

section LocationKernel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Gaussian location experiment** `θ ↦ N(θ, σ² I)` on a finite-dimensional real inner
product space: the law of `θ + σ Z` for a standard Gaussian `Z`. -/
def gaussianLocationKernel (σ : ℝ) : Kernel E E :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const E (stdGaussian E)).map
    (fun q ↦ q.1 + σ • q.2)

variable {E}

/-- The Gaussian location experiment at `θ` is the image of the standard Gaussian under
`z ↦ θ + σ • z`. -/
theorem gaussianLocationKernel_apply (σ : ℝ) (θ : E) :
    gaussianLocationKernel E σ θ = (stdGaussian E).map (fun z ↦ θ + σ • z) := by
  rw [gaussianLocationKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

instance (σ : ℝ) : IsMarkovKernel (gaussianLocationKernel E σ) := by
  rw [gaussianLocationKernel]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- On `EuclideanSpace ℝ ι`, the Gaussian location experiment at `θ` is the multivariate Gaussian
law with mean `θ` and covariance matrix `σ² I`. -/
theorem gaussianLocationKernel_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (θ : EuclideanSpace ℝ ι) :
    gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ = multivariateGaussian θ (σ ^ 2 • 1) := by
  rw [gaussianLocationKernel_apply,
    EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian]

end LocationKernel

variable {ι : Type*}

/-- **Vector soft thresholding**: soft thresholding of each coordinate at level `l`. -/
def softThresholdVec (l : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ softThreshold l (y j))

@[simp]
theorem softThresholdVec_apply (l : ℝ) (y : EuclideanSpace ℝ ι) (j : ι) :
    softThresholdVec l y j = softThreshold l (y j) := by
  rw [softThresholdVec]

variable [Fintype ι]

variable (ι) in
/-- The **`s`-sparse vectors** `Θ_s`: the vectors with at most `s` nonzero coordinates. -/
def sparseVectors (s : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {θ | hammingNorm (WithLp.ofLp θ) ≤ s}

theorem mem_sparseVectors {s : ℕ} {θ : EuclideanSpace ℝ ι} :
    θ ∈ sparseVectors ι s ↔ hammingNorm (WithLp.ofLp θ) ≤ s :=
  Iff.rfl

/-- **The risk of vector soft thresholding**: for `σ ≥ 0`, thresholding `Y ~ N(θ, σ² I)` at level
`σ l` has mean squared error `σ² ∑ⱼ r(l, θⱼ / σ)`, by the scaling of the one-coordinate risk. -/
theorem integral_norm_softThresholdVec_sub_sq {σ : ℝ} (hσ : 0 ≤ σ) (l : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    ∫ y, ‖softThresholdVec (σ * l) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) =
      σ ^ 2 * ∑ j, softThresholdRisk l (θ j / σ) := by
  classical
  set μ := gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ
  have hμ : μ = multivariateGaussian θ (σ ^ 2 • 1) :=
    gaussianLocationKernel_eq_multivariateGaussian σ θ
  have hcoord (j : ι) : μ.map (fun y ↦ y j) = gaussianReal (θ j) (σ ^ 2).toNNReal := by
    rw [hμ,
      (measurePreserving_eval_multivariateGaussian
        (Matrix.PosSemidef.one.smul (sq_nonneg σ))).map_eq]
    simp
  have hint (j : ι) :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ (softThreshold (σ * l) (y j) - θ j) ^ 2) μ := by
    have h : Integrable (fun x ↦ (softThreshold (σ * l) x - θ j) ^ 2) (μ.map (fun y ↦ y j)) := by
      rw [hcoord]
      simpa using integrable_softThreshold_add_sub_sq (σ * l) 0 (θ j) (θ j) _
    exact h.comp_measurable (by fun_prop)
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, softThresholdVec_apply]
  rw [integral_finsetSum _ fun j _ ↦ hint j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_softThreshold_sub_sq_gaussianReal hσ, ← hcoord j,
    integral_map (by fun_prop) (by fun_prop)]

/-- **The risk of vector soft thresholding, scaled vector form**: for `σ ≥ 0` and `l ≥ 0`, the
risk identity of `integral_norm_softThresholdVec_sub_sq` and the bound
`σ² ∑ⱼ (e^{-l²/2} + min (1 + l², θⱼ² / σ²))` from the one-coordinate risk bounds. -/
theorem softThreshold_vec_risk_le {σ l : ℝ} (hσ : 0 ≤ σ) (hl : 0 ≤ l)
    (θ : EuclideanSpace ℝ ι) :
    ∫ y, ‖softThresholdVec (σ * l) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) =
        σ ^ 2 * ∑ j, softThresholdRisk l (θ j / σ) ∧
      σ ^ 2 * ∑ j, softThresholdRisk l (θ j / σ) ≤
        σ ^ 2 * ∑ j, (Real.exp (-l ^ 2 / 2) + min (1 + l ^ 2) (θ j ^ 2 / σ ^ 2)) := by
  refine ⟨integral_norm_softThresholdVec_sub_sq hσ l θ, ?_⟩
  gcongr with j
  have h := (softThresholdRisk_le hl (θ j / σ)).2
  rw [min_comm, div_pow] at h
  linarith [softThresholdRisk_zero_le hl]

/-- Over the `s`-sparse vectors, the terms `min a (θⱼ² / σ²)` with `a ≥ 0` sum to at most
`s a`: at most `s` of them are nonzero. -/
private theorem sum_min_le_of_mem_sparseVectors {s : ℕ} {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ sparseVectors ι s) {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) :
    ∑ j, min a (θ j ^ 2 / σ ^ 2) ≤ s * a := by
  classical
  calc ∑ j, min a (θ j ^ 2 / σ ^ 2)
      = ∑ j ∈ Finset.univ.filter (fun j ↦ θ j ≠ 0), min a (θ j ^ 2 / σ ^ 2) := by
        refine (Finset.sum_filter_of_ne fun j _ h ↦ ?_).symm
        rintro hj
        simp [hj, ha] at h
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ θ j ≠ 0), a :=
        Finset.sum_le_sum fun j _ ↦ min_le_left _ _
    _ = hammingNorm (WithLp.ofLp θ) * a := by
        rw [Finset.sum_const, nsmul_eq_mul, hammingNorm]
    _ ≤ s * a := by
        gcongr
        exact_mod_cast hθ

/-- The risk of soft thresholding at level `σ l` over the `s`-sparse vectors in dimension `p` is
at most `σ² (p e^{-l²/2} + s (1 + l²))`. -/
theorem integral_norm_softThresholdVec_sub_sq_le_of_mem_sparseVectors {σ l : ℝ} (hσ : 0 ≤ σ)
    (hl : 0 ≤ l) {s : ℕ} {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ sparseVectors ι s) :
    ∫ y, ‖softThresholdVec (σ * l) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) ≤
      σ ^ 2 * (Fintype.card ι * Real.exp (-l ^ 2 / 2) + s * (1 + l ^ 2)) := by
  obtain ⟨h1, h2⟩ := softThreshold_vec_risk_le hσ hl θ
  rw [h1]
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  gcongr
  exact sum_min_le_of_mem_sparseVectors hθ (by positivity) σ

/-- **Soft thresholding with known sparsity**: for `1 ≤ s ≤ p`, `σ ≥ 0` and `θ ∈ Θ_s`, the
threshold `σ √(2 log (p / s))` has risk at most `2 σ² s (1 + log (p / s))`. -/
theorem softThreshold_sparse_risk_le_mul_one_add_log {s : ℕ} (hs : 1 ≤ s)
    (hsp : s ≤ Fintype.card ι) {σ : ℝ} (hσ : 0 ≤ σ) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ sparseVectors ι s) :
    ∫ y, ‖softThresholdVec (σ * √(2 * Real.log (Fintype.card ι / s))) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) ≤
      2 * σ ^ 2 * s * (1 + Real.log (Fintype.card ι / s)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn : (s : ℝ) ≤ n := Nat.cast_le.2 hsp
  have hn : 0 < n := hs0.trans_le hsn
  have hlog : 0 ≤ Real.log (n / s) := Real.log_nonneg ((one_le_div hs0).2 hsn)
  have hl2 : √(2 * Real.log (n / s)) ^ 2 = 2 * Real.log (n / s) := Real.sq_sqrt (by positivity)
  refine (integral_norm_softThresholdVec_sub_sq_le_of_mem_sparseVectors hσ
    (Real.sqrt_nonneg _) hθ).trans (le_of_eq ?_)
  rw [hl2, show -(2 * Real.log (n / s)) / 2 = -Real.log (n / s) by ring, Real.exp_neg,
    Real.exp_log (div_pos hn hs0)]
  field_simp
  ring

/-- **Soft thresholding with known sparsity** (Johnstone, (8.44)): for `1 ≤ s`, `2 s ≤ p`,
`σ ≥ 0` and `θ ∈ Θ_s`, the threshold `σ √(2 log (p / s))` has risk at most
`2 σ² s (1 + log (p / s))`, hence at most `(2 + 2 / log 2) σ² s log (p / s)`. -/
theorem softThreshold_sparse_risk_le {s : ℕ} (hs : 1 ≤ s) (hsp : 2 * s ≤ Fintype.card ι)
    {σ : ℝ} (hσ : 0 ≤ σ) {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ sparseVectors ι s) :
    ∫ y, ‖softThresholdVec (σ * √(2 * Real.log (Fintype.card ι / s))) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) ≤
        2 * σ ^ 2 * s * (1 + Real.log (Fintype.card ι / s)) ∧
      ∫ y, ‖softThresholdVec (σ * √(2 * Real.log (Fintype.card ι / s))) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) ≤
        (2 + 2 / Real.log 2) * σ ^ 2 * s * Real.log (Fintype.card ι / s) := by
  have h1 := softThreshold_sparse_risk_le_mul_one_add_log hs (by omega) hσ hθ
  refine ⟨h1, h1.trans ?_⟩
  set L := Real.log (Fintype.card ι / s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : Real.log 2 ≤ L :=
    Real.log_le_log two_pos ((le_div_iff₀ hs0).2 (by exact_mod_cast hsp))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 h2
  rw [show (2 + 2 / Real.log 2) * σ ^ 2 * s * L = 2 * σ ^ 2 * s * (L + L / Real.log 2) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Soft thresholding at the universal threshold**: for `σ ≥ 0` and `θ ∈ Θ_s` in dimension `p`,
the threshold `σ √(2 log p)` has risk at most `σ² (1 + s (1 + 2 log p))`. -/
theorem softThreshold_universal_risk_le {σ : ℝ} (hσ : 0 ≤ σ) {s : ℕ}
    {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ sparseVectors ι s) :
    ∫ y, ‖softThresholdVec (σ * √(2 * Real.log (Fintype.card ι))) y - θ‖ ^ 2
        ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ) ≤
      σ ^ 2 * (1 + s * (1 + 2 * Real.log (Fintype.card ι))) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hl2 : √(2 * Real.log n) ^ 2 = 2 * Real.log n := Real.sq_sqrt (by positivity)
  refine (integral_norm_softThresholdVec_sub_sq_le_of_mem_sparseVectors hσ
    (Real.sqrt_nonneg _) hθ).trans ?_
  have hn : n * Real.exp (-(2 * Real.log n) / 2) ≤ 1 := by
    rw [show -(2 * Real.log n) / 2 = -Real.log n by ring, Real.exp_neg]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rcases hn0.eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [Real.exp_log h, mul_inv_cancel₀ h.ne']
  rw [hl2]
  gcongr

end TauCeti
