/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
public import TauCeti.Probability.Distributions.Gaussian.Location
public import TauCeti.Statistics.HighDimensional.Toolkit.SparseVectors
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Statistics.HighDimensional.Minimax.SoftThreshold
import TauCeti.Statistics.HighDimensional.Minimax.SparseRegression.Lower
import TauCeti.Statistics.Minimax.Risk

/-!
# The minimax rate over sparse vectors in the Gaussian sequence model

In the Gaussian sequence model `Y = θ + σ ξ` in dimension `p`, with `ξ` standard Gaussian and
squared error loss, the minimax risk over the vectors `Θ_s` with at most `s` nonzero coordinates
is of the exact order `σ² s log (p / s)` for `1 ≤ s` and `2 s ≤ p`.

The upper bound is the risk of soft thresholding at `σ √(2 log (p / s))`. The lower bound has two
regimes. For `25 s ≤ p` it is the lower bound for sparse regression with the identity design. For
`25 s > p` the logarithm is bounded, and Assouad's lemma on the cube `{0, σ}^S`, for a set `S` of
`s` coordinates, gives the risk `σ² s / 16`.

## Main results

* `TauCeti.minimaxRisk_sparseVectors_le_mul_one_add_log`: the upper bound
  `2 σ² s (1 + log (p / s))` for `s ≤ p`.
* `TauCeti.minimaxRisk_sparseVectors_zero`: the risk is `0` for `s = 0`.
* `TauCeti.ofReal_sq_mul_div_le_minimaxRisk_sparseVectors`: the lower bound `σ² s / 16` for
  `s ≤ p`.
* `TauCeti.ofReal_mul_log_le_minimaxRisk_sparseVectors`: the lower bound
  `σ² s log (p / s) / (256 log 2)`.
* `TauCeti.sparse_minimax_rate`: the rate `σ² s log (p / s)` for `2 s ≤ p`, with universal
  constants.

## References

* I. M. Johnstone, *Gaussian Estimation: Sequence and Wavelet Models*, Proposition 8.20, p. 243,
  which has the rate in the form `σ² s (1 + log (p / s))`.
* B. Braams, `lean-CKSD`, <https://github.com/bjbraams/lean-CKSD>, file
  `CKSD/Nonparametric/HighDimensional/SparseMinimax.lean`, which has the rate for nonrandomized
  estimators, with a different proof of the lower bound.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The upper bound -/

/-- A bound for the risk of soft thresholding at one level over the `s`-sparse vectors, at the
noise level `|σ|`, bounds the minimax risk at the noise level `σ`. -/
private theorem minimaxRisk_sparseVectors_le_of_forall_integral_le {s : ℕ} {σ l B : ℝ}
    (h : ∀ θ ∈ sparseVectors ι s, ∫ y, ‖softThresholdVec l y - θ‖ ^ 2
      ∂(gaussianLocationKernel (EuclideanSpace ℝ ι) |σ| θ) ≤ B) :
    minimaxRisk (fun (θ : sparseVectors ι s) (a : EuclideanSpace ℝ ι) ↦
        ENNReal.ofReal (‖a - θ.val‖ ^ 2))
      ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
        measurable_subtypeVal) ≤ ENNReal.ofReal B := by
  rw [gaussianLocationKernel_abs] at h
  refine (minimaxRisk_le_iSup_lintegral _ _ (measurable_softThresholdVec l)).trans <|
    iSup_le fun θ ↦ ?_
  rw [Kernel.comap_apply, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_softThresholdVec_sub_sq σ l θ.val) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h _ θ.property)

/-- The minimax risk over the `0`-sparse vectors is `0`: the zero vector is known. -/
theorem minimaxRisk_sparseVectors_zero (σ : ℝ) :
    minimaxRisk (fun (θ : sparseVectors ι 0) (a : EuclideanSpace ℝ ι) ↦
        ENNReal.ofReal (‖a - θ.val‖ ^ 2))
      ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
        measurable_subtypeVal) = 0 := by
  refine nonpos_iff_eq_zero.1 <|
    (minimaxRisk_le_iSup_lintegral _ _ (measurable_const (a := 0))).trans <| iSup_le fun θ ↦ ?_
  have hθ : θ.val = 0 := by
    simpa only [mem_sparseVectors, nonpos_iff_eq_zero, hammingNorm_eq_zero,
      WithLp.ofLp_eq_zero] using θ.property
  simp [hθ]

/-- **Upper bound for the minimax risk over sparse vectors.** For `s` at most the dimension
`p = Fintype.card ι`, the minimax risk over the `s`-sparse vectors in the Gaussian sequence model
is at most `2 σ² s (1 + log (p / s))`. -/
theorem minimaxRisk_sparseVectors_le_mul_one_add_log {s : ℕ} (hsp : s ≤ Fintype.card ι) (σ : ℝ) :
    minimaxRisk (fun (θ : sparseVectors ι s) (a : EuclideanSpace ℝ ι) ↦
        ENNReal.ofReal (‖a - θ.val‖ ^ 2))
      ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
        measurable_subtypeVal) ≤
      ENNReal.ofReal (2 * σ ^ 2 * s * (1 + Real.log (Fintype.card ι / s))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (minimaxRisk_sparseVectors_zero σ).trans_le zero_le
  · rw [← sq_abs σ]
    exact minimaxRisk_sparseVectors_le_of_forall_integral_le fun _ hθ ↦
      softThreshold_sparse_risk_le_mul_one_add_log hs hsp (abs_nonneg σ) hθ

/-! ### The lower bound -/

/-- **Lower bound for the minimax risk over sparse vectors, without the logarithm.** For `s` at
most the dimension, the minimax risk over the `s`-sparse vectors in the Gaussian sequence model is
at least `σ² s / 16`. -/
theorem ofReal_sq_mul_div_le_minimaxRisk_sparseVectors {s : ℕ} (hsp : s ≤ Fintype.card ι)
    (σ : ℝ) :
    ENNReal.ofReal (σ ^ 2 * s / 16) ≤
      minimaxRisk (fun (θ : sparseVectors ι s) (a : EuclideanSpace ℝ ι) ↦
          ENNReal.ofReal (‖a - θ.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
          measurable_subtypeVal) := by
  classical
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := s)
    (by rwa [Finset.card_univ])
  -- The vertices of the cube `{0, σ}^S`.
  let θ (ω : S → Bool) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ if h : i ∈ S then (if ω ⟨i, h⟩ then σ else 0) else 0
  have hmem (ω : S → Bool) : θ ω ∈ sparseVectors ι s := by
    rw [mem_sparseVectors, ← hS, hammingNorm]
    refine Finset.card_le_card fun i hi ↦ ?_
    by_contra h
    simp [θ, h] at hi
  have hdist (ω ω' : S → Bool) : ‖θ ω - θ ω'‖ ^ 2 = σ ^ 2 * hammingDist ω ω' := by
    have hterm (k : S) : (θ ω - θ ω') k ^ 2 = if ω k ≠ ω' k then σ ^ 2 else 0 := by
      rcases h : ω k <;> rcases h' : ω' k <;> simp [θ, h, h']
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      simp [θ, hi], ← Finset.sum_coe_sort S, Finset.sum_congr rfl fun k _ ↦ hterm k,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hammingDist]
  have h := minimaxRisk_gaussianLocationKernel_ge_of_assouad hσ (p := (· ∈ sparseVectors ι s))
    hmem (c := σ ^ 2) (α := 1 / 2) (fun ω ω' ↦ (hdist ω ω').ge) fun ω ω' h ↦ by
      rw [hdist, h, Nat.cast_one, mul_one, div_mul_cancel_right₀ (pow_ne_zero 2 hσ), one_div]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have hsqrt : √(1 / 2 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 2 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc σ ^ 2 * s / 16 = σ ^ 2 / 8 * Fintype.card S * (1 - √(1 / 2 / 2)) := by
        rw [hsqrt, Fintype.card_coe, hS]
        ring
    _ ≤ _ := by
        gcongr
        exact le_max_right _ _

/-- **Lower bound for the minimax risk over sparse vectors.** In dimension `p = Fintype.card ι`,
the minimax risk over the `s`-sparse vectors in the Gaussian sequence model is at least
`σ² s log (p / s) / (256 log 2)`. The bound is `0` for `s = 0` and for `s ≥ p`. -/
theorem ofReal_mul_log_le_minimaxRisk_sparseVectors (s : ℕ) (σ : ℝ) :
    ENNReal.ofReal ((256 * Real.log 2)⁻¹ * σ ^ 2 * s * Real.log (Fintype.card ι / s)) ≤
      minimaxRisk (fun (θ : sparseVectors ι s) (a : EuclideanSpace ℝ ι) ↦
          ENNReal.ofReal (‖a - θ.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
          measurable_subtypeVal) := by
  set p := Fintype.card ι
  rcases le_or_gt (Real.log (p / s)) 0 with hL | hL
  · exact (ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL)).trans_le zero_le
  have hs : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hL
    · exact_mod_cast h
  have hsp : (s : ℝ) < p := (one_lt_div hs).1 ((Real.log_pos_iff (by positivity)).1 hL)
  have hp0 : (0 : ℝ) < p := hs.trans hsp
  rcases le_or_gt (25 * s) p with h25 | h25
  · -- Few nonzero coordinates: sparse regression with the identity design.
    have h := (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι)).ofReal_le_minimaxRisk_sparse_image
      (D := s) zero_le_one (chi := 1) (fun β _ ↦ by simp) σ
    refine (ENNReal.ofReal_le_ofReal ?_).trans <| h.trans <|
      minimaxRisk_le_minimaxRisk_of_forall_exists ?_
    · have hlog : Real.log (p / s) ≤ 2 * Real.log (p / (5 * s)) := by
        have h25' : (25 * s : ℝ) ≤ p := by exact_mod_cast h25
        rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow]
        refine Real.log_le_log (by positivity) ?_
        rw [div_pow, div_le_div_iff₀ hs (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h25' (mul_nonneg hp0.le hs.le)]
      calc (256 * Real.log 2)⁻¹ * σ ^ 2 * s * Real.log (p / s)
          ≤ (256 * Real.log 2)⁻¹ * σ ^ 2 * s * (2 * Real.log (p / (5 * s))) := by gcongr
        _ = (128 * Real.log 2)⁻¹ * (1 / 1) ^ 2 * σ ^ 2 * s * Real.log (p / (5 * s)) := by
          field_simp
          ring
    · rintro ⟨f, β, hβ, hf⟩
      have hmem : f ∈ sparseVectors ι s := by
        rw [hf, LinearMap.id_apply, mem_sparseVectors, hβ]
      exact ⟨⟨f, hmem⟩, by simp only [Kernel.comap_apply], le_rfl⟩
  · -- Many nonzero coordinates: the logarithm is at most `log 32`.
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (ofReal_sq_mul_div_le_minimaxRisk_sparseVectors (by exact_mod_cast hsp.le) σ)
    have h25' : (p : ℝ) < 25 * s := by exact_mod_cast h25
    have hlog : Real.log (p / s) ≤ 5 * Real.log 2 := by
      rw [← Nat.cast_ofNat (n := 5), ← Real.log_pow]
      refine Real.log_le_log (by positivity) ((div_le_iff₀ hs).2 ?_)
      linarith
    calc (256 * Real.log 2)⁻¹ * σ ^ 2 * s * Real.log (p / s)
        ≤ (256 * Real.log 2)⁻¹ * σ ^ 2 * s * (5 * Real.log 2) := by gcongr
      _ = 5 / 256 * (σ ^ 2 * s) := by field_simp
      _ ≤ σ ^ 2 * s / 16 := by linarith [mul_nonneg (sq_nonneg σ) hs.le]

/-! ### The rate -/

/-- **The minimax rate over sparse vectors** (Johnstone, Proposition 8.20). There are universal
constants `0 < c` and `0 < C` such that, in the Gaussian sequence model `Y = θ + σ ξ` in dimension
`p`, the minimax risk over the vectors with at most `s` nonzero coordinates lies between
`c σ² s log (p / s)` and `C σ² s log (p / s)` whenever `2 s ≤ p`. For `s = 0` or `σ = 0` all three
are `0`. -/
theorem sparse_minimax_rate :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (p s : ℕ) (σ : ℝ), 2 * s ≤ p →
        ENNReal.ofReal (c * σ ^ 2 * s * Real.log (p / s)) ≤
            minimaxRisk (fun (θ : sparseVectors (Fin p) s) (a : EuclideanSpace ℝ (Fin p)) ↦
                ENNReal.ofReal (‖a - θ.val‖ ^ 2))
              ((gaussianLocationKernel (EuclideanSpace ℝ (Fin p)) σ).comap Subtype.val
                measurable_subtypeVal) ∧
          minimaxRisk (fun (θ : sparseVectors (Fin p) s) (a : EuclideanSpace ℝ (Fin p)) ↦
                ENNReal.ofReal (‖a - θ.val‖ ^ 2))
              ((gaussianLocationKernel (EuclideanSpace ℝ (Fin p)) σ).comap Subtype.val
                measurable_subtypeVal) ≤
            ENNReal.ofReal (C * σ ^ 2 * s * Real.log (p / s)) := by
  refine ⟨(256 * Real.log 2)⁻¹, 2 + 2 / Real.log 2, by positivity, by positivity,
    fun p s σ hsp ↦ ⟨?_, ?_⟩⟩
  · simpa using ofReal_mul_log_le_minimaxRisk_sparseVectors (ι := Fin p) s σ
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (minimaxRisk_sparseVectors_zero σ).trans_le zero_le
  · have h := minimaxRisk_sparseVectors_le_of_forall_integral_le fun _ hθ ↦
      (softThreshold_sparse_risk_le (ι := Fin p) hs (by simpa using hsp) (abs_nonneg σ) hθ).2
    simpa using h

end TauCeti
