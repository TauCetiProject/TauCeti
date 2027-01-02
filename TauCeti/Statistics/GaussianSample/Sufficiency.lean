/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Completeness.Basic
public import TauCeti.Statistics.Sufficiency.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Statistics.ExponentialFamily.Completeness
import TauCeti.Statistics.ExponentialFamily.Gaussian
import TauCeti.Statistics.ExponentialFamily.Sufficiency
import TauCeti.Statistics.GaussianSample.Basic

/-!
# Sufficiency and completeness for a two-parameter Gaussian sample

For independent real Gaussian observations `x : ι → ℝ` with unknown mean and variance, the
canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` (packaged in `WithLp 2 (ℝ × ℝ)`) is sufficient
for every family of i.i.d. Gaussian laws—including laws of variance zero—and complete for every
such family whose pairs of mean and variance fill a set with nonempty interior.

Positive-variance laws belong to the two-parameter Gaussian natural exponential family of
`TauCeti.Statistics.ExponentialFamily.Gaussian`, which gives sufficiency and completeness on the
open half-plane `{p | p.snd < 0}`. For samples of size at least two, positive-variance
laws assign probability zero to the boundary `(∑ i, x i) ^ 2 = n * ∑ i, x i ^ 2` where all
coordinates coincide, because the residual sum of squares is almost surely positive
(`ProbabilityTheory.HasLaw.ae_pos_residualSumSquares_gaussianSample`), so overriding the
exponential-family disintegration kernel on that boundary by the deterministic constant sample
extends sufficiency to zero-variance laws as well.

## Main results

* `TauCeti.isSufficientStatistic_sum_prodMk_sum_sq_pi_gaussianReal`: sufficiency of
  `(∑ i, x i, ∑ i, x i ^ 2)` for every family of i.i.d. Gaussian laws.
* `TauCeti.isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal`: completeness of
  `(∑ i, x i, ∑ i, x i ^ 2)` for i.i.d. Gaussian laws whose means and variances `(m θ, v θ)` range
  over a set with nonempty interior.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Chapter 1.
* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Theorems 2.21 and 2.74.

The completeness proof adapts the exponential-family and degenerate-case reduction of
`NNReal.isCompleteStatistic_finiteMean_gaussianSample` in
`TauCeti.Statistics.GaussianSample.Estimation`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is sufficient for every family of i.i.d.
Gaussian laws on `ι → ℝ`, including laws of variance zero. -/
theorem isSufficientStatistic_sum_prodMk_sum_sq_pi_gaussianReal {Θ : Type*} (m : Θ → ℝ)
    (v : Θ → ℝ≥0) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  let T : (ι → ℝ) → WithLp 2 (ℝ × ℝ) := fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
  have hT : Measurable T := by fun_prop
  rcases subsingleton_or_nontrivial ι with _ | _
  · refine (isSufficientStatistic_id _).comp_of_ae_leftInverse hT
      (d := fun q _ ↦ q.fst) (by fun_prop) fun _ ↦ ae_of_all _ fun x ↦ ?_
    ext i
    simpa [T] using Fintype.sum_subsingleton x i
  have hsuf_pos : IsSufficientStatistic
      (fun θ : ℝ × {w : ℝ≥0 // 0 < w} ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2) T :=
    (volume : Measure (ι → ℝ)).isSufficientStatistic_exponentialFamilyMeasure hT _ fun θ ↦
      pi_gaussianReal_eq_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq θ.1 θ.2.property
  obtain ⟨_, K₀, hK₀, hdis₀⟩ := isSufficientStatistic_def.mp hsuf_pos
  let B : Set (WithLp 2 (ℝ × ℝ)) := {q | q.fst ^ 2 = (Fintype.card ι : ℝ) * q.snd}
  have hB : MeasurableSet B := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let d : WithLp 2 (ℝ × ℝ) → ι → ℝ := fun q _ ↦ q.fst / Fintype.card ι
  have hd : Measurable d := by fun_prop
  let K : Kernel (WithLp 2 (ℝ × ℝ)) (ι → ℝ) := Kernel.piecewise hB (Kernel.deterministic d hd) K₀
  refine isSufficientStatistic_def.mpr ⟨hT, K, inferInstance, fun θ ↦ ?_⟩
  by_cases hv : v θ = 0
  · have hpi : (Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)) = Measure.dirac (fun _ ↦ m θ) := by
      simp [hv, gaussianReal_zero_var, Measure.pi_dirac]
    have hmem : T (fun _ : ι ↦ m θ) ∈ B := by simp [B, T, mul_pow]; ring
    have hd_eq : d (T (fun _ : ι ↦ m θ)) = fun _ ↦ m θ := by
      ext _
      simp [d, T, mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr Fintype.card_ne_zero)]
    rw [hpi, Measure.map_dirac' (hT.prodMk measurable_id'), Measure.map_dirac' hT,
      Measure.dirac_compProd, Kernel.piecewise_apply, ite_eq_left hmem, Kernel.deterministic_apply,
      hd_eq, Measure.map_dirac' (measurable_const.prodMk measurable_id')]
  · have hvpos : 0 < v θ := pos_iff_ne_zero.mpr hv
    have hnull : ((Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T) B = 0 := by
      rw [Measure.map_apply hT hB, measure_eq_zero_iff_ae_notMem]
      filter_upwards [HasLaw.id.ae_pos_residualSumSquares_gaussianSample hvpos
        Fintype.one_lt_card] with x hpos hx
      simp only [T, B, mem_preimage, mem_ofPred_eq, WithLp.toLp_fst, WithLp.toLp_snd] at hx
      refine hpos.ne' ?_
      rw [id_eq, residualSumSquares_def, sum_sub_finiteMean_sq x 0, finiteMean_eq_inv_smul_sum]
      simp only [sub_zero, smul_eq_mul, mul_pow, hx]
      field_simp
      ring
    have hae : K =ᵐ[(Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T] K₀ := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      rw [Kernel.piecewise_apply, ite_eq_right hq]
    rw [Measure.compProd_congr hae]
    exact hdis₀ (m θ, ⟨v θ, hvpos⟩)

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is complete for every family of i.i.d.
Gaussian laws whose means and variances `(m θ, v θ)` fill a set with nonempty interior in
`ℝ × ℝ≥0`; variance zero is allowed. The interior condition is needed only when some variance is
positive. In particular this covers the full families indexed by `ℝ × ℝ≥0` and by
`ℝ × {v : ℝ≥0 // 0 < v}`. -/
theorem isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal {Θ : Type*} (m : Θ → ℝ)
    (v : Θ → ℝ≥0)
    (hint : (∃ θ, 0 < v θ) → (interior (range fun θ ↦ (m θ, v θ))).Nonempty) :
    IsCompleteStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero θ
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa only [Measure.pi_of_empty _ (0 : ι → ℝ), integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero θ).2
  rcases eq_zero_or_pos (v θ) with hv | hv
  · simpa only [hv, gaussianReal_zero_var, Measure.pi_dirac, integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero θ).2
  have hc : IsCompleteStatistic
      (fun θ : {θ // 0 < v θ} ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
    refine (volume : Measure (ι → ℝ)).isCompleteStatistic_of_eq_exponentialFamilyMeasure _
      (fun θ ↦ pi_gaussianReal_eq_exponentialFamilyMeasure_volume_sum_prodMk_sum_sq (m θ)
        θ.property) (fun θ ↦ ?_)
      fun _ ↦ nonempty_interior_range_toLp_div_neg_inv (hint ⟨θ, hv⟩)
    have _ : (0 : ℝ) < v θ := by exact_mod_cast θ.property
    rw [naturalParameterSpace_volume_sum_prodMk_sum_sq]
    simp only [mem_ofPred_eq, WithLp.toLp_snd]
    exact neg_lt_zero.mpr (by positivity)
  exact isCompleteStatistic_iff.mp hc g hg (fun θ ↦ hzero θ) ⟨θ, hv⟩

end TauCeti
