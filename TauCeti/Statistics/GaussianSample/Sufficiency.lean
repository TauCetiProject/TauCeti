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

import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Statistics.ExponentialFamily.Completeness
import TauCeti.Statistics.ExponentialFamily.Gaussian
import TauCeti.Statistics.ExponentialFamily.Sufficiency
import TauCeti.Statistics.GaussianSample.Basic

/-!
# Sufficiency and completeness for a two-parameter Gaussian sample

For independent real Gaussian observations `x : ι → ℝ` with unknown mean and variance, the
canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` (packaged in `WithLp 2 (ℝ × ℝ)`) is sufficient
for every family of i.i.d. Gaussian laws—including laws of variance zero—and complete for the
two-parameter Gaussian family (both with positive variance and with all nonnegative variances).

Positive-variance laws belong to the two-parameter Gaussian natural exponential family of
`TauCeti.Statistics.ExponentialFamily.Gaussian`, which gives sufficiency and completeness on the
open half-plane `{p | (WithLp.ofLp p).2 < 0}`. For samples of size at least two, positive-variance
laws assign probability zero to the boundary `(∑ i, x i) ^ 2 = n * ∑ i, x i ^ 2` where the
residual sum of squares vanishes
(`ProbabilityTheory.HasLaw.ae_pos_residualSumSquares_gaussianSample`), so overriding the
exponential-family disintegration kernel on that boundary by the deterministic constant sample
extends sufficiency to zero-variance laws as well.

## Main results

* `TauCeti.isSufficientStatistic_sum_prodMk_sum_sq_pi_gaussianReal`: sufficiency of
  `(∑ i, x i, ∑ i, x i ^ 2)` for every family of i.i.d. Gaussian laws.
* `TauCeti.isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal_of_var_pos`: completeness for
  the positive-variance two-parameter Gaussian sample family.
* `TauCeti.isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal`: completeness for the full
  two-parameter Gaussian sample family including zero variance.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Chapter 1.
* M. J. Schervish, *Theory of Statistics*, Springer, 1995, §2.1 and §2.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

private theorem measurable_toLp_sum_prodMk_sum_sq :
    Measurable fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2) :=
  ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
    ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).prodMk
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2))).measurable

/-- For at least two independent Gaussian observations of positive variance, the event where the
sample variance vanishes (`(∑ xᵢ)² = n ∑ xᵢ²`) has probability zero. -/
private theorem measure_pi_gaussianReal_sq_sum_eq_zero (h2 : 2 ≤ Fintype.card ι) (m : ℝ)
    {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun _ : ι ↦ gaussianReal m v)
      {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} = 0 := by
  have hpos := (HasLaw.id (μ := Measure.pi fun _ : ι ↦ gaussianReal m v))
    |>.ae_pos_residualSumSquares_gaussianSample hv h2
  refine measure_mono_null (fun x (hEq : (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2) ↦
    ?_) (ae_iff.mp hpos)
  have _ : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have h0 : residualSumSquares x = 0 := by
    rw [residualSumSquares_def, sum_sub_finiteMean_sq x 0]
    simp only [sub_zero, finiteMean_eq_inv_smul_sum, smul_eq_mul]
    field_simp
    linarith
  simp [h0]

/-- Sufficiency of `(∑ i, x i, ∑ i, x i ^ 2)` for i.i.d. Gaussian laws when `ι` has at least two
elements, obtained by overriding the positive-variance exponential-family disintegration kernel on
the boundary `{t ^ 2 = n * s}` with the point mass at the constant sample. -/
private theorem isSufficientStatistic_sum_prodMk_sum_sq_pi_gaussianReal_nontrivial [Nontrivial ι]
    {Θ : Type*} (m : Θ → ℝ) (v : Θ → ℝ≥0) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  let T : (ι → ℝ) → WithLp 2 (ℝ × ℝ) := fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)
  have hT : Measurable T := measurable_toLp_sum_prodMk_sum_sq
  have hsuf_pos : IsSufficientStatistic
      (fun θ : ℝ × {w : ℝ≥0 // 0 < w} ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2) T :=
    (volume : Measure (ι → ℝ)).isSufficientStatistic_exponentialFamilyMeasure hT
      (fun θ ↦ WithLp.toLp 2 (θ.1 / θ.2, -(2 * (θ.2 : ℝ))⁻¹))
      fun θ ↦
        (exponentialFamilyMeasure_volume_sum_prodMk_sum_sq_gaussianParam θ.1 θ.2.property).symm
  obtain ⟨_, K₀, hK₀, hdis₀⟩ := isSufficientStatistic_def.mp hsuf_pos
  let B : Set (WithLp 2 (ℝ × ℝ)) :=
    {q | (WithLp.ofLp q).1 ^ 2 = (Fintype.card ι : ℝ) * (WithLp.ofLp q).2}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun
      ((measurable_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable).pow_const 2)
      (measurable_const.mul (measurable_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable))
  let d : WithLp 2 (ℝ × ℝ) → ι → ℝ := fun q _ ↦ (WithLp.ofLp q).1 / Fintype.card ι
  have hd : Measurable d :=
    Measurable.of_eval fun _ ↦
      (measurable_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable).div_const _
  let K : Kernel (WithLp 2 (ℝ × ℝ)) (ι → ℝ) := Kernel.piecewise hB (Kernel.deterministic d hd) K₀
  refine isSufficientStatistic_def.mpr ⟨hT, K, inferInstance, fun θ ↦ ?_⟩
  by_cases hv : v θ = 0
  · have hpi : (Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)) =
        Measure.dirac (fun _ : ι ↦ m θ) := by
      simp [hv, gaussianReal_zero_var, Measure.pi_dirac]
    rw [hpi, Measure.map_dirac' (hT.prodMk measurable_id'), Measure.map_dirac' hT,
      Measure.dirac_compProd]
    have hmem : T (fun _ : ι ↦ m θ) ∈ B := by simp [B, T, mul_pow]; ring
    have hd_eq : d (T (fun _ : ι ↦ m θ)) = fun _ ↦ m θ := by
      ext _
      simp [d, T, mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr Fintype.card_ne_zero)]
    rw [Kernel.piecewise_apply, ite_eq_left hmem, Kernel.deterministic_apply, hd_eq,
      Measure.map_dirac' (measurable_const.prodMk measurable_id')]
  · have hvpos : 0 < v θ := pos_iff_ne_zero.mpr hv
    have hnull : ((Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T) B = 0 := by
      rw [Measure.map_apply hT hB]
      exact measure_pi_gaussianReal_sq_sum_eq_zero Fintype.one_lt_card (m θ) hvpos
    have hae : K =ᵐ[(Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T] K₀ := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      rw [Kernel.piecewise_apply, ite_eq_right hq]
    rw [Measure.compProd_congr hae]
    exact hdis₀ (m θ, ⟨v θ, hvpos⟩)

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is sufficient for every family of i.i.d.
Gaussian laws on `ι → ℝ`, including laws of variance zero. -/
theorem isSufficientStatistic_sum_prodMk_sum_sq_pi_gaussianReal {Θ : Type*} (m : Θ → ℝ)
    (v : Θ → ℝ≥0) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ))
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · refine (isSufficientStatistic_id _).comp_of_ae_leftInverse measurable_toLp_sum_prodMk_sum_sq
      (d := fun q _ ↦ (WithLp.ofLp q).1) (Measurable.of_eval fun _ ↦
        measurable_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable)
      fun _ ↦ ae_of_all _ fun x ↦ by
        ext i
        simp only [Function.comp_apply, WithLp.ofLp_toLp]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
          (fun h ↦ absurd (Finset.mem_univ i) h)]
  · exact isSufficientStatistic_sum_prodMk_sum_sq_pi_gaussianReal_nontrivial m v

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is complete for the two-parameter
Gaussian sample family with positive variance. -/
theorem isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal_of_var_pos :
    IsCompleteStatistic
      (fun θ : ℝ × {v : ℝ≥0 // 0 < v} ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2)
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero θ
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa only [Measure.pi_of_empty _ (0 : ι → ℝ), integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero θ).2
  have hU : {p : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp p).2 < 0} ⊆
      naturalParameterSpace (volume : Measure (ι → ℝ))
        (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
    rw [naturalParameterSpace_volume_sum_prodMk_sum_sq]
  have hUopen : IsOpen {p : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp p).2 < 0} :=
    isOpen_lt (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)) continuous_const
  have hc := isCompleteStatistic_exponentialFamilyMeasure
    (ν := (volume : Measure (ι → ℝ)))
    (fun x ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2))
    {p | (WithLp.ofLp p).2 < 0} (fun hne ↦ by rwa [hUopen.interior_eq]) hU
  have hparam : (WithLp.ofLp (WithLp.toLp 2 (θ.1 / (θ.2 : ℝ), -(2 * (θ.2 : ℝ))⁻¹))).2 < 0 := by
    have hv : (0 : ℝ) < θ.2 := by exact_mod_cast θ.2.property
    exact neg_lt_zero.mpr (by positivity)
  rw [← exponentialFamilyMeasure_volume_sum_prodMk_sum_sq_gaussianParam θ.1 θ.2.property]
  refine (isCompleteStatistic_iff.mp hc) g hg ?_ ⟨_, hparam⟩
  intro p
  have hp : (WithLp.ofLp p.val).2 < 0 := p.property
  rw [exponentialFamilyMeasure_volume_sum_prodMk_sum_sq hp]
  have hv : 0 < (-(2 * (WithLp.ofLp p.val).2))⁻¹.toNNReal := by
    rw [Real.toNNReal_pos]
    exact inv_pos.mpr (by linarith)
  exact hzero (-(WithLp.ofLp p.val).1 / (2 * (WithLp.ofLp p.val).2), ⟨_, hv⟩)

/-- The canonical statistic `(∑ i, x i, ∑ i, x i ^ 2)` is complete for the full two-parameter
Gaussian sample family `ℝ × ℝ≥0` (including zero variance). -/
theorem isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal :
    IsCompleteStatistic
      (fun θ : ℝ × ℝ≥0 ↦ Measure.pi fun _ : ι ↦ gaussianReal θ.1 θ.2)
      (fun x : ι → ℝ ↦ WithLp.toLp 2 (∑ i, x i, ∑ i, x i ^ 2)) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero ⟨m, v⟩
  by_cases hv : v = 0
  · subst hv
    simpa only [gaussianReal_zero_var, Measure.pi_dirac, integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero (m, 0)).2
  · exact (isCompleteStatistic_iff.mp
      isCompleteStatistic_sum_prodMk_sum_sq_pi_gaussianReal_of_var_pos) g hg
      (fun p ↦ hzero (p.1, p.2.val)) (m, ⟨v, pos_iff_ne_zero.mpr hv⟩)

end TauCeti
