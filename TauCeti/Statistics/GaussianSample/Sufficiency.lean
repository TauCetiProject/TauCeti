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

import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Diagonal
import TauCeti.Statistics.ExponentialFamily.Completeness
import TauCeti.Statistics.ExponentialFamily.Gaussian
import TauCeti.Statistics.ExponentialFamily.Sufficiency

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
coordinates coincide (`TauCeti.measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero`), so overriding the
exponential-family disintegration kernel on that boundary by the deterministic constant sample
extends sufficiency to zero-variance laws as well.

## Main results

* `TauCeti.measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero`: the Cauchy–Schwarz equality event
  `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` is null under a product of at least two σ-finite
  real measures, one of which has null singletons.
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

/-- For at least two σ-finite real measures, one of which has null singletons, the Cauchy–Schwarz
equality event `(∑ k, x k) ^ 2 = Fintype.card ι * ∑ k, x k ^ 2` (where all coordinates coincide)
has product measure zero. -/
theorem measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero [Nontrivial ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (i : ι) [NullSingletonClass (μ i)] :
    Measure.pi μ
      {x : ι → ℝ | (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2} = 0 := by
  obtain ⟨a, ha⟩ := exists_ne i
  refine measure_mono_null (fun x (hEq : (∑ k, x k) ^ 2 = (Fintype.card ι : ℝ) * ∑ k, x k ^ 2) ↦
    ?_) (ae_iff.mp (Measure.ae_eval_ne_eval μ ha))
  have hall := Multiset.eq_of_sq_sum_eq_card_mul_sum_sq (Finset.univ.val.map x) (by
    rw [Multiset.card_map, Multiset.map_map]
    simpa only [Finset.sum_eq_multiset_sum, ← Finset.card_univ, Finset.card_def,
      Function.comp_def] using hEq)
  exact not_not.mpr (hall (x a) (Multiset.mem_map_of_mem x (Finset.mem_univ a))
    (x i) (Multiset.mem_map_of_mem x (Finset.mem_univ i)))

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
    have _ : NullSingletonClass (gaussianReal (m θ) (v θ)) :=
      nullSingletonClass_gaussianReal hvpos.ne'
    have hnull : ((Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T) B = 0 := by
      rw [Measure.map_apply hT hB]
      exact measure_pi_sq_sum_eq_card_mul_sum_sq_eq_zero _ (Classical.arbitrary ι)
    have hae : K =ᵐ[(Measure.pi fun _ : ι ↦ gaussianReal (m θ) (v θ)).map T] K₀ := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
      rw [Kernel.piecewise_apply, ite_eq_right hq]
    rw [Measure.compProd_congr hae]
    exact hdis₀ (m θ, ⟨v θ, hvpos⟩)

/-- If the pairs `(m θ, v θ)` fill a set with nonempty interior, then so do the Gaussian natural
parameters `(m θ / v θ, -(2 * v θ)⁻¹)` of the indices `θ` with `0 < v θ`. -/
private theorem nonempty_interior_range_toLp_div_neg_inv {Θ : Type*} {m : Θ → ℝ} {v : Θ → ℝ≥0}
    (h : (interior (range fun θ ↦ (m θ, v θ))).Nonempty) :
    (interior (range fun θ : {θ // 0 < v θ} ↦
      WithLp.toLp 2 (m θ / (v θ : ℝ), -(2 * (v θ : ℝ))⁻¹))).Nonempty := by
  -- The inverse reparametrization, from natural parameters to mean and variance.
  let ψ : WithLp 2 (ℝ × ℝ) → ℝ × ℝ≥0 :=
    fun p ↦ (-p.fst / (2 * p.snd), (-(2 * p.snd))⁻¹.toNNReal)
  have hψ : ContinuousOn ψ {p | p.snd < 0} := by
    have hne (p : WithLp 2 (ℝ × ℝ)) (hp : p ∈ {p : WithLp 2 (ℝ × ℝ) | p.snd < 0}) :
        2 * p.snd ≠ 0 := mul_ne_zero two_ne_zero (ne_of_lt hp)
    exact ((by fun_prop : Continuous fun p : WithLp 2 (ℝ × ℝ) ↦ -p.fst).continuousOn.div
      (by fun_prop) hne).prodMk (continuous_real_toNNReal.comp_continuousOn
        (ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ neg_ne_zero.mpr (hne p hp)))
  obtain ⟨⟨a, w⟩, haw, hw⟩ : (interior (range fun θ ↦ (m θ, v θ)) ∩ {q | 0 < q.2}).Nonempty := by
    have hd : Dense {q : ℝ × ℝ≥0 | 0 < q.2} := by
      have h0 : {q : ℝ × ℝ≥0 | 0 < q.2} = univ ×ˢ Ioi 0 := by ext; simp
      rw [h0]
      exact dense_univ.prod (dense_iff_closure_eq.mpr (by simp))
    exact hd.inter_open_nonempty _ isOpen_interior h
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  refine ⟨WithLp.toLp 2 (a / (w : ℝ), -(2 * (w : ℝ))⁻¹), mem_interior.mpr ⟨_, ?_,
    hψ.isOpen_inter_preimage (t := interior (range fun θ ↦ (m θ, v θ)))
      (isOpen_lt (by fun_prop) continuous_const) isOpen_interior, ?_, ?_⟩⟩
  · rintro p ⟨hp, hpR⟩
    obtain ⟨θ, hθ⟩ := interior_subset hpR
    have hp' : p.snd < 0 := hp
    have hpos : 0 < (-(2 * p.snd))⁻¹ := inv_pos.mpr (by linarith)
    have hm : m θ = -p.fst / (2 * p.snd) := congrArg Prod.fst hθ
    have hv : v θ = (-(2 * p.snd))⁻¹.toNNReal := congrArg Prod.snd hθ
    have hv' : (v θ : ℝ) = (-(2 * p.snd))⁻¹ := by rw [hv, Real.coe_toNNReal _ hpos.le]
    have _ : p.snd ≠ 0 := hp'.ne
    refine ⟨⟨θ, hv ▸ Real.toNNReal_pos.mpr hpos⟩, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · simp only [hm, hv', WithLp.ofLp_fst]
      field_simp
    · simp only [hv', WithLp.ofLp_snd]
      field_simp
  · exact neg_lt_zero.mpr (by positivity)
  · have hψa : ψ (WithLp.toLp 2 (a / (w : ℝ), -(2 * (w : ℝ))⁻¹)) = (a, w) := by
      refine Prod.ext ?_ (NNReal.coe_injective ?_)
      · simp only [ψ, WithLp.toLp_fst, WithLp.toLp_snd]
        field_simp
      · have hval : (-(2 * -(2 * (w : ℝ))⁻¹))⁻¹ = w := by field_simp
        simp only [ψ, WithLp.toLp_snd, hval, Real.toNNReal_coe]
    rwa [mem_preimage, hψa]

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
    exact neg_lt_zero.mpr (by positivity)
  exact isCompleteStatistic_iff.mp hc g hg (fun θ ↦ hzero θ) ⟨θ, hv⟩

end TauCeti
