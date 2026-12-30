/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Privacy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Data.Matrix.DotProduct
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Differential privacy: the Gaussian mechanism

The **Gaussian mechanism** `TauCeti.gaussianMechanism f s` releases a vector query `f D : ι → ℝ`
with independent centred Gaussian noise of standard deviation `s` added to each coordinate: its
output law is the product of the laws `N(f D j, s²)`.

For `s > 0` and inputs `D` and `D'` with query distance `d = ‖f D - f D'‖₂ > 0`, the privacy loss,
the logarithm of the ratio of the two densities, is under the output law at `D` a Gaussian variable
with mean `d² / (2 s²)` and variance `d² / s²`. It exceeds `ε` with probability
`1 - Φ(ε s / d - d / (2 s))`, and where it does not, the density at `D` is at most `e^ε` times that
at `D'`. So this probability can serve as the additive parameter `δ`. The bound of the Gaussian tail
by `e^{-r²/2} / 2` then gives the usual condition `s ≥ c Δ / ε` with `c² > 2 log (1.25 / δ)`.

## Main definitions

* `TauCeti.gaussianMechanism f s`: the Gaussian mechanism with standard deviation `s`.

## Main results

* `TauCeti.measureReal_gaussianMechanism_le`: the comparison of the output laws at two data sets.
* `TauCeti.isDifferentiallyPrivate_gaussianMechanism_of_le`: for `s > 0` and `ε ≥ 0`, the release is
  `(ε, δ)`-differentially private if `1 - Φ(ε s / Δ - Δ / (2 s)) ≤ δ` for a query of Euclidean
  sensitivity at most `Δ`.
* `TauCeti.isDifferentiallyPrivate_gaussianMechanism`: the condition with `c² > 2 log (1.25 / δ)`.

## References

* C. Dwork and A. Roth, *The algorithmic foundations of differential privacy*, Found. Trends
  Theor. Comput. Sci. 9 (2014), Theorem 3.22, p. 53, and Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {α X ι : Type*} [Fintype ι] {n : ℕ}

/-- The Gaussian mechanism: independent centred Gaussian noise of standard deviation `s` added to
each coordinate of a vector query `f D`. For `s = 0` it releases `f D` itself. -/
def gaussianMechanism (f : α → ι → ℝ) (s : ℝ≥0) (D : α) : Measure (ι → ℝ) :=
  Measure.pi fun j ↦ gaussianReal (f D j) (s ^ 2)

/-- The defining formula of the Gaussian mechanism. -/
theorem gaussianMechanism_def (f : α → ι → ℝ) (s : ℝ≥0) (D : α) :
    gaussianMechanism f s D = Measure.pi fun j ↦ gaussianReal (f D j) (s ^ 2) :=
  (rfl)

/-- The Gaussian mechanism releases probability measures. -/
instance isProbabilityMeasure_gaussianMechanism (f : α → ι → ℝ) (s : ℝ≥0) (D : α) :
    IsProbabilityMeasure (gaussianMechanism f s D) := by
  rw [gaussianMechanism_def]
  infer_instance

/-- Without noise the Gaussian mechanism releases the value of the query. -/
@[simp]
theorem gaussianMechanism_zero (f : α → ι → ℝ) (D : α) :
    gaussianMechanism f 0 D = Measure.dirac (f D) := by
  simp [gaussianMechanism_def, Measure.pi_dirac]

/-- For `s ≠ 0` the Gaussian mechanism has the product of the coordinate Gaussian densities as its
density with respect to Lebesgue measure. -/
theorem gaussianMechanism_eq_withDensity (f : α → ι → ℝ) {s : ℝ≥0} (hs : s ≠ 0) (D : α) :
    gaussianMechanism f s D =
      volume.withDensity fun y ↦ ∏ j, gaussianPDF (f D j) (s ^ 2) (y j) := by
  rw [gaussianMechanism_def,
    Probability.pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ pow_ne_zero 2 hs,
    volume_pi]

/-- The privacy loss exceeds `ε` with probability `1 - Φ(ε s / d - d / (2 s))`, where `d` is the
Euclidean distance of the two values of the query. -/
private theorem measureReal_pi_gaussianReal_setOf_lt (a b : ι → ℝ) {s d : ℝ≥0} (hs : s ≠ 0)
    (hd : d ≠ 0) (hab : (a - b) ⬝ᵥ (a - b) = (d : ℝ) ^ 2) (ε : ℝ) :
    (Measure.pi fun j ↦ gaussianReal (a j) (s ^ 2)).real
        {y | ε < ((a - b) ⬝ᵥ (y - a) + (a - b) ⬝ᵥ (a - b) / 2) / s ^ 2} =
      1 - cdf (gaussianReal 0 1) (ε * s / d - d / (2 * s)) := by
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hd0 : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hd
  set T : ℝ := ε * s ^ 2 - d ^ 2 / 2 + (a - b) ⬝ᵥ a
  have hset : {y : ι → ℝ | ε < ((a - b) ⬝ᵥ (y - a) + (a - b) ⬝ᵥ (a - b) / 2) / s ^ 2} =
      (fun y ↦ (a - b) ⬝ᵥ y) ⁻¹' (Set.Iic T)ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iic, not_le,
      lt_div_iff₀ (pow_pos hs0 2), hab, dotProduct_sub, T]
    constructor <;> intro h <;> linarith
  have hvar : ∑ j, s ^ 2 * ‖(a - b) j‖₊ ^ 2 = (s * d) ^ 2 := by
    ext
    push_cast
    rw [mul_pow, ← hab, dotProduct, Finset.mul_sum]
    simp only [Real.norm_eq_abs, sq_abs, sq ((a - b) _)]
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic.compl,
    Probability.map_dotProduct_pi_gaussianReal, hvar, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real,
    Probability.cdf_gaussianReal_eq_cdf_zero_one _ (pow_ne_zero 2 (mul_ne_zero hs hd))]
  congr 2
  rw [NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg _), NNReal.coe_mul]
  simp only [T]
  field_simp
  ring

/-- **The output laws of the Gaussian mechanism at two inputs.** For `s > 0`, if the query values at
`D` and `D'` have the Euclidean distance `d > 0`, then for every event `A` and every real `ε` the
probability of `A` at `D` is at most `e^ε` times that at `D'` plus
`1 - Φ(ε s / d - d / (2 s))`. -/
theorem measureReal_gaussianMechanism_le (f : α → ι → ℝ) {s : ℝ≥0} (hs : s ≠ 0) {D D' : α}
    (hD : f D ≠ f D') (ε : ℝ) (A : Set (ι → ℝ)) :
    (gaussianMechanism f s D).real A ≤ exp ε * (gaussianMechanism f s D').real A +
      (1 - cdf (gaussianReal 0 1) (ε * s / √(∑ j, (f D j - f D' j) ^ 2) -
        √(∑ j, (f D j - f D' j) ^ 2) / (2 * s))) := by
  set a := f D
  set b := f D'
  let L := fun y : ι → ℝ ↦ ((a - b) ⬝ᵥ (y - a) + (a - b) ⬝ᵥ (a - b) / 2) / s ^ 2
  have hdens : gaussianMechanism f s D =
      (gaussianMechanism f s D').withDensity (fun y ↦ ENNReal.ofReal (exp (L y))) := by
    have h := Probability.map_add_right_pi_gaussianReal_eq_withDensity b (fun _ ↦ s ^ 2)
      (a := a - b) fun _ he ↦ (pow_ne_zero 2 hs he).elim
    rw [Probability.pi_gaussianReal_map_add_const] at h
    simp only [Pi.sub_apply, add_sub_cancel] at h
    rw [gaussianMechanism_def, gaussianMechanism_def, h]
    apply withDensity_congr_ae
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simp only [L, dotProduct, Pi.sub_apply, NNReal.coe_pow, Finset.sum_div,
      ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hac : gaussianMechanism f s D ≪ gaussianMechanism f s D' := by
    rw [hdens]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (gaussianMechanism f s D).rnDeriv (gaussianMechanism f s D')
      =ᵐ[gaussianMechanism f s D']
      fun y ↦ ENNReal.ofReal (exp (L y)) := by
    rw [hdens]
    exact Measure.rnDeriv_withDensity _ (by unfold L; fun_prop)
  have hpos := Matrix.dotProduct_self_pos_iff.2 (sub_ne_zero.2 hD)
  simp only [Matrix.dotProduct_self_eq_sum_sq, Pi.sub_apply] at hpos
  have hloss := measureReal_pi_gaussianReal_setOf_lt a b hs (d := NNReal.sqrt
    (∑ j, (a j - b j) ^ 2).toNNReal) (by simpa using hpos)
    (by simp [Matrix.dotProduct_self_eq_sum_sq, Pi.sub_apply, hpos.le]) ε
  rw [← gaussianMechanism_def, Real.coe_sqrt, Real.coe_toNNReal _ hpos.le] at hloss
  refine (measureReal_mono (subset_toMeasurable (gaussianMechanism f s D') A)).trans ?_
  refine (Measure.measureReal_le_mul_add_measureReal_lt_rnDeriv hac
    (measurableSet_toMeasurable _ _) (exp ε).toNNReal).trans ?_
  rw [Real.coe_toNNReal _ (exp_pos ε).le, ← hloss]
  refine add_le_add (by simp only [measureReal_def, measure_toMeasurable, le_refl]) ?_
  apply le_of_eq
  apply measureReal_congr
  filter_upwards [hac.ae_le hrn] with y hy
  simp only [ENNReal.ofNNReal_toNNReal, hy, L]
  rw [ENNReal.ofReal_lt_ofReal_iff (exp_pos _), exp_lt_exp]

/-- **Gaussian mechanism**, general form. The Gaussian mechanism with standard deviation `s > 0` is
`(ε, δ)`-differentially private, for `ε ≥ 0` and a query whose Euclidean sensitivity over
neighbouring data sets is at most `Δ`, as soon as `1 - Φ(ε s / Δ - Δ / (2 s)) ≤ δ`. -/
theorem isDifferentiallyPrivate_gaussianMechanism_of_le [DecidableEq X] (f : (Fin n → X) → ι → ℝ)
    {Δ ε δ : ℝ} {s : ℝ≥0} (hs : s ≠ 0) (hε : 0 ≤ ε)
    (hsens : ∀ D D', hammingDist D D' ≤ 1 → √(∑ j, (f D j - f D' j) ^ 2) ≤ Δ)
    (hδ : 1 - cdf (gaussianReal 0 1) (ε * s / Δ - Δ / (2 * s)) ≤ δ) :
    IsDifferentiallyPrivate (gaussianMechanism f s) ε δ := by
  refine isDifferentiallyPrivate_iff.2 fun D D' hD A _ ↦ ?_
  have hδ0 : 0 ≤ δ := (sub_nonneg.2 (cdf_le_one _ _)).trans hδ
  by_cases hf : f D = f D'
  · rw [gaussianMechanism_def, gaussianMechanism_def, hf]
    exact (le_mul_of_one_le_left measureReal_nonneg (one_le_exp hε)).trans
      (le_add_of_nonneg_right hδ0)
  refine (measureReal_gaussianMechanism_le f hs hf ε A).trans (add_le_add_right ?_ _)
  refine (sub_le_sub_left (monotone_cdf _ ?_) _).trans hδ
  have hd := Real.sqrt_pos.2 (Matrix.dotProduct_self_pos_iff.2 (sub_ne_zero.2 hf))
  simp only [Matrix.dotProduct_self_eq_sum_sq, Pi.sub_apply] at hd
  have := hsens D D' hD
  gcongr

/-- The bound of the tail probability `1 - Φ(r)` under the usual condition on `c`. -/
private theorem one_sub_cdf_le_of_two_mul_log_lt {c ε δ r : ℝ} (hc : 0 < c) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hc2 : 2 * log (1.25 / δ) < c ^ 2) (hr : c - ε / (2 * c) ≤ r) :
    1 - cdf (gaussianReal 0 1) r ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_le_self _ (cdf_nonneg _ _)).trans hδ1
  refine (sub_le_sub_left (monotone_cdf _ hr) _).trans ?_
  set r₀ := c - ε / (2 * c)
  have hexp : exp (-(c ^ 2 / 2)) ≤ 4 / 5 * δ := by
    have h : log (1.25 / δ) = -log (4 / 5 * δ) := by
      rw [← log_inv]
      congr 1
      field_simp
      norm_num
    rw [← exp_log (show 0 < 4 / 5 * δ by positivity), exp_le_exp]
    linarith
  rcases le_or_gt 0 r₀ with hr₀ | hr₀
  · -- `r₀² ≥ c² - 1`, and `e^{1/2} ≤ 5/2`
    have hsq : c ^ 2 - 1 ≤ r₀ ^ 2 := by
      have h : r₀ ^ 2 = c ^ 2 - ε + (ε / (2 * c)) ^ 2 := by
        simp only [r₀]
        field_simp
        ring
      linarith [sq_nonneg (ε / (2 * c))]
    have hhalf : exp (1 / 2) ≤ 5 / 2 := by
      have h := add_one_le_exp (-(1 / 2 : ℝ))
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at h
      exact h.trans (by norm_num)
    calc 1 - cdf (gaussianReal 0 1) r₀ ≤ exp (-r₀ ^ 2 / 2) / 2 :=
          Probability.one_sub_cdf_gaussianReal_le_exp_div_two hr₀
      _ ≤ exp (1 / 2 + -(c ^ 2 / 2)) / 2 := by gcongr; linarith
      _ ≤ 5 / 2 * (4 / 5 * δ) / 2 := by rw [exp_add]; gcongr
      _ = δ := by ring
  · -- `c² < 1/2`, so `δ > 15/16`, and `r₀ ≥ -1/4` because `c² > 2/5`
    have hc3 : c ^ 2 < 1 / 2 := by
      have h := (sub_neg.1 hr₀).trans_le (div_le_div_of_nonneg_right hε1 (by positivity))
      rw [lt_div_iff₀ (by positivity)] at h
      linarith
    have h1 := add_one_le_exp (-(c ^ 2 / 2))
    have hc4 : 5 / 8 < c := lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith)
    have hr₁ : -(1 / 4) ≤ r₀ := by
      have h : ε / (2 * c) ≤ 4 / 5 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have h := Probability.cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1 le_rfl
      (neg_nonneg.2 hr₀.le)
    rw [Probability.cdf_gaussianReal_zero_one_neg, Probability.cdf_gaussianReal_self 0 one_ne_zero,
      sub_zero, Probability.gaussianPDFReal_self, NNReal.coe_one, mul_one] at h
    have hK : (√(2 * π))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [two_le_pi]))
    linarith [h.trans (mul_le_of_le_one_right (neg_nonneg.2 hr₀.le) hK)]

/-- **Gaussian mechanism** (Dwork–Roth, Thm 3.22). For `0 < ε ≤ 1`, `δ > 0`, `c > 0` with
`c² > 2 log (1.25 / δ)`, and a query whose Euclidean sensitivity over neighbouring data sets is at
most `Δ`, the Gaussian mechanism with standard deviation `s ≥ c Δ / ε` is
`(ε, δ)`-differentially private. -/
theorem isDifferentiallyPrivate_gaussianMechanism [DecidableEq X] (f : (Fin n → X) → ι → ℝ)
    {Δ ε δ c : ℝ} {s : ℝ≥0} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hc : 0 < c)
    (hc2 : 2 * log (1.25 / δ) < c ^ 2) (hs : c * Δ / ε ≤ s)
    (hsens : ∀ D D', hammingDist D D' ≤ 1 → √(∑ j, (f D j - f D' j) ^ 2) ≤ Δ) :
    IsDifferentiallyPrivate (gaussianMechanism f s) ε δ := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · -- the query is constant on neighbouring data sets
    refine (isDifferentiallyPrivate_of_forall_eq fun D D' hD ↦ ?_).mono hε.le hδ.le
    have hf : f D = f D' := by
      by_contra h
      have hd := Real.sqrt_pos.2 (Matrix.dotProduct_self_pos_iff.2 (sub_ne_zero.2 h))
      simp only [Matrix.dotProduct_self_eq_sum_sq, Pi.sub_apply] at hd
      exact hd.not_ge ((hsens D D' hD).trans hΔ)
    rw [gaussianMechanism_def, gaussianMechanism_def, hf]
  have hs0 : (0 : ℝ) < s := (by positivity : 0 < c * Δ / ε).trans_le hs
  refine isDifferentiallyPrivate_gaussianMechanism_of_le f (NNReal.coe_ne_zero.1 hs0.ne') hε.le
    hsens (one_sub_cdf_le_of_two_mul_log_lt hc hε1 hδ hc2 (sub_le_sub ?_ ?_))
  · rw [le_div_iff₀ hΔ, mul_comm ε]
    exact (div_le_iff₀ hε).1 hs
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_le_iff₀ hε).1 hs]

end TauCeti
