/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Experiments.Tests

import TauCeti.Analysis.SpecialFunctions.Exp.TwoExponentials
import TauCeti.Statistics.Testing.IntervalWeight
import TauCeti.Statistics.Testing.NeymanPearson

/-!
# Uniformly most powerful interval tests in one-parameter exponential families

Let `P_η = exponentialFamilyMeasure ν T η` be a one-parameter exponential family with a real
statistic `T` and a nonzero reference measure `ν`. For `η₁ < η₂` in the natural parameter space
and `α ∈ [0, 1)` there is an interval test `intervalTest (T x) c₁ c₂ γ₁ γ₂` of size exactly `α`
at `η₁` and at `η₂`. It is uniformly most powerful of level `α` for the null hypothesis
`η ≤ η₁ ∨ η ≥ η₂` against the alternative `η₁ < η < η₂`.

The sizes come from a window of quantile levels of the law of `T` under `η₁`: the likelihood
ratio `dP_{η₂}/dP_{η₁}` is an increasing function of `T`, so the intermediate value theorem
gives a window that carries the fraction `α` of it
(`TauCeti.exists_setIntegral_comp_quantile_eq_mul`), and the interval weight of that window
(`TauCeti.exists_integral_intervalTest_mul_eq_setIntegral_quantile`) is the test. Optimality and
the level follow from the generalized Neyman–Pearson lemma
(`TauCeti.integral_le_of_generalized_neyman_pearson`), with the likelihood-ratio threshold
`A e^{β₁ t} + B e^{β₂ t} ≤ 1` exactly on `[c₁, c₂]`
(`Real.exists_mul_exp_add_mul_exp_le_one_of_mem_Icc`).

## Main results

* `TauCeti.exists_ump_interval_test`: UMP interval tests in a one-parameter exponential family.

## References

* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Theorem 4.82, pp. 249–250, with
  Lemma 4.81, p. 248.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005,
  Theorem 3.7.1.

The proof is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Inference/Testing.lean` (`integral_le_of_exp_threshold`,
`integral_le_of_exp_threshold_flip`, `exists_intervalTest_integral_eq`,
`exists_ump_interval_test`), there for a structure of regular scalar exponential families.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {T : X → ℝ}

/-- An integral against `P_η` is the reference integral against the density
`e^{η T} / ∫ e^{η T} dν`. -/
private theorem integral_exponentialFamilyMeasure_eq_integral_mul (η : ℝ) (g : X → ℝ) :
    ∫ x, g x ∂exponentialFamilyMeasure ν T η =
      ∫ x, g x * (exp (η * T x) / ∫ y, exp (η * T y) ∂ν) ∂ν := by
  rw [integral_exponentialFamilyMeasure_eq_div, ← integral_div]
  simp only [Real.inner_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- On the natural parameter space the density `e^{η T} / ∫ e^{η T} dν` is integrable. -/
private theorem integrable_exp_mul_div {η : ℝ} (hη : η ∈ naturalParameterSpace ν T) :
    Integrable (fun x ↦ exp (η * T x) / ∫ y, exp (η * T y) ∂ν) ν := by
  rw [mem_naturalParameterSpace] at hη
  simp only [Real.inner_apply] at hη
  exact hη.div_const _

/-- On the natural parameter space of a nonzero reference measure the normalizing integral is
positive. -/
private theorem integral_exp_mul_pos [NeZero ν] {η : ℝ} (hη : η ∈ naturalParameterSpace ν T) :
    0 < ∫ y, exp (η * T y) ∂ν := by
  rw [mem_naturalParameterSpace] at hη
  simp only [Real.inner_apply] at hη
  exact integral_exp_pos hη

/-- **Generalized Neyman–Pearson comparison in a one-parameter exponential family.** If `φ`
rejects where `K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T} < 1` and accepts where it exceeds `1`, and
`ψ` satisfies the side conditions `Kᵢ E_{ζᵢ} ψ ≤ Kᵢ E_{ζᵢ} φ`, then `E_θ ψ ≤ E_θ φ`. -/
private theorem integral_le_of_exp_threshold [NeZero ν] {θ ζ₁ ζ₂ : ℝ}
    (hθ : θ ∈ naturalParameterSpace ν T) (hζ₁ : ζ₁ ∈ naturalParameterSpace ν T)
    (hζ₂ : ζ₂ ∈ naturalParameterSpace ν T) (K₁ K₂ : ℝ) {φ ψ : X → ℝ}
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ)
    (hthr : ∀ x, (K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) < 1 → φ x = 1) ∧
      (1 < K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) → φ x = 0))
    (h₁ : K₁ * ∫ x, ψ x ∂exponentialFamilyMeasure ν T ζ₁ ≤
      K₁ * ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₁)
    (h₂ : K₂ * ∫ x, ψ x ∂exponentialFamilyMeasure ν T ζ₂ ≤
      K₂ * ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₂) :
    ∫ x, ψ x ∂exponentialFamilyMeasure ν T θ ≤ ∫ x, φ x ∂exponentialFamilyMeasure ν T θ := by
  set p : ℝ → X → ℝ := fun s x ↦ exp (s * T x) / ∫ y, exp (s * T y) ∂ν with hp
  set Z : ℝ → ℝ := fun s ↦ ∫ y, exp (s * T y) ∂ν with hZ
  -- Change of reference parameter for the densities.
  have hch (ζ : ℝ) (hζ : ζ ∈ naturalParameterSpace ν T) (K : ℝ) (x : X) :
      K * (Z ζ / Z θ) * p ζ x = p θ x * (K * exp ((ζ - θ) * T x)) := by
    have hZζ := (integral_exp_mul_pos hζ).ne'
    have hZθ := (integral_exp_mul_pos hθ).ne'
    simp only [hp, hZ]
    rw [show ζ * T x = θ * T x + (ζ - θ) * T x by ring, exp_add]
    field_simp
  rw [integral_exponentialFamilyMeasure_eq_integral_mul,
    integral_exponentialFamilyMeasure_eq_integral_mul]
  refine integral_le_of_generalized_neyman_pearson (ι := Fin 2) ν (p θ) ![p ζ₁, p ζ₂]
    ![K₁ * (Z ζ₁ / Z θ), K₂ * (Z ζ₂ / Z θ)] (integrable_exp_mul_div hθ)
    (fun i ↦ by fin_cases i; exacts [integrable_exp_mul_div hζ₁, integrable_exp_mul_div hζ₂])
    φ ψ hφ hψ (ae_of_all _ fun x ↦ ?_) ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hch ζ₁ hζ₁,
      hch ζ₂ hζ₂, ← mul_add]
    have hpos : 0 < p θ x := div_pos (exp_pos _) (integral_exp_mul_pos hθ)
    exact ⟨fun h ↦ (hthr x).1 (by simpa using (mul_lt_iff_lt_one_right hpos).1 h),
      fun h ↦ (hthr x).2 (by simpa using (lt_mul_iff_one_lt_right hpos).1 h)⟩
  · have hZ₁ : 0 ≤ Z ζ₁ / Z θ :=
      div_nonneg (integral_exp_mul_pos hζ₁).le (integral_exp_mul_pos hθ).le
    have hZ₂ : 0 ≤ Z ζ₂ / Z θ :=
      div_nonneg (integral_exp_mul_pos hζ₂).le (integral_exp_mul_pos hθ).le
    rw [integral_exponentialFamilyMeasure_eq_integral_mul,
      integral_exponentialFamilyMeasure_eq_integral_mul] at h₁ h₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e₁ := mul_le_mul_of_nonneg_right h₁ hZ₁
    have e₂ := mul_le_mul_of_nonneg_right h₂ hZ₂
    linarith

/-- The flipped comparison: if `φ` has size `α` at `ζ₁` and `ζ₂`, accepts where
`K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T} < 1` and rejects where it exceeds `1`, then
`E_θ φ ≤ α`: this is `integral_le_of_exp_threshold` for `1 - φ` against the constant test
`1 - α`. -/
private theorem integral_le_of_exp_threshold_flip [NeZero ν] {θ ζ₁ ζ₂ : ℝ}
    (hθ : θ ∈ naturalParameterSpace ν T) (hζ₁ : ζ₁ ∈ naturalParameterSpace ν T)
    (hζ₂ : ζ₂ ∈ naturalParameterSpace ν T) (K₁ K₂ : ℝ) {α : ℝ}
    {φ : X → ℝ} (hφ : IsStatisticalTest φ)
    (h₁ : ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₁ = α)
    (h₂ : ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₂ = α)
    (hthr : ∀ x, (K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) < 1 → φ x = 0) ∧
      (1 < K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) → φ x = 1)) :
    ∫ x, φ x ∂exponentialFamilyMeasure ν T θ ≤ α := by
  have := isProbabilityMeasure_exponentialFamilyMeasure hζ₁
  have hα : α ∈ Icc (0 : ℝ) 1 := h₁ ▸ hφ.integral_mem_Icc _
  have hconst : IsStatisticalTest (fun _ : X ↦ 1 - α) :=
    IsStatisticalTest.const ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hside (ζ : ℝ) (hζ : ζ ∈ naturalParameterSpace ν T)
      (hζα : ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ = α) (K : ℝ) :
      K * ∫ x, (1 - α) ∂exponentialFamilyMeasure ν T ζ ≤
        K * ∫ x, (1 - φ x) ∂exponentialFamilyMeasure ν T ζ := by
    have := isProbabilityMeasure_exponentialFamilyMeasure hζ
    rw [hφ.integral_one_sub, hζα, integral_const, probReal_univ, one_smul]
  have key := integral_le_of_exp_threshold hθ hζ₁ hζ₂ K₁ K₂ hφ.one_sub hconst
    (fun x ↦ ⟨fun h ↦ by rw [(hthr x).1 h, sub_zero], fun h ↦ by rw [(hthr x).2 h, sub_self]⟩)
    (hside ζ₁ hζ₁ h₁ _) (hside ζ₂ hζ₂ h₂ _)
  have := isProbabilityMeasure_exponentialFamilyMeasure hθ
  rw [hφ.integral_one_sub, integral_const, probReal_univ, one_smul] at key
  linarith

/-- **Two-point size construction.** For `η₁ < η₂` in the natural parameter space some interval
test in `T` has size exactly `α ∈ [0, 1)` at `η₁` and at `η₂`. Its window of quantile levels of
the law of `T` under `η₁` is chosen by the intermediate value theorem applied to the likelihood
ratio `dP_{η₂} / dP_{η₁}`, an increasing function of `T`. -/
private theorem exists_intervalTest_integral_eq [NeZero ν] (hT : Measurable T) {η₁ η₂ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    (hη : η₁ < η₂) {α : ℝ} (hα : α ∈ Ico 0 1) :
    ∃ c₁ c₂ γ₁ γ₂ : ℝ, c₁ ≤ c₂ ∧ γ₁ ∈ Icc 0 1 ∧ γ₂ ∈ Icc 0 1 ∧
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α ∧
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α := by
  have := isProbabilityMeasure_exponentialFamilyMeasure hη₁
  set P₁ := exponentialFamilyMeasure ν T η₁
  set μ₁ := P₁.map T
  set Z₁ := ∫ y, exp (η₁ * T y) ∂ν with hZ₁d
  set Z₂ := ∫ y, exp (η₂ * T y) ∂ν with hZ₂d
  obtain ⟨hZ₁, hZ₂⟩ : 0 < Z₁ ∧ 0 < Z₂ := ⟨integral_exp_mul_pos hη₁, integral_exp_mul_pos hη₂⟩
  -- The likelihood ratio `dP_{η₂} / dP_{η₁}` as a function of the statistic.
  set L : ℝ → ℝ := fun t ↦ exp ((η₂ - η₁) * t) * (Z₁ / Z₂) with hL
  have hLmono : Monotone L := fun s t hst ↦ mul_le_mul_of_nonneg_right
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left hst (sub_pos.2 hη).le)) (div_pos hZ₁ hZ₂).le
  have hLm : Measurable L := by fun_prop
  have hp₂ (x : X) : exp (η₂ * T x) / Z₂ = exp (η₁ * T x) / Z₁ * L (T x) := by
    rw [hL, show η₂ * T x = η₁ * T x + (η₂ - η₁) * T x by ring, exp_add]
    field_simp
  have hmapint (g : ℝ → ℝ) (hg : Measurable g) : ∫ t, g t ∂μ₁ = ∫ x, g (T x) ∂P₁ :=
    integral_map hT.aemeasurable hg.aestronglyMeasurable
  have hLi : Integrable L μ₁ := by
    rw [integrable_map_measure hLm.aestronglyMeasurable hT.aemeasurable,
      integrable_exponentialFamilyMeasure_iff hη₁]
    refine ((integrable_exp_mul_div hη₂).const_mul Z₁).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul, Real.inner_apply]
    rw [← hZ₂d, hp₂ x]
    field_simp
  have hL1 : ∫ t, L t ∂μ₁ = 1 := by
    rw [hmapint L hLm, integral_exponentialFamilyMeasure_eq_integral_mul,
      integral_congr_ae (g := fun x ↦ exp (η₂ * T x) / Z₂)
        (ae_of_all _ fun x ↦ by beta_reduce; rw [hp₂ x]; ring), integral_div, ← hZ₂d,
      div_self hZ₂.ne']
  obtain ⟨a, ha0, ha1, ha⟩ := exists_setIntegral_comp_quantile_eq_mul μ₁ hLmono hLi hα
  rw [hL1, mul_one] at ha
  have haα : a ≤ a + α := by linarith [hα.1]
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hW⟩ :=
    exists_integral_intervalTest_mul_eq_setIntegral_quantile μ₁ ⟨ha0, by linarith⟩
      ⟨by linarith, ha1⟩
  set c₁ := μ₁.quantile a
  set c₂ := μ₁.quantile (a + α)
  have hIm : Measurable fun t ↦ intervalTest t c₁ c₂ γ₁ γ₂ :=
    (isStatisticalTest_intervalTest measurable_id c₁ c₂ hγ₁ hγ₂).measurable
  refine ⟨c₁, c₂, γ₁, γ₂, μ₁.monotoneOn_quantile ⟨ha0, by linarith [hα.1]⟩
    ⟨by linarith [hα.1], ha1⟩ haα, hγ₁, hγ₂, ?_, ?_⟩
  · have h := hW (fun _ ↦ 1) (integrable_const _)
    simp only [mul_one, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le haα,
      add_sub_cancel_left] at h
    rw [← hmapint _ hIm, h]
  · have e : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ =
        ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ * L (T x) ∂exponentialFamilyMeasure ν T η₁ := by
      rw [integral_exponentialFamilyMeasure_eq_integral_mul,
        integral_exponentialFamilyMeasure_eq_integral_mul, ← hZ₁d, ← hZ₂d]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by beta_reduce; rw [hp₂ x]; ring)
    rw [e, ← hmapint (fun t ↦ intervalTest t c₁ c₂ γ₁ γ₂ * L t) (hIm.mul hLm), hW L hLi, ha]

/-- The interval test in `T` vanishes where `g ∘ T > 1` and equals `1` where `g ∘ T < 1`, for
any `g` with `g ≤ 1` on `[c₁, c₂]` and `g ≥ 1` off `(c₁, c₂)`. -/
private theorem intervalTest_eq_of_le_one_iff {g : ℝ → ℝ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hg : ∀ t, (t ∈ Icc c₁ c₂ → g t ≤ 1) ∧ (t ∉ Ioo c₁ c₂ → 1 ≤ g t)) (γ₁ γ₂ t : ℝ) :
    (1 < g t → intervalTest t c₁ c₂ γ₁ γ₂ = 0) ∧ (g t < 1 → intervalTest t c₁ c₂ γ₁ γ₂ = 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ intervalTest_of_mem_Ioo (by_contra fun ht ↦
    ((hg t).2 ht).not_gt h) _ _⟩
  have ht : t ∉ Icc c₁ c₂ := fun ht ↦ ((hg t).1 ht).not_gt h
  simp only [mem_Icc, not_and_or, not_le] at ht
  refine intervalTest_of_notMem_Ioo (fun h' ↦ ht.elim (·.not_gt h'.1) (·.not_gt h'.2))
    ?_ ?_ _ _ <;> rintro rfl <;> rcases ht with ht | ht <;> linarith [ht, hc]

/-- **Level of the interval test.** Let the interval test in `T` have size `α` at `η₁ < η₂`.
At every parameter `θ` of the natural parameter space outside `[η₁, η₂]`, its power is at most
`α`: the generalized Neyman–Pearson lemma with the threshold
`K₁ e^{(η₁ - θ) t} + K₂ e^{(η₂ - θ) t}`, which exceeds `1` exactly where
`A e^{β₁ t} + B e^{β₂ t}` is below `1`. -/
private theorem integral_intervalTest_le [NeZero ν] {η₁ η₂ θ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    (hθ : θ ∈ naturalParameterSpace ν T) (hη : η₁ < η₂) {α : ℝ}
    {c₁ c₂ γ₁ γ₂ : ℝ} (hc : c₁ ≤ c₂) (hφ : IsStatisticalTest fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂)
    (hsize₁ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α)
    (hsize₂ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α)
    (hθη : θ < η₁ ∨ η₂ < θ) :
    ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T θ ≤ α := by
  have reduce (K₁ K₂ A B β₁ β₂ : ℝ)
      (hg : ∀ t, (t ∈ Icc c₁ c₂ → A * exp (β₁ * t) + B * exp (β₂ * t) ≤ 1) ∧
        (t ∉ Ioo c₁ c₂ → 1 ≤ A * exp (β₁ * t) + B * exp (β₂ * t)))
      (hw : ∀ t, ∃ w > 0, K₁ * exp ((η₁ - θ) * t) + K₂ * exp ((η₂ - θ) * t) - 1 =
        w * (1 - (A * exp (β₁ * t) + B * exp (β₂ * t)))) :
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T θ ≤ α := by
    refine integral_le_of_exp_threshold_flip hθ hη₁ hη₂ K₁ K₂ hφ hsize₁ hsize₂ fun x ↦ ?_
    obtain ⟨w, hw0, hwe⟩ := hw (T x)
    have h := intervalTest_eq_of_le_one_iff hc hg γ₁ γ₂ (T x)
    exact ⟨fun hlt ↦ h.1 (by nlinarith), fun hlt ↦ h.2 (by nlinarith)⟩
  rcases hθη with hθη | hθη
  · obtain ⟨A, B, hA, -, hg⟩ := exists_mul_exp_add_mul_exp_le_one_of_mem_Icc
      (β₁ := -(η₁ - θ)) (β₂ := (η₂ - θ) - (η₁ - θ)) (by linarith) (by linarith) c₁ c₂
    refine reduce (1 / A) (-B / A) A B _ _ hg fun t ↦ ⟨exp ((η₁ - θ) * t) / A, by positivity, ?_⟩
    rw [show -(η₁ - θ) * t = -((η₁ - θ) * t) by ring, exp_neg,
      show ((η₂ - θ) - (η₁ - θ)) * t = (η₂ - θ) * t - (η₁ - θ) * t by ring, exp_sub]
    field_simp
    ring
  · obtain ⟨A, B, -, hB, hg⟩ := exists_mul_exp_add_mul_exp_le_one_of_mem_Icc
      (β₁ := (η₁ - θ) - (η₂ - θ)) (β₂ := -(η₂ - θ)) (by linarith) (by linarith) c₁ c₂
    refine reduce (-A / B) (1 / B) A B _ _ hg fun t ↦ ⟨exp ((η₂ - θ) * t) / B, by positivity, ?_⟩
    rw [show -(η₂ - θ) * t = -((η₂ - θ) * t) by ring, exp_neg,
      show ((η₁ - θ) - (η₂ - θ)) * t = (η₁ - θ) * t - (η₂ - θ) * t by ring, exp_sub]
    field_simp
    ring

/-- **Optimality of the interval test.** Let the interval test in `T` have size `α` at
`η₁ < η₂`. At every `θ ∈ (η₁, η₂)` its power is at least that of every test `ψ` with power at
most `α` at `η₁` and at `η₂`: the generalized Neyman–Pearson lemma with the threshold
`A e^{(η₁ - θ) t} + B e^{(η₂ - θ) t}`, at most `1` exactly on `[c₁, c₂]`. -/
private theorem integral_le_integral_intervalTest [NeZero ν] {η₁ η₂ θ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    (hθ : θ ∈ naturalParameterSpace ν T) (hθη : θ ∈ Ioo η₁ η₂) {α : ℝ}
    {c₁ c₂ γ₁ γ₂ : ℝ} (hc : c₁ ≤ c₂) (hφ : IsStatisticalTest fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂)
    (hsize₁ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α)
    (hsize₂ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α)
    {ψ : X → ℝ} (hψ : IsStatisticalTest ψ) (hψ₁ : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₁ ≤ α)
    (hψ₂ : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₂ ≤ α) :
    ∫ x, ψ x ∂exponentialFamilyMeasure ν T θ ≤
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T θ := by
  obtain ⟨A, B, hA, hB, hg⟩ := exists_mul_exp_add_mul_exp_le_one_of_mem_Icc
    (β₁ := η₁ - θ) (β₂ := η₂ - θ) (by linarith [hθη.1]) (by linarith [hθη.2]) c₁ c₂
  refine integral_le_of_exp_threshold hθ hη₁ hη₂ A B hφ hψ (fun x ↦ ?_)
    (by rw [hsize₁]; exact mul_le_mul_of_nonneg_left hψ₁ hA.le)
    (by rw [hsize₂]; exact mul_le_mul_of_nonneg_left hψ₂ hB.le)
  have h := intervalTest_eq_of_le_one_iff hc hg γ₁ γ₂ (T x)
  exact ⟨h.2, h.1⟩

/-- **Uniformly most powerful interval tests** (Schervish, Theorem 4.82). Let
`P_η = exponentialFamilyMeasure ν T η` be a one-parameter exponential family with a measurable
real statistic `T` and a nonzero reference measure `ν`, indexed by a set `U` of parameters. For
`η₁ < η₂` in `U` and in the natural parameter space and `α ∈ [0, 1)`, some interval test
`intervalTest (T x) c₁ c₂ γ₁ γ₂` with `c₁ ≤ c₂` has power exactly `α` at `η₁` and at `η₂` and is
uniformly most powerful of level `α` for the null hypothesis `η ≤ η₁ ∨ η ≥ η₂` against the
alternative `η₁ < η < η₂`. -/
theorem exists_ump_interval_test [NeZero ν] (hT : Measurable T) (U : Set ℝ) (η₁ η₂ : U)
    (hη₁ : η₁.val ∈ naturalParameterSpace ν T) (hη₂ : η₂.val ∈ naturalParameterSpace ν T)
    (hη : η₁.val < η₂.val) {α : ℝ} (hα : α ∈ Ico 0 1) :
    let P := fun η : U ↦ exponentialFamilyMeasure ν T η.val
    ∃ c₁ c₂ γ₁ γ₂ : ℝ, c₁ ≤ c₂ ∧ γ₁ ∈ Icc 0 1 ∧ γ₂ ∈ Icc 0 1 ∧
      testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₁ = α ∧
      testPower P (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) η₂ = α ∧
      IsUniformlyMostPowerfulTest P {η | η.val ≤ η₁.val ∨ η₂.val ≤ η.val}
        {η | η₁.val < η.val ∧ η.val < η₂.val} α (fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂) := by
  intro P
  obtain ⟨c₁, c₂, γ₁, γ₂, hc, hγ₁, hγ₂, h₁, h₂⟩ := exists_intervalTest_integral_eq hT hη₁ hη₂ hη hα
  have hφ := isStatisticalTest_intervalTest hT c₁ c₂ hγ₁ hγ₂
  refine ⟨c₁, c₂, γ₁, γ₂, hc, hγ₁, hγ₂, (testPower_def _ _ _).trans h₁,
    (testPower_def _ _ _).trans h₂,
    .mk (.mk hφ fun θ hθ ↦ ?_) fun ψ hψ θ hθ ↦ ?_⟩
  · simp only [testPower_def, P]
    by_cases hθN : θ.val ∈ naturalParameterSpace ν T
    · rcases hθ with hθ | hθ
      · rcases hθ.lt_or_eq with hθ | hθ
        · exact integral_intervalTest_le hη₁ hη₂ hθN hη hc hφ h₁ h₂ (Or.inl hθ)
        · rw [hθ]; exact h₁.le
      · rcases hθ.lt_or_eq with hθ | hθ
        · exact integral_intervalTest_le hη₁ hη₂ hθN hη hc hφ h₁ h₂ (Or.inr hθ)
        · rw [← hθ]; exact h₂.le
    · rw [mem_naturalParameterSpace] at hθN
      rw [exponentialFamilyMeasure_def, tilted_of_not_integrable hθN, integral_zero_measure]
      exact hα.1
  · have hθN : θ.val ∈ naturalParameterSpace ν T :=
      (convex_iff_ordConnected.1 (convex_naturalParameterSpace ν T)).out hη₁ hη₂
        ⟨hθ.1.le, hθ.2.le⟩
    obtain ⟨hψt, hψl⟩ := hasTestLevel_iff.1 hψ
    have hψ₁ := hψl η₁ (Or.inl le_rfl)
    have hψ₂ := hψl η₂ (Or.inr le_rfl)
    simp only [testPower_def, P] at hψ₁ hψ₂ ⊢
    exact integral_le_integral_intervalTest hη₁ hη₂ hθN hθ hc hφ h₁ h₂ hψt hψ₁ hψ₂

end TauCeti
