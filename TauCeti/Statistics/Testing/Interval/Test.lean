/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Experiments.Tests

import TauCeti.Analysis.SpecialFunctions.Exp.TwoExponentials
import TauCeti.Statistics.Testing.Interval.Weight
import TauCeti.Statistics.Testing.NeymanPearson.ExponentialFamily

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
the level follow from the generalized Neyman–Pearson lemma in exponential families
(`TauCeti.integral_le_of_exponentialFamily_neyman_pearson`,
`TauCeti.integral_le_size_of_exponentialFamily_neyman_pearson`), with the likelihood-ratio threshold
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
`CKSD/Inference/Testing.lean` (`exists_intervalTest_integral_eq`, `exists_ump_interval_test`),
there for a structure of regular scalar exponential families.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {T : X → ℝ}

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
  obtain ⟨hZ₁, hZ₂⟩ : 0 < Z₁ ∧ 0 < Z₂ := by
    have := And.intro (integral_exp_pos (mem_naturalParameterSpace.mp hη₁))
      (integral_exp_pos (mem_naturalParameterSpace.mp hη₂))
    simpa only [Real.inner_apply] using this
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
    refine ((integrable_exp_inner_div_integral ν T η₂).const_mul Z₁).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul, Real.inner_apply]
    rw [← hZ₂d, hp₂ x]
    field_simp
  have hL1 : ∫ t, L t ∂μ₁ = 1 := by
    rw [hmapint L hLm, integral_exponentialFamilyMeasure_eq_integral_mul,
      integral_congr_ae (g := fun x ↦ exp (η₂ * T x) / Z₂)
        (ae_of_all _ fun x ↦ by beta_reduce; simp only [Real.inner_apply]; rw [hp₂ x]; ring),
      integral_div, ← hZ₂d, div_self hZ₂.ne']
  obtain ⟨a, ha0, ha1, ha⟩ := exists_setIntegral_comp_quantile_eq_mul μ₁ hLmono hLi hα
  rw [hL1, mul_one] at ha
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hW⟩ := exists_integral_intervalTest_mul_eq_setIntegral_quantile μ₁
    ⟨ha0, by linarith [hα.1]⟩ ⟨by linarith [hα.1], ha1⟩
  set c₁ := μ₁.quantile a
  set c₂ := μ₁.quantile (a + α)
  have hIm : Measurable fun t ↦ intervalTest t c₁ c₂ γ₁ γ₂ :=
    (isStatisticalTest_intervalTest measurable_id c₁ c₂ hγ₁ hγ₂).measurable
  refine ⟨c₁, c₂, γ₁, γ₂, μ₁.monotoneOn_quantile ⟨ha0, by linarith [hα.1]⟩
    ⟨by linarith [hα.1], ha1⟩ (by linarith [hα.1]), hγ₁, hγ₂, ?_, ?_⟩
  · have h := hW (fun _ ↦ 1) (integrable_const _)
    simp only [mul_one, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [hα.1] : a ≤ a + α), add_sub_cancel_left] at h
    rw [← hmapint _ hIm, h]
  · have e : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ =
        ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ * L (T x) ∂exponentialFamilyMeasure ν T η₁ := by
      simp only [integral_exponentialFamilyMeasure_eq_integral_mul, Real.inner_apply, ← hZ₁d,
        ← hZ₂d]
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
private theorem integral_intervalTest_le {η₁ η₂ θ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    (hη : η₁ < η₂) {α : ℝ}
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
    refine integral_le_size_of_exponentialFamily_neyman_pearson hη₁ hη₂ K₁ K₂ hφ hsize₁ hsize₂
      fun x ↦ ?_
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
private theorem integral_le_integral_intervalTest {η₁ η₂ θ : ℝ}
    (hη₁ : η₁ ∈ naturalParameterSpace ν T) (hη₂ : η₂ ∈ naturalParameterSpace ν T)
    (hθη : θ ∈ Ioo η₁ η₂) {α : ℝ}
    {c₁ c₂ γ₁ γ₂ : ℝ} (hc : c₁ ≤ c₂) (hφ : IsStatisticalTest fun x ↦ intervalTest (T x) c₁ c₂ γ₁ γ₂)
    (hsize₁ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₁ = α)
    (hsize₂ : ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T η₂ = α)
    {ψ : X → ℝ} (hψ : IsStatisticalTest ψ) (hψ₁ : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₁ ≤ α)
    (hψ₂ : ∫ x, ψ x ∂exponentialFamilyMeasure ν T η₂ ≤ α) :
    ∫ x, ψ x ∂exponentialFamilyMeasure ν T θ ≤
      ∫ x, intervalTest (T x) c₁ c₂ γ₁ γ₂ ∂exponentialFamilyMeasure ν T θ := by
  obtain ⟨A, B, hA, hB, hg⟩ := exists_mul_exp_add_mul_exp_le_one_of_mem_Icc
    (β₁ := η₁ - θ) (β₂ := η₂ - θ) (by linarith [hθη.1]) (by linarith [hθη.2]) c₁ c₂
  refine integral_le_of_exponentialFamily_neyman_pearson hη₁ hη₂ A B hφ hψ (fun x ↦ ?_)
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
    rcases hθ with hθ | hθ
    · rcases hθ.lt_or_eq with hθ | hθ
      · exact integral_intervalTest_le hη₁ hη₂ hη hc hφ h₁ h₂ (Or.inl hθ)
      · rw [hθ]; exact h₁.le
    · rcases hθ.lt_or_eq with hθ | hθ
      · exact integral_intervalTest_le hη₁ hη₂ hη hc hφ h₁ h₂ (Or.inr hθ)
      · rw [← hθ]; exact h₂.le
  · obtain ⟨hψt, hψl⟩ := hasTestLevel_iff.1 hψ
    have hψ₁ := hψl η₁ (Or.inl le_rfl)
    have hψ₂ := hψl η₂ (Or.inr le_rfl)
    simp only [testPower_def, P] at hψ₁ hψ₂ ⊢
    exact integral_le_integral_intervalTest hη₁ hη₂ hθ hc hφ h₁ h₂ hψt hψ₁ hψ₂

end TauCeti
