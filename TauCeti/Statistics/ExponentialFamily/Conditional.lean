/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.Tilted
public import TauCeti.Statistics.ExponentialFamily.Basic

import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Conditional exponential families

Let `ν` be a measure and `(T, S)` a joint sufficient statistic with natural parameter
`p = (η, ζ)`, so that the exponential family `P_p` has density proportional to
`exp (⟪η, T⟫ + ⟪ζ, S⟫)` with respect to `ν`. Conditioning on `S` removes the parameter `ζ`: the
conditional law of `T` given `S = s` is the exponential family with natural parameter `η` over a
base measure `κ s` that does not depend on `p`.

The conditional laws are described by the kernel `conditionalExponentialKernel κ η`, which tilts
each fibre `κ s` by `t ↦ ⟪η, t⟫` and normalizes it. On a fibre where `exp ⟪η, ·⟫` is not
integrable the normalizer is `0` (Bochner junk value), and the kernel returns the unnormalized
tilt; this never matters on the support of the marginal law of `S`.

## Main definitions

* `ProbabilityTheory.Kernel.conditionalExponentialKernel κ η`: the fibrewise normalized
  exponential tilt of `κ`.

## Main results

* `ProbabilityTheory.Kernel.conditionalExponentialKernel_apply_of_integrable`: on a fibre with an
  integrable weight, the kernel is Mathlib's normalized tilt `(κ s).tilted ⟪η, ·⟫`.
* `ProbabilityTheory.Kernel.conditionalExponentialKernel_withDensity_exp`: tilting the base kernel
  by `⟪η₀, ·⟫` shifts the natural parameter by `η₀`.
* `MeasureTheory.Measure.exists_kernel_conditional_exponential_family`: for a joint statistic
  `(T, S)` with `T` valued in a standard Borel (for instance finite-dimensional) inner product
  space, there is one s-finite kernel `κ` such that, for every natural parameter `p = (η, ζ)`,
  the joint law of `(S, T)` under `P_p` is the law of `S` composed with
  `conditionalExponentialKernel κ η`. Its normalizer is positive almost everywhere under that
  law of `S`.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Theorem 1.15.

The development is adapted from B. Braams, `lean-CKSD`
(https://github.com/bjbraams/lean-CKSD).
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal InnerProductSpace

namespace ProbabilityTheory.Kernel

section Kernel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace F]

/-- The **conditional exponential kernel**: each fibre `κ s` is tilted by `t ↦ ⟪η, t⟫` and divided
by its normalizer `∫ exp ⟪η, t⟫ ∂κ s`. On fibres where the normalizer is `0` (in particular where
`exp ⟪η, ·⟫` is not integrable) the fibre is tilted without normalization. -/
noncomputable def conditionalExponentialKernel (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) :
    Kernel F E :=
  κ.expTilt fun t ↦ inner ℝ η t

/-- Unfolding lemma for `conditionalExponentialKernel`. -/
theorem conditionalExponentialKernel_def (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) :
    conditionalExponentialKernel κ η = κ.withDensity fun s t ↦
      ENNReal.ofReal (exp (⟪η, t⟫_ℝ - log (∫ t', exp ⟪η, t'⟫_ℝ ∂κ s))) := by
  rw [conditionalExponentialKernel, expTilt_def]

/-- The conditional exponential kernel of an s-finite kernel is s-finite. -/
instance (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) :
    IsSFiniteKernel (conditionalExponentialKernel κ η) :=
  inferInstanceAs (IsSFiniteKernel (κ.expTilt fun t ↦ inner ℝ η t))

variable [OpensMeasurableSpace E]

/-- The fibres of the conditional exponential kernel, written as measures with a density. -/
theorem conditionalExponentialKernel_apply (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) (s : F) :
    conditionalExponentialKernel κ η s = (κ s).withDensity fun t ↦
      ENNReal.ofReal (exp (⟪η, t⟫_ℝ - log (∫ t', exp ⟪η, t'⟫_ℝ ∂κ s))) := by
  have ha : Measurable fun t : E ↦ ⟪η, t⟫_ℝ := (continuous_const.inner continuous_id).measurable
  exact κ.expTilt_apply ha s

/-- On a fibre where `exp ⟪η, ·⟫` is integrable, the conditional exponential kernel is the
normalized exponential tilt of the fibre. -/
theorem conditionalExponentialKernel_apply_of_integrable (κ : Kernel F E) [IsSFiniteKernel κ]
    {η : E} {s : F} (hη : Integrable (fun t ↦ exp ⟪η, t⟫_ℝ) (κ s)) :
    conditionalExponentialKernel κ η s = (κ s).tilted fun t ↦ ⟪η, t⟫_ℝ :=
  κ.expTilt_apply_of_integrable (continuous_const.inner continuous_id).measurable hη

/-- On a fibre `κ s ≠ 0` where `exp ⟪η, ·⟫` is integrable, the conditional exponential kernel is
a probability measure. -/
theorem isProbabilityMeasure_conditionalExponentialKernel_apply (κ : Kernel F E)
    [IsSFiniteKernel κ] {η : E} {s : F} [NeZero (κ s)]
    (hη : Integrable (fun t ↦ exp ⟪η, t⟫_ℝ) (κ s)) :
    IsProbabilityMeasure (conditionalExponentialKernel κ η s) := by
  rw [conditionalExponentialKernel_apply_of_integrable κ hη]
  exact isProbabilityMeasure_tilted hη

/-- On a fibre where `exp ⟪η, ·⟫` is not integrable, the normalizer is `0` and the conditional
exponential kernel is the unnormalized tilt of the fibre. -/
theorem conditionalExponentialKernel_apply_of_not_integrable (κ : Kernel F E) [IsSFiniteKernel κ]
    {η : E} {s : F} (hη : ¬Integrable (fun t ↦ exp ⟪η, t⟫_ℝ) (κ s)) :
    conditionalExponentialKernel κ η s =
      (κ s).withDensity fun t ↦ ENNReal.ofReal (exp ⟪η, t⟫_ℝ) := by
  rw [conditionalExponentialKernel_apply, integral_undef hη, log_zero]
  simp_rw [sub_zero]

omit [OpensMeasurableSpace E] in
/-- At parameter zero, a probability fibre is unchanged by the conditional exponential kernel. -/
@[simp]
theorem conditionalExponentialKernel_zero_apply (κ : Kernel F E) [IsSFiniteKernel κ]
    (s : F) [IsProbabilityMeasure (κ s)] : conditionalExponentialKernel κ 0 s = κ s := by
  rw [conditionalExponentialKernel_def]
  simp only [inner_zero_left]
  rw [← expTilt_def, expTilt_apply_of_integrable _ measurable_const (by simp)]
  simp

omit [OpensMeasurableSpace E] in
/-- At parameter zero, the conditional exponential kernel of a Markov kernel is unchanged. -/
@[simp]
theorem conditionalExponentialKernel_zero (κ : Kernel F E) [IsMarkovKernel κ] :
    conditionalExponentialKernel κ 0 = κ := by
  ext1 s
  exact conditionalExponentialKernel_zero_apply κ s

omit [OpensMeasurableSpace E] in
/-- A zero base fibre gives a zero conditional exponential fibre at every parameter. -/
@[simp]
theorem conditionalExponentialKernel_apply_eq_zero (κ : Kernel F E) [IsSFiniteKernel κ]
    (η : E) {s : F} (hs : κ s = 0) : conditionalExponentialKernel κ η s = 0 := by
  rw [conditionalExponentialKernel_def]
  exact Measure.absolutelyContinuous_zero_iff.mp
    (hs ▸ Kernel.withDensity_absolutelyContinuous _ s)

/-- Tilting the base kernel by `⟪η₀, ·⟫` shifts the natural parameter of the conditional
exponential kernel by `η₀`. -/
theorem conditionalExponentialKernel_withDensity_exp (κ : Kernel F E) [IsSFiniteKernel κ]
    (η₀ η : E) :
    conditionalExponentialKernel (κ.withDensity fun _ t ↦ (exp ⟪η₀, t⟫_ℝ).toNNReal) η =
      conditionalExponentialKernel κ (η₀ + η) := by
  have ha (ξ : E) : Measurable fun t : E ↦ ⟪ξ, t⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have hf : Measurable (Function.uncurry fun (_ : F) (t : E) ↦ (exp ⟪η₀, t⟫_ℝ).toNNReal) :=
    ((ha η₀).comp measurable_snd).exp.real_toNNReal
  have hZ (s : F) : ∫ t, exp ⟪η, t⟫_ℝ ∂(κ.withDensity
      (fun _ t ↦ (exp ⟪η₀, t⟫_ℝ).toNNReal)) s = ∫ t, exp ⟪η₀ + η, t⟫_ℝ ∂κ s := by
    rw [Kernel.integral_withDensity hf]
    simp_rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (exp_pos _).le,
      ← exp_add, ← inner_add_left]
  have hd (s : F) (t : E) :
      (exp ⟪η₀, t⟫_ℝ).toNNReal * ENNReal.ofReal
        (exp (⟪η, t⟫_ℝ - log (∫ t', exp ⟪η, t'⟫_ℝ ∂(κ.withDensity
          (fun _ t ↦ (exp ⟪η₀, t⟫_ℝ).toNNReal)) s))) =
      ENNReal.ofReal (exp (⟪η₀ + η, t⟫_ℝ - log (∫ t', exp ⟪η₀ + η, t'⟫_ℝ ∂κ s))) := by
    rw [hZ, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add, inner_add_left, add_sub_assoc]
  rw [conditionalExponentialKernel_def, conditionalExponentialKernel_def,
    ← Kernel.withDensity_mul hf (Kernel.measurable_uncurry_ofReal_exp_sub_log_integral _ (ha η))]
  exact congrArg (κ.withDensity) (funext fun s ↦ funext (hd s))

end Kernel

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open TauCeti ProbabilityTheory.Kernel

section Family

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [OpensMeasurableSpace F]

/-- **Conditional exponential families.** For a joint statistic `(T, S)` with values in real
inner product spaces, `T` taking values in a standard Borel space (for instance a
finite-dimensional one), there is a single s-finite kernel `κ` such that, for every natural
parameter `p = (η, ζ)`, the joint law of `(S, T)` under the exponential family `P_p` is the law of
`S` composed with `conditionalExponentialKernel κ η`: given `S`, the statistic `T` follows an
exponential family with natural parameter `η` alone. The same witness has a positive
normalizing integral at almost every value of `S`, at each natural parameter. -/
theorem exists_kernel_conditional_exponential_family [StandardBorelSpace E] (ν : Measure X)
    (T : X → E) (S : X → F) (hT : Measurable T) (hS : Measurable S) :
    ∃ (κ : Kernel F E) (_ : IsSFiniteKernel κ),
      ∀ p ∈ naturalParameterSpace ν (fun x ↦ WithLp.toLp 2 (T x, S x)),
        let P := exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p
        P.map (fun x ↦ (S x, T x)) =
          P.map S ⊗ₘ conditionalExponentialKernel κ (WithLp.ofLp p).1 ∧
          ∀ᵐ s ∂P.map S, 0 < ∫ t, exp ⟪(WithLp.ofLp p).1, t⟫_ℝ ∂κ s := by
  rcases (naturalParameterSpace ν fun x ↦ WithLp.toLp 2 (T x, S x)).eq_empty_or_nonempty
    with hemp | ⟨p₁, hp₁⟩
  · exact ⟨0, inferInstance, fun p hp ↦ by simp [hemp] at hp⟩
  set Q := (exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p₁).map
    (fun x ↦ (S x, T x))
  refine ⟨Q.condKernel.withDensity fun _ t ↦ (exp ⟪-(WithLp.ofLp p₁).1, t⟫_ℝ).toNNReal,
    inferInstance, fun p _ ↦ ?_⟩
  have ha : Measurable fun t : E ↦ ⟪(WithLp.ofLp (p - p₁)).1, t⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have hb : Measurable fun s : F ↦ ⟪(WithLp.ofLp (p - p₁)).2, s⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have h := Measure.tilted_compProd_eq_fst_compProd Q.fst Q.condKernel ha hb.aemeasurable
  have hpos := Measure.ae_pos_integral_exp_tilted_compProd Q.fst Q.condKernel ha
    (fun s ↦ ⟪(WithLp.ofLp (p - p₁)).2, s⟫_ℝ)
  rw [Q.disintegrate Q.condKernel, ← map_exponentialFamilyMeasure_prodMk_eq_tilted ν hT hS hp₁,
    Measure.fst_map_prodMk hS hT] at h hpos
  intro P
  have hshift : -(WithLp.ofLp p₁).1 + (WithLp.ofLp p).1 =
      (WithLp.ofLp (p - p₁)).1 := by simp [sub_eq_neg_add]
  constructor
  · rw [conditionalExponentialKernel_withDensity_exp, hshift]
    simpa only [conditionalExponentialKernel] using h
  · have hf : Measurable (Function.uncurry fun (_ : F) (t : E) ↦
        (exp ⟪-(WithLp.ofLp p₁).1, t⟫_ℝ).toNNReal) :=
      ((continuous_const.inner continuous_id).measurable.comp measurable_snd).exp.real_toNNReal
    simpa only [Kernel.integral_withDensity hf, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (exp_pos _).le, ← exp_add, ← inner_add_left, hshift] using hpos

end Family

end MeasureTheory.Measure
