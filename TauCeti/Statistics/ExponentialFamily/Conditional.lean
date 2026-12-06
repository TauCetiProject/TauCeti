/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.Probability.Kernel.Composition.Tilted
public import TauCeti.Statistics.ExponentialFamily.Basic

import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.Tilted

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

* `TauCeti.conditionalExponentialKernel κ η`: the fibrewise normalized exponential tilt of `κ`.

## Main results

* `TauCeti.conditionalExponentialKernel_apply_of_integrable`: on a fibre with an integrable
  weight, the kernel is Mathlib's normalized tilt `(κ s).tilted ⟪η, ·⟫`.
* `TauCeti.conditionalExponentialKernel_withDensity_exp`: tilting the base kernel by `⟪η₀, ·⟫`
  shifts the natural parameter by `η₀`.
* `TauCeti.exists_kernel_conditional_exponential_family`: for a joint statistic `(T, S)`, with
  `T` valued in a standard Borel (for instance finite-dimensional) inner product space, there is
  one s-finite kernel `κ` such that, for every natural parameter `p = (η, ζ)`, the joint law of
  `(S, T)` under `P_p` is the law of `S` composed with `conditionalExponentialKernel κ η`.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9, 1986,
  Theorem 1.15.

The development is adapted from B. Braams, `lean-CKSD`
(https://github.com/bjbraams/lean-CKSD).
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal InnerProductSpace

namespace TauCeti

/-- **Change of natural parameter.** The exponential family at any parameter `p` is the family at
a parameter `p₁` of the natural parameter space tilted by `⟪p - p₁, T ·⟫`. -/
theorem exponentialFamilyMeasure_eq_tilted {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Measure X} {T : X → E} {p₁ : E}
    (hp₁ : p₁ ∈ naturalParameterSpace ν T) (p : E) :
    exponentialFamilyMeasure ν T p =
      (exponentialFamilyMeasure ν T p₁).tilted fun x ↦ ⟪p - p₁, T x⟫_ℝ := by
  rw [exponentialFamilyMeasure_def, exponentialFamilyMeasure_def,
    tilted_tilted (mem_naturalParameterSpace.1 hp₁)]
  congr 1 with x
  rw [Pi.add_apply, inner_sub_left, add_sub_cancel]

section Kernel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace F]

/-- The **conditional exponential kernel**: each fibre `κ s` is tilted by `t ↦ ⟪η, t⟫` and divided
by its normalizer `∫ exp ⟪η, t⟫ ∂κ s`. On fibres where the normalizer is `0` (in particular where
`exp ⟪η, ·⟫` is not integrable) the fibre is tilted without normalization. -/
noncomputable def conditionalExponentialKernel (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) :
    Kernel F E :=
  κ.withDensity fun s t ↦ ENNReal.ofReal
    (Real.exp (inner ℝ η t - Real.log (∫ t', Real.exp (inner ℝ η t') ∂κ s)))

/-- Unfolding lemma for `conditionalExponentialKernel`. -/
theorem conditionalExponentialKernel_def (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) :
    conditionalExponentialKernel κ η = κ.withDensity fun s t ↦
      ENNReal.ofReal (exp (⟪η, t⟫_ℝ - log (∫ t', exp ⟪η, t'⟫_ℝ ∂κ s))) := (rfl)

/-- The conditional exponential kernel of an s-finite kernel is s-finite. -/
instance (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) :
    IsSFiniteKernel (conditionalExponentialKernel κ η) :=
  Kernel.isSFiniteKernel_withDensity_ofReal κ _

variable [OpensMeasurableSpace E]

/-- The fibres of the conditional exponential kernel, written as measures with a density. -/
theorem conditionalExponentialKernel_apply (κ : Kernel F E) [IsSFiniteKernel κ] (η : E) (s : F) :
    conditionalExponentialKernel κ η s = (κ s).withDensity fun t ↦
      ENNReal.ofReal (exp (⟪η, t⟫_ℝ - log (∫ t', exp ⟪η, t'⟫_ℝ ∂κ s))) := by
  have ha : Measurable fun t : E ↦ ⟪η, t⟫_ℝ := (continuous_const.inner continuous_id).measurable
  exact Kernel.withDensity_apply _ (κ.measurable_uncurry_ofReal_exp_sub_log_integral ha) _

/-- On a fibre where `exp ⟪η, ·⟫` is integrable, the conditional exponential kernel is the
normalized exponential tilt of the fibre. -/
theorem conditionalExponentialKernel_apply_of_integrable (κ : Kernel F E) [IsSFiniteKernel κ]
    {η : E} {s : F} (hη : Integrable (fun t ↦ exp ⟪η, t⟫_ℝ) (κ s)) :
    conditionalExponentialKernel κ η s = (κ s).tilted fun t ↦ ⟪η, t⟫_ℝ :=
  κ.withDensity_exp_sub_log_integral_apply (continuous_const.inner continuous_id).measurable hη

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

/-- At the natural parameter `0` the conditional exponential kernel of a Markov kernel is the
kernel itself. -/
@[simp]
theorem conditionalExponentialKernel_zero (κ : Kernel F E) [IsMarkovKernel κ] :
    conditionalExponentialKernel κ 0 = κ := by
  ext1 s
  rw [conditionalExponentialKernel_apply_of_integrable _ (by simp)]
  simp

/-- Tilting the base kernel by `⟪η₀, ·⟫` shifts the natural parameter of the conditional
exponential kernel by `η₀`. -/
theorem conditionalExponentialKernel_withDensity_exp (κ : Kernel F E) [IsSFiniteKernel κ]
    (η₀ η : E) :
    conditionalExponentialKernel (κ.withDensity fun _ t ↦ ENNReal.ofReal (exp ⟪η₀, t⟫_ℝ)) η =
      conditionalExponentialKernel κ (η₀ + η) := by
  have ha (ξ : E) : Measurable fun t : E ↦ ⟪ξ, t⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  ext1 s
  have hZ : ∫ t, exp ⟪η, t⟫_ℝ ∂(κ s).withDensity (fun t ↦ ENNReal.ofReal (exp ⟪η₀, t⟫_ℝ)) =
      ∫ t, exp ⟪η₀ + η, t⟫_ℝ ∂κ s := by
    rw [integral_withDensity_eq_integral_toReal_smul (ha η₀).exp.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, ← exp_add, inner_add_left]
  rw [conditionalExponentialKernel_apply, conditionalExponentialKernel_apply,
    Kernel.withDensity_apply _ ((ha η₀).comp measurable_snd).exp.ennreal_ofReal, hZ,
    ← withDensity_mul _ (ha η₀).exp.ennreal_ofReal (g := fun t ↦
      ENNReal.ofReal (exp (⟪η, t⟫_ℝ - log (∫ t, exp ⟪η₀ + η, t⟫_ℝ ∂κ s))))
      ((ha η).sub_const _).exp.ennreal_ofReal]
  congr 1 with t
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, inner_add_left,
    add_sub_assoc]

end Kernel

section Family

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Changing the natural parameter of a joint exponential family from `p₁` to `p` and pushing the
result forward by `(S, T)` tilts the pushforward of the family at `p₁` by the parameter
difference. -/
theorem map_exponentialFamilyMeasure_prod_eq_tilted (ν : Measure X) {T : X → E} {S : X → F}
    (hT : Measurable T) (hS : Measurable S) {p₁ : WithLp 2 (E × F)}
    (hp₁ : p₁ ∈ naturalParameterSpace ν (fun x ↦ WithLp.toLp 2 (T x, S x)))
    (p : WithLp 2 (E × F)) :
    (exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p).map (fun x ↦ (S x, T x)) =
      ((exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p₁).map
        (fun x ↦ (S x, T x))).tilted fun q ↦
          ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫_ℝ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫_ℝ := by
  have hg : Measurable fun q : F × E ↦
      ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫_ℝ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫_ℝ :=
    ((continuous_const.inner continuous_id).measurable.comp measurable_snd).add
      ((continuous_const.inner continuous_id).measurable.comp measurable_fst)
  rw [← Measure.map_tilted _ (hS.prodMk hT) hg, exponentialFamilyMeasure_eq_tilted hp₁ p]
  simp_rw [Function.comp_def, WithLp.prod_inner_apply]

/-- **Conditional exponential families.** For a joint statistic `(T, S)` with values in real
inner product spaces, `T` taking values in a standard Borel space (for instance a
finite-dimensional one), there is a single s-finite kernel `κ` such that, for every natural
parameter `p = (η, ζ)`, the joint law of `(S, T)` under the exponential family `P_p` is the law of
`S` composed with `conditionalExponentialKernel κ η`: given `S`, the statistic `T` follows an
exponential family with natural parameter `η` alone. -/
theorem exists_kernel_conditional_exponential_family [StandardBorelSpace E] (ν : Measure X)
    (T : X → E) (S : X → F) (hT : Measurable T) (hS : Measurable S) :
    ∃ (κ : Kernel F E) (_ : IsSFiniteKernel κ),
      ∀ p ∈ naturalParameterSpace ν (fun x ↦ WithLp.toLp 2 (T x, S x)),
        let P := exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p
        P.map (fun x ↦ (S x, T x)) =
          P.map S ⊗ₘ conditionalExponentialKernel κ (WithLp.ofLp p).1 := by
  rcases (naturalParameterSpace ν fun x ↦ WithLp.toLp 2 (T x, S x)).eq_empty_or_nonempty
    with hemp | ⟨p₁, hp₁⟩
  · exact ⟨0, inferInstance, fun p hp ↦ by simp [hemp] at hp⟩
  set Q := (exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p₁).map
    (fun x ↦ (S x, T x))
  refine ⟨Q.condKernel.withDensity fun _ t ↦ ENNReal.ofReal (exp ⟪-(WithLp.ofLp p₁).1, t⟫_ℝ),
    inferInstance, fun p _ ↦ ?_⟩
  have ha : Measurable fun t : E ↦ ⟪(WithLp.ofLp (p - p₁)).1, t⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have hb : Measurable fun s : F ↦ ⟪(WithLp.ofLp (p - p₁)).2, s⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have h := Measure.tilted_compProd_eq_fst_compProd Q.fst Q.condKernel ha hb
  rw [Q.disintegrate Q.condKernel, ← map_exponentialFamilyMeasure_prod_eq_tilted ν hT hS hp₁,
    Measure.fst_map_prodMk hS hT] at h
  intro P
  rw [h, conditionalExponentialKernel_withDensity_exp, WithLp.ofLp_sub, Prod.fst_sub,
    neg_add_eq_sub, conditionalExponentialKernel_def]

end Family

end TauCeti
