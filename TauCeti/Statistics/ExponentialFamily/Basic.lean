/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Moments.Pi

/-!
# Natural exponential families

The natural parameter space consists of the parameters at which the exponential weight is
integrable. It is convex. The associated law is Mathlib's exponential tilt. Pushing the
reference measure forward by the statistic preserves the parameter space, the log partition
function, and minimality (`TauCeti.isMinimalExponentialFamily_map`), and gives the law of the
statistic under each tilt. On the natural parameter
space, integrability and a vanishing Bochner integral under the law are integrability and a
vanishing Bochner integral of the exponentially weighted observable under the reference measure;
for integrable observables the former is a zero mean. The log partition function is convex on the
natural parameter space (`TauCeti.convexOn_logPartition`), by Hölder's inequality for the weights
`exp (a ⟪η, T x⟫) = (exp ⟪η, T x⟫) ^ a`. In a minimal family it is strictly midpoint convex
(`TauCeti.IsMinimalExponentialFamily.logPartition_midpoint_lt`), by the equality case of the
Cauchy–Schwarz inequality. For a real statistic, integrals under the law are reference integrals
divided by the moment-generating function. Off the natural parameter space the family is the zero
measure (`TauCeti.exponentialFamilyMeasure_of_notMem`), and off its interior the family vanishes at
parameters arbitrarily close by. Changing the natural parameter is an
exponential tilt by the parameter difference (`TauCeti.exponentialFamilyMeasure_eq_tilted`), whose
exponential is integrable (`TauCeti.integrable_exp_inner_sub_exponentialFamilyMeasure`), and at
parameter `0` a probability or zero reference measure is unchanged
(`TauCeti.exponentialFamilyMeasure_zero`). For finite product reference measures with a summed
statistic `x ↦ ∑ i, T i (x i)`, the tilted law factorizes as the product of the coordinate tilts
(`TauCeti.exponentialFamilyMeasure_pi`), the natural parameter space is the intersection of the
coordinate spaces (`TauCeti.naturalParameterSpace_pi`, and for i.i.d. factors
`TauCeti.naturalParameterSpace_pi_const`), for i.i.d. factors the log partition function
scales by the sample size (`TauCeti.logPartition_pi_const`), minimality passes from any
single coordinate to a finite product of nonzero σ-finite factors
(`TauCeti.IsMinimalExponentialFamily.pi`), and for a nonempty i.i.d. sample minimality agrees
with single-observation minimality (`TauCeti.isMinimalExponentialFamily_pi_const`).

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families* (1986), Definition 1.1 and
  Theorem 1.13.

The strict midpoint convexity is adapted from `CKSD/Inference/ExponentialFamilyMLE.lean` in the
lean-CKSD project, https://github.com/bjbraams/lean-CKSD.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure X} {T : X → E} {η : E}

/-- The set of parameters for which the exponential weight of the statistic is integrable. -/
def naturalParameterSpace (ν : Measure X) (T : X → E) : Set E :=
  {η | Integrable (fun x ↦ exp ⟪η, T x⟫) ν}

theorem mem_naturalParameterSpace :
    η ∈ naturalParameterSpace ν T ↔ Integrable (fun x ↦ exp ⟪η, T x⟫) ν := (Iff.rfl)

/-- The logarithm of the normalizing integral of an exponential tilt. -/
def logPartition (ν : Measure X) (T : X → E) (η : E) : ℝ :=
  log (∫ x, exp ⟪η, T x⟫ ∂ν)

theorem logPartition_def (ν : Measure X) (T : X → E) (η : E) :
    logPartition ν T η = log (∫ x, exp ⟪η, T x⟫ ∂ν) := (rfl)

@[simp]
theorem logPartition_zero_measure (T : X → E) :
    logPartition (0 : Measure X) T = 0 := by
  funext η
  simp [logPartition_def]

/-- The exponential-family measure with reference measure `ν` and statistic `T`. -/
def exponentialFamilyMeasure (ν : Measure X) (T : X → E) (η : E) : Measure X :=
  ν.tilted fun x ↦ ⟪η, T x⟫

theorem exponentialFamilyMeasure_def (ν : Measure X) (T : X → E) (η : E) :
    exponentialFamilyMeasure ν T η = ν.tilted (fun x ↦ ⟪η, T x⟫) := (rfl)

/-- **Change of natural parameter.** The exponential family at any parameter `p` is the family at
a parameter `p₁` of the natural parameter space tilted by `⟪p - p₁, T ·⟫`. -/
theorem exponentialFamilyMeasure_eq_tilted {p₁ : E}
    (hp₁ : p₁ ∈ naturalParameterSpace ν T) (p : E) :
    exponentialFamilyMeasure ν T p =
      (exponentialFamilyMeasure ν T p₁).tilted fun x ↦ ⟪p - p₁, T x⟫ := by
  rw [exponentialFamilyMeasure_def, exponentialFamilyMeasure_def,
    tilted_tilted (mem_naturalParameterSpace.1 hp₁)]
  congr 1 with x
  rw [Pi.add_apply, inner_sub_left, add_sub_cancel]

/-- The integral of a real observable under an exponential-family measure is its weighted
reference integral divided by the normalizing integral. -/
theorem integral_exponentialFamilyMeasure_eq_div (g : X → ℝ) :
    (∫ x, g x ∂exponentialFamilyMeasure ν T η) =
      (∫ x, exp ⟪η, T x⟫ * g x ∂ν) / ∫ x, exp ⟪η, T x⟫ ∂ν := by
  rw [exponentialFamilyMeasure_def, integral_tilted, div_eq_inv_mul, ← integral_const_mul]
  congr with x
  simp only [smul_eq_mul]
  ring

/-- On the natural parameter space, an observable with values in a real normed space is
integrable under the exponential-family measure iff its product with the exponential weight is
integrable under the reference measure. -/
theorem integrable_exponentialFamilyMeasure_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hη : η ∈ naturalParameterSpace ν T) {g : X → F} :
    Integrable g (exponentialFamilyMeasure ν T η) ↔
      Integrable (fun x ↦ exp ⟪η, T x⟫ • g x) ν := by
  rw [exponentialFamilyMeasure_def, integrable_tilted_iff (mem_naturalParameterSpace.mp hη)]

/-- The likelihood ratio `exp ⟪p - p₀, T ·⟫` of two natural parameters is integrable under the
law at `p₀`. -/
theorem integrable_exp_inner_sub_exponentialFamilyMeasure {p₀ p : E}
    (hp₀ : p₀ ∈ naturalParameterSpace ν T) (hp : p ∈ naturalParameterSpace ν T) :
    Integrable (fun x ↦ exp ⟪p - p₀, T x⟫) (exponentialFamilyMeasure ν T p₀) := by
  rw [integrable_exponentialFamilyMeasure_iff hp₀]
  refine (mem_naturalParameterSpace.mp hp).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← exp_add, ← inner_add_left, add_sub_cancel]

/-- On the natural parameter space, an observable with values in a real normed space has
vanishing Bochner integral under the exponential-family measure iff its product with the
exponential weight has vanishing Bochner integral under the reference measure. This is
`TauCeti.integral_tilted_eq_zero_iff` for the tilt by `x ↦ ⟪η, T x⟫`. -/
theorem integral_exponentialFamilyMeasure_eq_zero_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hη : η ∈ naturalParameterSpace ν T) {g : X → F} :
    ∫ x, g x ∂exponentialFamilyMeasure ν T η = 0 ↔ ∫ x, exp ⟪η, T x⟫ • g x ∂ν = 0 := by
  rw [exponentialFamilyMeasure_def, integral_tilted_eq_zero_iff (mem_naturalParameterSpace.mp hη)]

@[simp]
theorem exponentialFamilyMeasure_zero_measure (T : X → E) (η : E) :
    exponentialFamilyMeasure (0 : Measure X) T η = 0 := by
  rw [exponentialFamilyMeasure_def, tilted_zero_measure]

/-- At parameter `0`, the exponential-family measure generated by a probability measure, or by
the zero measure, is the reference measure itself. -/
@[simp]
theorem exponentialFamilyMeasure_zero (ν : Measure X) [IsZeroOrProbabilityMeasure ν]
    (T : X → E) :
    exponentialFamilyMeasure ν T (0 : E) = ν := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | _
  · exact exponentialFamilyMeasure_zero_measure T 0
  · simp only [exponentialFamilyMeasure_def, inner_zero_left]
    exact tilted_const ν 0

/-- Off the natural parameter space the exponential-family measure is the zero measure. -/
theorem exponentialFamilyMeasure_of_notMem (hη : η ∉ naturalParameterSpace ν T) :
    exponentialFamilyMeasure ν T η = 0 := by
  rw [exponentialFamilyMeasure_def, tilted_of_not_integrable (mem_naturalParameterSpace.not.1 hη)]

/-- An exponential tilt is either a probability measure or the zero measure. -/
instance isZeroOrProbabilityMeasure_exponentialFamilyMeasure :
    IsZeroOrProbabilityMeasure (exponentialFamilyMeasure ν T η) := by
  rw [exponentialFamilyMeasure_def]
  infer_instance

/-- An exponential family is minimal when no nonzero linear functional of its statistic
is almost everywhere constant. -/
def IsMinimalExponentialFamily (ν : Measure X) (T : X → E) : Prop :=
  ∀ u : E, u ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪u, T x⟫ = c

theorem isMinimalExponentialFamily_iff :
    IsMinimalExponentialFamily ν T ↔
      ∀ u : E, u ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪u, T x⟫ = c := (Iff.rfl)

/-- A minimal exponential family with a nonzero parameter direction has nonzero reference
measure. -/
theorem IsMinimalExponentialFamily.neZero (hmin : IsMinimalExponentialFamily ν T)
    {v : E} (hv : v ≠ 0) : NeZero ν :=
  ⟨fun h0 ↦ hmin v hv 0 (by simp [h0])⟩

/-- Convex combinations of parameters with integrable weights again have integrable weights. -/
theorem convex_naturalParameterSpace (ν : Measure X) (T : X → E) :
    Convex ℝ (naturalParameterSpace ν T) := by
  intro u hu v hv a b ha hb hab
  rw [mem_naturalParameterSpace] at hu hv ⊢
  have hu' : AEStronglyMeasurable (fun x ↦ ⟪u, T x⟫) ν :=
    (aemeasurable_of_aemeasurable_exp hu.aemeasurable).aestronglyMeasurable
  have hv' : AEStronglyMeasurable (fun x ↦ ⟪v, T x⟫) ν :=
    (aemeasurable_of_aemeasurable_exp hv.aemeasurable).aestronglyMeasurable
  simp only [inner_add_left, real_inner_smul_left]
  refine ((hu.const_mul a).add (hv.const_mul b)).mono'
    (((hu'.const_mul a).add (hv'.const_mul b)).aemeasurable.exp.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

/-- On the natural parameter space a nonzero reference measure gives a probability law. -/
theorem isProbabilityMeasure_exponentialFamilyMeasure [NeZero ν]
    (hη : η ∈ naturalParameterSpace ν T) :
    IsProbabilityMeasure (exponentialFamilyMeasure ν T η) := by
  rw [exponentialFamilyMeasure_def]
  exact isProbabilityMeasure_tilted (mem_naturalParameterSpace.mp hη)

/-- The zero parameter is in the natural domain exactly for finite reference measures. -/
@[simp]
theorem zero_mem_naturalParameterSpace :
    (0 : E) ∈ naturalParameterSpace ν T ↔ IsFiniteMeasure ν := by
  simp [mem_naturalParameterSpace, integrable_const_iff]

/-- For a real statistic the natural parameter space is Mathlib's scalar domain. -/
theorem naturalParameterSpace_eq_integrableExpSet (T : X → ℝ) :
    naturalParameterSpace ν T = integrableExpSet T ν := by
  ext t
  simp [mem_naturalParameterSpace, integrableExpSet, mul_comm]

/-- At a natural parameter `η` of a real statistic `T` the weight `exp (η T)` is integrable. -/
theorem integrable_exp_mul_of_mem_naturalParameterSpace {T : X → ℝ} {η : ℝ}
    (hη : η ∈ naturalParameterSpace ν T) : Integrable (fun x ↦ exp (η * T x)) ν := by
  rwa [naturalParameterSpace_eq_integrableExpSet] at hη

/-- For a real statistic the log partition function is Mathlib's cumulant-generating function. -/
theorem logPartition_eq_cgf (T : X → ℝ) : logPartition ν T = cgf T ν := by
  funext t
  simp [logPartition_def, cgf, mgf, mul_comm]

/-- **Strict Cauchy–Schwarz inequality for the partition function** of a minimal family: at two
distinct natural parameters `ζ ≠ η`, the square of the normalizing integral at the midpoint is
strictly less than the product of the normalizing integrals at `ζ` and `η`. This is the equality
case of the Cauchy–Schwarz inequality for `exp (⟪ζ, T x⟫ / 2)` and `exp (⟪η, T x⟫ / 2)`. -/
theorem IsMinimalExponentialFamily.sq_integral_exp_inner_midpoint_lt
    (hmin : IsMinimalExponentialFamily ν T) {ζ : E} (hζ : ζ ∈ naturalParameterSpace ν T)
    (hη : η ∈ naturalParameterSpace ν T) (hζη : ζ ≠ η) :
    (∫ x, exp ⟪midpoint ℝ ζ η, T x⟫ ∂ν) ^ 2 <
      (∫ x, exp ⟪ζ, T x⟫ ∂ν) * ∫ x, exp ⟪η, T x⟫ ∂ν := by
  have : NeZero ν := hmin.neZero (sub_ne_zero.2 hζη)
  have hm := (convex_naturalParameterSpace ν T).midpoint_mem hζ hη
  rw [midpoint_eq_smul_add, invOf_eq_inv] at hm ⊢
  rw [mem_naturalParameterSpace] at hζ hη hm
  set A := ∫ x, exp ⟪ζ, T x⟫ ∂ν with hA_def
  set B := ∫ x, exp ⟪η, T x⟫ ∂ν with hB_def
  set C := ∫ x, exp ⟪(2⁻¹ : ℝ) • (ζ + η), T x⟫ ∂ν with hC_def
  have hA : 0 < A := integral_exp_pos hζ
  have hC : 0 < C := integral_exp_pos hm
  set c := C / A
  -- `(c f - g) ^ 2` with `f = exp (⟪ζ, T x⟫ / 2)` and `g = exp (⟪η, T x⟫ / 2)`
  have hsq (x : X) : (c * exp (⟪ζ, T x⟫ / 2) - exp (⟪η, T x⟫ / 2)) ^ 2 =
      c ^ 2 * exp ⟪ζ, T x⟫ - 2 * c * exp ⟪(2⁻¹ : ℝ) • (ζ + η), T x⟫ + exp ⟪η, T x⟫ := by
    rw [real_inner_smul_left, inner_add_left]
    have h1 : exp ⟪ζ, T x⟫ = exp (⟪ζ, T x⟫ / 2) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
    have h2 : exp ⟪η, T x⟫ = exp (⟪η, T x⟫ / 2) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
    have h3 : exp (2⁻¹ * (⟪ζ, T x⟫ + ⟪η, T x⟫)) = exp (⟪ζ, T x⟫ / 2) * exp (⟪η, T x⟫ / 2) := by
      rw [← exp_add]; ring_nf
    rw [h1, h2, h3]
    ring
  have h1 : Integrable (fun x ↦ c ^ 2 * exp ⟪ζ, T x⟫ -
      2 * c * exp ⟪(2⁻¹ : ℝ) • (ζ + η), T x⟫) ν := (hζ.const_mul _).sub (hm.const_mul _)
  have hI : ∫ x, (c * exp (⟪ζ, T x⟫ / 2) - exp (⟪η, T x⟫ / 2)) ^ 2 ∂ν = B - C ^ 2 / A := by
    simp_rw [hsq]
    rw [integral_add h1 hη, integral_sub (hζ.const_mul _) (hm.const_mul _), integral_const_mul,
      integral_const_mul, ← hA_def, ← hB_def, ← hC_def]
    simp only [c]
    field_simp
    ring
  -- the integral is positive, since otherwise `⟪ζ - η, T x⟫` would be a.e. constant
  have hpos : 0 < ∫ x, (c * exp (⟪ζ, T x⟫ / 2) - exp (⟪η, T x⟫ / 2)) ^ 2 ∂ν := by
    refine (integral_nonneg fun x ↦ sq_nonneg _).lt_of_ne fun h ↦ ?_
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      ((h1.add hη).congr (ae_of_all _ fun x ↦ (hsq x).symm))).1 h.symm
    refine hmin (ζ - η) (sub_ne_zero.2 hζη) (-2 * log c) ?_
    filter_upwards [h0] with x hx
    rw [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hx
    have hl := congrArg log hx
    rw [log_mul (div_pos hC hA).ne' (exp_pos _).ne', log_exp, log_exp] at hl
    rw [inner_sub_left]
    linarith
  rw [hI, sub_pos, div_lt_iff₀ hA] at hpos
  linarith

/-- **Strict midpoint convexity of the log partition function** in a minimal family: at two
distinct natural parameters `ζ ≠ η`, the log partition function at the midpoint lies strictly
below the average of its values at `ζ` and `η`. -/
theorem IsMinimalExponentialFamily.logPartition_midpoint_lt (hmin : IsMinimalExponentialFamily ν T)
    {ζ : E} (hζ : ζ ∈ naturalParameterSpace ν T) (hη : η ∈ naturalParameterSpace ν T)
    (hζη : ζ ≠ η) :
    logPartition ν T (midpoint ℝ ζ η) < (logPartition ν T ζ + logPartition ν T η) / 2 := by
  have : NeZero ν := hmin.neZero (sub_ne_zero.2 hζη)
  have hm := (convex_naturalParameterSpace ν T).midpoint_mem hζ hη
  have hlog := log_lt_log (pow_pos (integral_exp_pos hm) 2)
    (hmin.sq_integral_exp_inner_midpoint_lt hζ hη hζη)
  rw [log_pow, log_mul (integral_exp_pos hζ).ne' (integral_exp_pos hη).ne'] at hlog
  simp only [logPartition_def]
  push_cast at hlog
  linarith

/-- **Convexity of the log partition function:** the log partition function is convex on the
natural parameter space. -/
theorem convexOn_logPartition (ν : Measure X) (T : X → E) :
    ConvexOn ℝ (naturalParameterSpace ν T) (logPartition ν T) := by
  refine ⟨convex_naturalParameterSpace ν T, fun η hη ζ hζ a b ha hb hab ↦ ?_⟩
  obtain rfl | _ := eq_zero_or_neZero ν
  · simp
  have hc := convex_naturalParameterSpace ν T hη hζ ha hb hab
  rw [mem_naturalParameterSpace] at hη hζ hc
  have hηpos := integral_exp_pos hη
  have hζpos := integral_exp_pos hζ
  -- Hölder's inequality for the weights
  have key : ∫ x, exp ⟪a • η + b • ζ, T x⟫ ∂ν ≤
      (∫ x, exp ⟪η, T x⟫ ∂ν) ^ a * (∫ x, exp ⟪ζ, T x⟫ ∂ν) ^ b := by
    have hnn (θ : E) : 0 ≤ᵐ[ν] fun x ↦ exp ⟪θ, T x⟫ := ae_of_all _ fun x ↦ (exp_pos _).le
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      (integral_rpow_mul_rpow_le (hnn η) (hnn ζ) hη hζ ha hb hab)
    simp only [← exp_mul, ← exp_add, inner_add_left, real_inner_smul_left]
    ring_nf
  have hlog := log_le_log (integral_exp_pos hc) key
  rw [log_mul (by positivity) (by positivity), log_rpow hηpos, log_rpow hζpos] at hlog
  simpa only [logPartition_def, smul_eq_mul] using hlog

/-- For a real statistic, the integral of a real observable under an exponential-family measure
is its weighted reference integral divided by the moment-generating function. -/
theorem integral_exponentialFamilyMeasure_eq_div_mgf (T : X → ℝ) (η : ℝ) (g : X → ℝ) :
    ∫ x, g x ∂exponentialFamilyMeasure ν T η = (∫ x, g x * exp (η * T x) ∂ν) / mgf T ν η := by
  rw [integral_exponentialFamilyMeasure_eq_div, mgf]
  simp only [Real.inner_apply, mul_comm (exp _)]

open Filter Topology in
/-- Off the interior of the natural parameter space, a real exponential family vanishes at
parameters arbitrarily close to the given one: the natural parameter space is an interval, and the
exponential family is the zero measure outside it. -/
theorem frequently_exponentialFamilyMeasure_eq_zero {T : X → ℝ} {η₀ : ℝ}
    (h : η₀ ∉ interior (naturalParameterSpace ν T)) :
    ∃ᶠ η in 𝓝[≠] η₀, exponentialFamilyMeasure ν T η = 0 := by
  refine Frequently.mono ?_ fun η (hη : η ∉ naturalParameterSpace ν T) ↦ by
    rw [mem_naturalParameterSpace] at hη
    rw [exponentialFamilyMeasure_def, tilted_of_not_integrable hη]
  by_contra hS
  simp only [not_frequently, not_not] at hS
  refine h ?_
  obtain ⟨a, haS, ha⟩ := ((hS.filter_mono (nhdsLT_le_nhdsNE η₀)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hbS, hb⟩ := ((hS.filter_mono (nhdsGT_le_nhdsNE η₀)).and self_mem_nhdsWithin).exists
  exact mem_interior_iff_mem_nhds.2 (mem_of_superset (Icc_mem_nhds ha hb)
    ((convex_iff_ordConnected.1 (convex_naturalParameterSpace ν T)).out haS hbS))

section Map

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Passing to the reference law of the statistic preserves the natural parameter space. -/
@[simp]
theorem naturalParameterSpace_map (hT : AEMeasurable T ν) :
    naturalParameterSpace (ν.map T) id = naturalParameterSpace ν T := by
  ext t
  simpa [mem_naturalParameterSpace, Function.comp_def] using
    (integrable_map_measure (g := fun x : E ↦ exp ⟪t, x⟫)
      (by fun_prop) (μ := ν) hT)

/-- Passing to the reference law of the statistic preserves the log partition function. -/
@[simp]
theorem logPartition_map (hT : AEMeasurable T ν) :
    logPartition (ν.map T) id = logPartition ν T := by
  funext t
  simp only [logPartition_def, id_eq]
  rw [integral_map hT (by fun_prop)]

/-- The law of the statistic is the exponential tilt of its reference law. -/
@[simp]
theorem map_exponentialFamilyMeasure (hT : AEMeasurable T ν) :
    (exponentialFamilyMeasure ν T η).map T = exponentialFamilyMeasure (ν.map T) id η := by
  simp only [exponentialFamilyMeasure_def, id_eq]
  let U := hT.mk T
  have hTU : T =ᵐ[ν] U := hT.ae_eq_mk
  have hg : Measurable (fun x : E ↦ ⟪η, x⟫) := by fun_prop
  have htilt : ν.tilted (fun x ↦ ⟪η, T x⟫) = ν.tilted (fun x ↦ ⟪η, U x⟫) :=
    tilted_congr (hTU.fun_comp (fun x ↦ ⟪η, x⟫))
  rw [htilt, Measure.map_congr (hTU.filter_mono (tilted_absolutelyContinuous ν _).ae_le),
    Measure.map_congr hTU]
  exact ν.map_tilted hT.measurable_mk hg

/-- Passing to the reference law of the statistic preserves minimality. -/
@[simp]
theorem isMinimalExponentialFamily_map (hT : AEMeasurable T ν) :
    IsMinimalExponentialFamily (ν.map T) id ↔ IsMinimalExponentialFamily ν T := by
  simp only [isMinimalExponentialFamily_iff, id_eq]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ forall_congr' fun c ↦ not_congr ?_
  exact ae_map_iff hT (measurableSet_eq_fun (by fun_prop) measurable_const)

end Map

section Pi

/-- Tilting a finite product of σ-finite reference measures by a summed statistic
`x ↦ ∑ i, T i (x i)` produces the product of the coordinate exponential-family measures. -/
theorem exponentialFamilyMeasure_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (T : ∀ i, X i → E) (η : E) :
    exponentialFamilyMeasure (Measure.pi ν) (fun x ↦ ∑ i, T i (x i)) η =
      Measure.pi fun i ↦ exponentialFamilyMeasure (ν i) (T i) η := by
  simp_rw [exponentialFamilyMeasure_def, inner_sum]
  exact (Measure.pi_tilted ν fun i x ↦ ⟪η, T i x⟫).symm

/-- For a finite product of nonzero σ-finite reference measures and a summed statistic
`x ↦ ∑ i, T i (x i)`, the natural parameter space is the intersection of the coordinate natural
parameter spaces. -/
theorem naturalParameterSpace_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    [∀ i, NeZero (ν i)] (T : ∀ i, X i → E) :
    naturalParameterSpace (Measure.pi ν) (fun x ↦ ∑ i, T i (x i)) =
      ⋂ i, naturalParameterSpace (ν i) (T i) := by
  ext η
  simpa [integrableExpSet, mem_naturalParameterSpace, inner_sum] using
    Set.ext_iff.mp (integrableExpSet_sum_pi (μ := ν) fun i x ↦ ⟪η, T i x⟫) 1

/-- For a nonempty i.i.d. sample with σ-finite reference measure `ν` and summed statistic
`x ↦ ∑ i, T (x i)`, the natural parameter space agrees with the single-observation natural
parameter space. -/
theorem naturalParameterSpace_pi_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : Measure X) [SigmaFinite ν] (T : X → E) :
    naturalParameterSpace (Measure.pi fun _ : ι ↦ ν) (fun x ↦ ∑ i, T (x i)) =
      naturalParameterSpace ν T := by
  rcases eq_zero_or_neZero ν with rfl | _
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [Measure.pi_eq_zero_of_eq_zero (k := i₀) rfl]
    ext η
    simp [mem_naturalParameterSpace]
  · rw [naturalParameterSpace_pi, iInter_const]

/-- A finite product of nonzero σ-finite reference measures with a summed statistic
`x ↦ ∑ i, T i (x i)` is minimal as soon as one coordinate family `(ν i₀, T i₀)` is minimal. -/
theorem IsMinimalExponentialFamily.pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {ν : ∀ i, Measure (X i)} [∀ i, SigmaFinite (ν i)]
    [∀ i, NeZero (ν i)] {T : ∀ i, X i → E} (i₀ : ι)
    (h : IsMinimalExponentialFamily (ν i₀) (T i₀)) :
    IsMinimalExponentialFamily (Measure.pi ν) (fun x ↦ ∑ i, T i (x i)) := by
  classical
  rw [isMinimalExponentialFamily_iff] at h ⊢
  intro u hu c hc
  let e := MeasurableEquiv.piSplitAt i₀ X
  have hmp := (measurePreserving_piSplitAt ν i₀).symm e
  have hprod : ∀ᵐ p ∂((Measure.pi fun j : {i // i ≠ i₀} ↦ ν j).prod (ν i₀)),
      ⟪u, ∑ i, T i (e.symm (p.2, p.1) i)⟫ = c :=
    (hmp.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae hc
  obtain ⟨z, hz⟩ := (Measure.ae_ae_of_ae_prod hprod).exists
  refine h u hu (c - ∑ j : {i // i ≠ i₀}, ⟪u, T j (z j)⟫) ?_
  filter_upwards [hz] with y hy
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hy
  have hself : e.symm (y, z) i₀ = y := by simp [e]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, ⟪u, T i (e.symm (y, z) i)⟫ =
      ∑ j : {i // i ≠ i₀}, ⟪u, T j (z j)⟫ := by
    refine (Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) _).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [e, MeasurableEquiv.piSplitAt_symm_apply_ne _ _ j.val j.property]
  rw [hself, hrest] at hy
  linarith

/-- For a nonempty i.i.d. sample with σ-finite reference measure `ν` and summed statistic
`x ↦ ∑ i, T (x i)`, the product exponential family is minimal if and only if the
single-observation family is minimal. -/
theorem isMinimalExponentialFamily_pi_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : Measure X) [SigmaFinite ν] (T : X → E) :
    IsMinimalExponentialFamily (Measure.pi fun _ : ι ↦ ν) (fun x ↦ ∑ i, T (x i)) ↔
      IsMinimalExponentialFamily ν T := by
  constructor
  · rw [isMinimalExponentialFamily_iff, isMinimalExponentialFamily_iff]
    intro hmin u hu c hc
    refine hmin u hu (Fintype.card ι * c) ?_
    filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ hc] with x hx
    simp [inner_sum, hx]
  · intro hmin
    rcases eq_zero_or_neZero ν with rfl | _
    · rw [isMinimalExponentialFamily_iff]
      intro u hu
      exact absurd rfl (hmin.neZero hu).out
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact hmin.pi (ν := fun _ : ι ↦ ν) (T := fun _ ↦ T) i₀

/-- For an i.i.d. sample of size `n = Fintype.card ι` with σ-finite reference measure `ν` and
summed statistic `x ↦ ∑ i, T (x i)`, the log partition function is `n` times the
single-observation log partition function. -/
theorem logPartition_pi_const {ι : Type*} [Fintype ι] (ν : Measure X) [SigmaFinite ν]
    (T : X → E) (η : E) :
    logPartition (Measure.pi fun _ : ι ↦ ν) (fun x ↦ ∑ i, T (x i)) η =
      Fintype.card ι * logPartition ν T η := by
  rw [logPartition_def]
  simp_rw [inner_sum, exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x ↦ exp ⟪η, T x⟫), log_pow, ← logPartition_def]

end Pi

end TauCeti
