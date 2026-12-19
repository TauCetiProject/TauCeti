/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.InfluenceFunction
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# The mean functional along bounded tilts

For a square-integrable `f`, the mean `P ↦ ∫ f dP` is pathwise differentiable in the
nonparametric model of all probability measures, along the bounded tilts
`dP_t = (1 + t g) dP` of a probability measure `P` in the bounded measurable mean-zero
directions `g`. Its derivative along `g` is `⟪f - P f, g⟫`, and its canonical gradient is
`f - P f`. For `|t| C < 1`, where `C` bounds `|g|`, the tilted mean is the affine function
`∫ f dP + t ∫ f g dP` of `t`, and `∫ (P f) g dP = 0`. The bounded mean-zero functions are dense in
`L²₀(P)`, so the tangent space of the bounded tilts is `L²₀(P)`, and `f - P f` lies in it.

## Main results

* `MeasureTheory.Measure.hasDerivAt_integral_tiltPath`: for a finite measure `P`, an integrable
  `f` and an essentially bounded direction `g` with `∫ g dP = 0`, the tilted mean
  `t ↦ ∫ f dP_t` has derivative `∫ (f - P f) g dP` at `0`.
* `MeasureTheory.Measure.efficientInfluence_integral_tiltPath`: for a probability measure `P`
  and `f ∈ L²(P)`, the bounded tilts in all bounded measurable mean-zero directions form a path
  family along which the mean of `f` is pathwise differentiable, with canonical gradient
  `f - P f`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Example 25.24,
  p. 368.
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped InnerProductSpace

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **The derivative of the mean along a bounded tilt** (van der Vaart, Example 25.24). For a
finite measure `P`, an integrable `f`, and a direction `g` with `|g| ≤ C` almost everywhere and
`∫ g dP = 0`, the mean `∫ f dP_t` along the bounded tilt `dP_t = (1 + t g) dP` has derivative
`∫ (f - P f) g dP` at `t = 0`. -/
theorem hasDerivAt_integral_tiltPath (P : Measure X) [IsFiniteMeasure P] (f g : X → ℝ)
    (hf : Integrable f P) (hg : AEStronglyMeasurable g P) (C : ℝ) (hC : ∀ᵐ x ∂P, |g x| ≤ C)
    (hmean : ∫ x, g x ∂P = 0) :
    HasDerivAt (fun t ↦ ∫ x, f x ∂tiltPath P g C t)
      (∫ x, (f x - ∫ y, f y ∂P) * g x ∂P) 0 := by
  have hgi : Integrable g P := Integrable.of_bound hg C (by simpa using hC)
  have hfg : Integrable (fun x ↦ f x * g x) P := hf.mul_bdd hg (by simpa using hC)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C < 1 :=
    ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds zero_lt_one)
  have hev : (fun t ↦ ∫ x, f x ∂tiltPath P g C t) =ᶠ[𝓝 0]
      fun t ↦ ∫ x, f x ∂P + t * ∫ x, f x * g x ∂P := by
    filter_upwards [hsmall] with t ht using integral_tiltPath_of_lt hf hg hC ht
  have hD : ∫ x, (f x - ∫ y, f y ∂P) * g x ∂P = ∫ x, f x * g x ∂P := by
    simp_rw [sub_mul]
    rw [integral_sub hfg (hgi.const_mul _), integral_const_mul, hmean, mul_zero, sub_zero]
  rw [hD]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact (hasDerivAt_mul_const (∫ x, f x * g x ∂P)).const_add (∫ x, f x ∂P)

/-- The bounded tilts of a probability measure `P` in the bounded measurable mean-zero directions
form a path family in the model of all measures, with scores the directions and with tangent
space `L²₀(P)`. -/
private theorem exists_pathFamily_tiltPath (P : Measure X) [IsProbabilityMeasure P] :
    ∃ F : PathFamily univ P P
        {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val.1 i.val.2 t) ∧
        (∀ i, (F.score i : X → ℝ) =ᵐ[P] i.val.1) ∧ F.tangentSpace.toSubmodule = P.meanZeroL2 ℝ := by
  have hmem (i : {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧
      ∫ x, p.1 x ∂P = 0}) : MemLp i.val.1 2 P :=
    MemLp.of_bound i.property.1.aestronglyMeasurable i.val.2
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (i.property.2.1 x))
  have hgi i : ((hmem i).toLp i.val.1 : X → ℝ) =ᵐ[P] i.val.1 := MemLp.coeFn_toLp _
  have hC i : ∀ᵐ x ∂P, |(hmem i).toLp i.val.1 x| ≤ i.val.2 := by
    filter_upwards [hgi i] with x hx
    rw [hx]
    exact i.property.2.1 x
  have hmean i : ∫ x, (hmem i).toLp i.val.1 x ∂P = 0 := by
    rw [integral_congr_ae (hgi i)]
    exact i.property.2.2
  let F₀ := PathFamily.boundedTilts P (fun i ↦ (hmem i).toLp i.val.1) (fun i ↦ i.val.2) hC hmean
  -- every bounded element of `L²₀(P)` has a bounded measurable representative, so is a score
  have hT := PathFamily.toSubmodule_tangentSpace_boundedTilts P _ _ hC hmean fun u hu ⟨c, hc⟩ ↦ by
    obtain ⟨v, hv, hvu, hb⟩ :=
      (Lp.aestronglyMeasurable u).exists_stronglyMeasurable_ae_eq_norm_le (C := c) (by simpa)
    refine ⟨⟨(v, max c 0), hv.measurable, fun x ↦ by simpa using hb x, ?_⟩,
      Lp.ext ((MemLp.coeFn_toLp _).trans hvu.symm)⟩
    rw [← integral_congr_ae hvu, ← mem_meanZeroL2_iff.mp hu]
  -- the same family, in the model of all measures
  refine ⟨{ F₀ with eventually_mem := fun _ ↦ Eventually.of_forall fun _ ↦ mem_univ _ },
    fun i t ↦ (PathFamily.boundedTilts_path ..).trans (tiltPath_congr_ae (hgi i) _ _),
    fun i ↦ (PathFamily.boundedTilts_score P _ _ hC hmean i).symm ▸ hgi i, ?_⟩
  rw [PathFamily.tangentSpace_def] at hT ⊢
  exact hT

/-- **The canonical gradient of the mean** (van der Vaart, Example 25.24). For a probability
measure `P` and `f ∈ L²(P)`, the bounded tilts `dP_t = (1 + t g) dP`, indexed by the bounded
measurable directions `g` of mean zero together with a bound `C` of `|g|`, form a path family in
the nonparametric model along which the mean `∫ f dP_t` is pathwise differentiable, and the
canonical gradient of every pathwise derivative is `f - P f`. -/
theorem efficientInfluence_integral_tiltPath (P : Measure X) [IsProbabilityMeasure P]
    (f : X → ℝ) (hf : MemLp f 2 P) :
    ∃ F : PathFamily univ P P
        {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val.1 i.val.2 t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ ∫ x, f x ∂F.path i t) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ ∫ x, f x ∂F.path i t) ψ' →
        (efficientInfluence F ψ' 0 : X → ℝ) =ᵐ[P] fun x ↦ f x - ∫ y, f y ∂P := by
  obtain ⟨F, hpath, hscore, hT⟩ := exists_pathFamily_tiltPath P
  -- the centred function `f - P f` in `L²₀(P)` and the functional `⟪f - P f, ·⟫`
  set φ : Lp ℝ 2 P := hf.toLp f - Lp.const 2 P (∫ x, hf.toLp f x ∂P)
  have hφ : (φ : X → ℝ) =ᵐ[P] fun x ↦ f x - ∫ y, f y ∂P := by
    filter_upwards [Lp.coeFn_sub_const (hf.toLp f) (∫ x, hf.toLp f x ∂P), hf.coeFn_toLp]
      with x h₁ h₂
    rw [h₁, h₂, integral_congr_ae hf.coeFn_toLp]
  have hφmem : φ ∈ F.tangentSpace := by
    rw [← ClosedSubmodule.mem_toSubmodule_iff, hT]
    exact sub_const_integral_mem_meanZeroL2 _
  -- the embedding `r ↦ (r)` of `ℝ` into `ℝ¹`
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hL r : L r = WithLp.toLp 2 fun _ ↦ r := rfl
  let ψ₀ : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1) := L ∘L innerSL ℝ φ
  have hder : HasPathwiseDerivative F
      (fun i t ↦ WithLp.toLp 2 fun _ ↦ ∫ x, f x ∂F.path i t) ψ₀ := by
    refine hasPathwiseDerivative_iff.mpr fun i ↦ HasDerivAt.hasDerivWithinAt ?_
    have hs := hasDerivAt_integral_tiltPath P f i.val.1 (hf.integrable one_le_two)
      i.property.1.aestronglyMeasurable i.val.2 (ae_of_all _ i.property.2.1) i.property.2.2
    have hin : ⟪φ, F.score i⟫_ℝ = ∫ x, (f x - ∫ y, f y ∂P) * i.val.1 x ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ, hscore i] with x h₁ h₂
      rw [h₁, h₂, Real.inner_apply]
    simp_rw [hpath]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hin]
    simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt 0 hs
  have heff : efficientInfluence F ψ₀ = fun _ ↦ φ :=
    (IsInfluenceFunction.eq_efficientInfluence (isInfluenceFunction_iff.mpr fun _ _ ↦ by
      rw [ContinuousLinearMap.comp_apply, hL, innerSL_apply_apply, PiLp.toLp_apply])
      fun _ ↦ hφmem).symm
  refine ⟨F, hpath, ⟨ψ₀, hder⟩, fun ψ' hψ' ↦ ?_⟩
  rw [hψ'.efficientInfluence_eq hder, heff]
  exact hφ

end MeasureTheory.Measure
