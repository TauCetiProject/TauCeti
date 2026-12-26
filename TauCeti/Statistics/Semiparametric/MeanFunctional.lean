/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.InfluenceFunction
import Mathlib.Analysis.Calculus.Deriv.Mul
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
* `MeasureTheory.Measure.efficientInfluence_eq_of_hasDerivWithinAt_tiltPath`: a real functional of
  measures whose right derivative along every bounded tilt in a direction `g` is `∫ φ g dP`, for
  some `φ ∈ L²₀(P)`, is pathwise differentiable along the bounded tilts with canonical gradient
  `φ`.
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

/-- **Canonical gradients along the bounded tilts.** Let `T` be a real functional of measures
and `φ ∈ L²₀(P)` for a probability measure `P`. Suppose that along every bounded tilt
`dP_t = (1 + t g) dP`, in a bounded measurable direction `g` with `|g| ≤ C` and `∫ g dP = 0`, the
value `T P_t` has right derivative `∫ φ g dP` at `t = 0`. Then the bounded tilts in all such
directions form a path family in the nonparametric model along which `T` is pathwise
differentiable, and the canonical gradient of every pathwise derivative is `φ`. -/
theorem efficientInfluence_eq_of_hasDerivWithinAt_tiltPath (P : Measure X)
    [IsProbabilityMeasure P] (T : Measure X → ℝ) {φ : Lp ℝ 2 P} (hφ : φ ∈ P.meanZeroL2 ℝ)
    (hT : ∀ (g : X → ℝ) (C : ℝ), Measurable g → (∀ x, |g x| ≤ C) → ∫ x, g x ∂P = 0 →
      HasDerivWithinAt (fun t ↦ T (tiltPath P g C t)) (∫ x, φ x * g x ∂P) (Ici 0) 0) :
    ∃ F : PathFamily univ P P
        {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val.1 i.val.2 t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ T (F.path i t)) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ T (F.path i t)) ψ' →
        efficientInfluence F ψ' 0 = φ := by
  let F := PathFamily.nonparametricTilts P
  have hφmem : φ ∈ F.tangentSpace := by
    rw [← ClosedSubmodule.mem_toSubmodule_iff,
      PathFamily.toSubmodule_tangentSpace_nonparametricTilts]
    exact hφ
  -- the embedding `r ↦ (r)` of `ℝ` into `ℝ¹`
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hL r : L r = WithLp.toLp 2 fun _ ↦ r := by simp [L]
  let ψ₀ : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1) := L ∘L innerSL ℝ φ
  have hder : HasPathwiseDerivative F
      (fun i t ↦ WithLp.toLp 2 fun _ ↦ T (F.path i t)) ψ₀ := by
    refine hasPathwiseDerivative_iff.mpr fun i ↦ ?_
    have hs := hT i.val.1 i.val.2 i.property.1 i.property.2.1 i.property.2.2
    have hin : ⟪φ, F.score i⟫_ℝ = ∫ x, φ x * i.val.1 x ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [PathFamily.nonparametricTilts_score P i] with x hx
      rw [hx, Real.inner_apply]
    simp_rw [F, PathFamily.nonparametricTilts_path]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hin]
    simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivWithinAt 0 hs
  have heff : efficientInfluence F ψ₀ = fun _ ↦ φ :=
    (IsInfluenceFunction.eq_efficientInfluence (isInfluenceFunction_iff.mpr fun _ _ ↦ by
      rw [ContinuousLinearMap.comp_apply, hL, innerSL_apply_apply, PiLp.toLp_apply])
      fun _ ↦ hφmem).symm
  refine ⟨F, PathFamily.nonparametricTilts_path P, ⟨ψ₀, hder⟩, fun ψ' hψ' ↦ ?_⟩
  rw [hψ'.efficientInfluence_eq hder, heff]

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
  -- the centred function `f - P f` in `L²₀(P)`
  set φ : Lp ℝ 2 P := hf.toLp f - Lp.const 2 P (∫ x, hf.toLp f x ∂P)
  have hφ : (φ : X → ℝ) =ᵐ[P] fun x ↦ f x - ∫ y, f y ∂P := by
    filter_upwards [Lp.coeFn_sub_const (hf.toLp f) (∫ x, hf.toLp f x ∂P), hf.coeFn_toLp]
      with x h₁ h₂
    rw [h₁, h₂, integral_congr_ae hf.coeFn_toLp]
  obtain ⟨F, hpath, hder, heff⟩ := efficientInfluence_eq_of_hasDerivWithinAt_tiltPath P
    (fun Q ↦ ∫ x, f x ∂Q) (sub_const_integral_mem_meanZeroL2 (hf.toLp f))
    fun g C hg hC hmean ↦ by
      have hD : ∫ x, φ x * g x ∂P = ∫ x, (f x - ∫ y, f y ∂P) * g x ∂P :=
        integral_congr_ae (hφ.mono fun x hx ↦ by simp only [hx])
      rw [hD]
      exact (hasDerivAt_integral_tiltPath P f g (hf.integrable one_le_two)
        hg.aestronglyMeasurable C (ae_of_all _ hC) hmean).hasDerivWithinAt
  exact ⟨F, hpath, hder, fun ψ' hψ' ↦ (heff ψ' hψ').symm ▸ hφ⟩

end MeasureTheory.Measure
