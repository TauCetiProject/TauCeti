/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Weyl.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Group.Conjugation
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Topology.Instances.Matrix

/-!
# Haar probability in the conjugacy angle

In the coordinate given by `TauCeti.SU2.conjugacyAngle`, Haar probability on `SU(2)` has density
`(2/π) sin² θ` on `[0, π]`. Hence the Weyl integration formula holds for every class function, with
no continuity assumption.

## Main results

* `TauCeti.SU2.integral_comp_conjugacyAngle`: the integral of a continuous function of the angle.
* `TauCeti.SU2.measurePreserving_conjugacyAngle`: the distribution of the angle.
* `TauCeti.SU2.measurePreserving_mul_torusExp_mul_inv`: Haar probability in the coordinates
  `(u, θ) ↦ u diag(e^{iθ}, e^{-iθ}) u⁻¹`.
* `TauCeti.SU2.integral_eq_intervalIntegral_torusExp`: the integral of a class function.

See K. S. Kedlaya, *Notes on analytic number theory*, §24.5.
-/

public section

open MeasureTheory

namespace TauCeti.SU2

/-- Integrating a real continuous test function of the angle against Haar probability gives the
integral against the density `(2/π) sin² θ` on the closed Weyl chamber. -/
theorem integral_comp_conjugacyAngle {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
    ∫ g, f (conjugacyAngle g) ∂haarProb SU2 =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ ^ 2 := by
  have hcont : Continuous (f ∘ conjugacyAngle) :=
    hf.comp_continuous continuous_conjugacyAngle conjugacyAngle_mem_Icc
  have h := weyl_integration_formula (Complex.continuous_ofReal.comp hcont) (fun u g ↦ by
    have hc : IsConj g (u * g * u⁻¹) := isConj_iff.mpr ⟨u, rfl⟩
    simpa only [Function.comp_apply] using
      congrArg (fun θ ↦ (f θ : ℂ)) (conjugacyAngle_eq_of_isConj hc).symm)
  have hfactor :
      ∫ θ in (0 : ℝ)..Real.pi,
        (f (conjugacyAngle (torusExp θ)) : ℂ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) =
      4 * ((∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [conjugacyAngle_torusExp hθ]
    push_cast
    ring
  simp only [Function.comp_apply, Function.comp_def, integral_complex_ofReal, hfactor] at h
  calc
    ∫ g, f (conjugacyAngle g) ∂haarProb SU2 =
        (1 / (2 * Real.pi)) * (4 * ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ ^ 2) := by
      exact_mod_cast h
    _ = _ := by ring

/-- The conjugacy angle of a Haar distributed element of `SU(2)` has density `(2/π) sin² θ` on
`(0, π]`. -/
theorem measurePreserving_conjugacyAngle :
    MeasurePreserving conjugacyAngle (haarProb SU2)
      ((volume.restrict (Set.Ioc 0 Real.pi)).withDensity
        fun θ ↦ ENNReal.ofReal (2 / Real.pi * Real.sin θ ^ 2)) := by
  have hd : Continuous fun θ ↦ 2 / Real.pi * Real.sin θ ^ 2 := by fun_prop
  have : IsFiniteMeasure ((volume.restrict (Set.Ioc 0 Real.pi)).withDensity
      fun θ ↦ ENNReal.ofReal (2 / Real.pi * Real.sin θ ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal (hd.integrableOn_Ioc).2
  refine ⟨continuous_conjugacyAngle.measurable,
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map continuous_conjugacyAngle.aemeasurable f.continuous.aestronglyMeasurable,
    integral_comp_conjugacyAngle f.continuous.continuousOn,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hd.aemeasurable
      (ae_of_all _ fun θ ↦ by positivity),
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul]
  simp only [smul_eq_mul, mul_assoc, mul_comm (f _)]

/-- If `u` is Haar distributed on `SU(2)` and `θ` has density `(2/π) sin² θ` on `(0, π]`,
independently of `u`, then `u diag(e^{iθ}, e^{-iθ}) u⁻¹` is Haar distributed. Integrals over
`SU(2)` of arbitrary observables can therefore be computed in these coordinates. -/
theorem measurePreserving_mul_torusExp_mul_inv :
    MeasurePreserving (fun p : SU2 × ℝ ↦ p.1 * torusExp p.2 * p.1⁻¹)
      ((haarProb SU2).prod ((volume.restrict (Set.Ioc 0 Real.pi)).withDensity
        fun θ ↦ ENNReal.ofReal (2 / Real.pi * Real.sin θ ^ 2))) (haarProb SU2) := by
  have hm : Measurable fun p : SU2 × ℝ ↦ p.1 * torusExp p.2 * p.1⁻¹ :=
    ((continuous_fst.mul (continuous_torusExp.comp continuous_snd)).mul
      continuous_fst.inv).measurable
  -- Measurability of the multiplication on `SU2 × SU2` needs second countability, which `SU2`
  -- inherits from the second countable matrices.
  have : SecondCountableTopology SU2 := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hm' : Measurable fun p : SU2 × SU2 ↦ p.1 * p.2 * p.1⁻¹ :=
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  -- Replace `torusExp θ` by a Haar distributed element of which `θ` is the conjugacy angle.
  have h (g : SU2) : haarProb SU2 {u | u * torusExp (conjugacyAngle g) * u⁻¹ ∈ s} =
      haarProb SU2 {u | u * g * u⁻¹ ∈ s} := by
    obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_torusExp_conjugacyAngle g)
    rw [← measure_preimage_mul_right (haarProb SU2) c {u | u * g * u⁻¹ ∈ s}, ← hc]
    simp [mul_assoc]
  have hθ := measurePreserving_conjugacyAngle
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), ← hθ.map_eq,
    lintegral_map (measurable_measure_prodMk_right (hm hs)) hθ.measurable]
  calc _ = ∫⁻ g, haarProb SU2 {u | u * g * u⁻¹ ∈ s} ∂haarProb SU2 := lintegral_congr h
    _ = ∫⁻ u, haarProb SU2 ((fun g ↦ u * g * u⁻¹) ⁻¹' s) ∂haarProb SU2 :=
      (Measure.prod_apply_symm (hm' hs)).symm.trans (Measure.prod_apply (hm' hs))
    _ = haarProb SU2 s := by
      simp [(measurePreserving_conj (haarProb SU2) _).measure_preimage hs.nullMeasurableSet]

/-- **The Weyl integration formula for `SU(2)`**, for every class function `f`:
`∫ f dμ = (2/π) ∫₀^π sin² θ f(diag(e^{iθ}, e^{-iθ})) dθ`. No regularity of `f` is needed; the
identity holds as stated also when an integrand is not integrable, in which case the integrals
take their conventional value `0`. For continuous complex-valued `f` this is
`TauCeti.SU2.weyl_integration_formula`. -/
theorem integral_eq_intervalIntegral_torusExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SU2 → E} (hconj : ∀ u g : SU2, f (u * g * u⁻¹) = f g) :
    ∫ g, f g ∂haarProb SU2 =
      (2 / Real.pi) • ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 • f (torusExp θ) := by
  have hf (g : SU2) : f (torusExp (conjugacyAngle g)) = f g := by
    obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_torusExp_conjugacyAngle g)
    rw [← hc, hconj]
  have hθ := measurePreserving_conjugacyAngle
  have key : ∫ g, f g ∂haarProb SU2 = ∫ θ, f (torusExp θ) ∂(volume.restrict
      (Set.Ioc 0 Real.pi)).withDensity fun θ ↦ ENNReal.ofReal (2 / Real.pi * Real.sin θ ^ 2) := by
    by_cases h : AEStronglyMeasurable (fun θ ↦ f (torusExp θ)) ((volume.restrict
      (Set.Ioc 0 Real.pi)).withDensity fun θ ↦ ENNReal.ofReal (2 / Real.pi * Real.sin θ ^ 2))
    · rw [← hθ.map_eq, integral_map hθ.aemeasurable (hθ.map_eq ▸ h)]
      simp only [hf]
    · rw [integral_non_aestronglyMeasurable h, integral_non_aestronglyMeasurable fun h' ↦ h ?_]
      have hp := h'.comp_measurePreserving measurePreserving_mul_torusExp_mul_inv
      simp only [Function.comp_def, hconj] at hp
      exact hp.of_comp_snd (IsProbabilityMeasure.ne_zero _)
  rw [key, TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun θ ↦ by positivity),
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_smul]
  simp only [mul_smul]

end TauCeti.SU2
