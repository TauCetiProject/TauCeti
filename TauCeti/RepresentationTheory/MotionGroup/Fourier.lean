/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Fourier.LpSpace.EuclideanPlane
public import TauCeti.Analysis.Fourier.MotionGroup
public import TauCeti.RepresentationTheory.MotionGroup.QuasiRegular
public import TauCeti.RepresentationTheory.MotionGroup.Realization
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.RepresentationTheory.MotionGroup.Intertwiner

/-!
# Decomposition of the quasi-regular representation of the plane motion group

The Fourier transform takes the pullback by a motion to a rotation of the frequency
and multiplication by a character. Both operations preserve each frequency circle.
With Mathlib's Fourier convention, the action on the circle of radius `ρ` is the circle
model of frequency `-2πρ`.

* `fourier_comp_motionApply_circle` gives the formula for the Fourier integral.
* `Lp.fourierCircleEquiv` is a unitary equivalence onto the space of square-integrable
  families of circle functions with measure `2πρ dρ`.
* `fourierCircleEquiv_quasiRegular` gives the intertwining law for every `L²` vector.
  Its exceptional set of radii may depend on the vector and motion.
* `fourierInvCircleEquiv_quasiRegular` gives the positive-frequency version by a half-turn.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  vol. 1, §4.4.1 (1)–(7), pp. 193–195.
* B. Braams, [lean-SFVK](https://github.com/bjbraams/lean-SFVK),
  `SFVK/MotionGroups/Hankel.lean`, for the pointwise statement
  `fourier_comp_motionApply_circle`.
-/

public noncomputable section

open MeasureTheory Matrix.SpecialOrthogonalGroup Set Filter
open MeasureTheory.Lp (fourierCircleEquiv fourierInvCircleEquiv)
open scoped Real FourierTransform ENNReal

namespace TauCeti.MotionGroup

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "𝕋" => AddCircle (2 * π)
attribute [local instance] TauCeti.Probability.factTwoPiPosUniformCircle
local notation "σ" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ν" => (ENNReal.ofReal (2 * π) • Measure.volumeIoiPow 1)
local notation "V" => Lp ℂ 2 (volume : Measure E)

/-- On the circle of radius `ρ`, the Fourier integral transforms under the circle
model `T_{-2πρ}`. The formula also holds at zero and for signed radii. -/
theorem fourier_comp_motionApply_circle (g : MotionGroup 2) (f : E → ℂ) (ρ : ℝ) (ψ : 𝕋) :
    𝓕 (fun x ↦ f (motionApply g⁻¹ x)) (ρ • (circleSphereHomeomorph ψ : E)) =
      circleAction (-(2 * π * ρ)) g (fun θ ↦ 𝓕 f (ρ • (circleSphereHomeomorph θ : E))) ψ := by
  rw [fourier_comp_motionApply, circleAction_apply, circleMultiplier_def]
  simp only [map_smul, toEuclideanLin_circleSphereHomeomorph, map_inv, toAdd_inv,
    sub_eq_add_neg, real_inner_smul_right, smul_eq_mul]
  push_cast
  ring_nf

private theorem fourierCircleEquiv_quasiRegular_toLp (g : MotionGroup 2)
    {f : E → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ∀ᵐ ρ : Ioi (0 : ℝ) ∂ν, ∀ U, IsCircleRealization (-(2 * π * (ρ : ℝ))) U →
      fourierCircleEquiv (quasiRegular 2 g (h₂.toLp f)) ρ =
        U g (fourierCircleEquiv (h₂.toLp f) ρ) := by
  have hg := measurePreserving_motionApply g⁻¹
  rw [quasiRegular_apply, Lp.toLp_compMeasurePreserving]
  filter_upwards [(hg.integrable_comp_of_integrable hf).ae_ae_fourierCircleEquiv_toLp
    (h₂.comp_measurePreserving hg), hf.ae_ae_fourierCircleEquiv_toLp h₂] with ρ h₁ h₀ U hU
  apply Lp.ext
  have hs := (measurePreserving_sub_right σ (rotAngleHom g.right).toAdd).quasiMeasurePreserving
  filter_upwards [h₁, hs.ae h₀, hU.ae_eq g (fourierCircleEquiv (h₂.toLp f) ρ)] with ψ h h' hu
  rw [h, hu, Function.comp_def, fourier_comp_motionApply_circle]
  simp only [circleAction_apply, h']

/-- **Decomposition into circle models.** For each motion and `L²` vector, at almost every
radius `ρ` the corresponding section transforms by any realization of `T_{-2πρ}`. -/
theorem fourierCircleEquiv_quasiRegular (g : MotionGroup 2) (f : V) :
    ∀ᵐ ρ : Ioi (0 : ℝ) ∂ν, ∀ U, IsCircleRealization (-(2 * π * (ρ : ℝ))) U →
      fourierCircleEquiv (quasiRegular 2 g f) ρ = U g (fourierCircleEquiv f ρ) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · -- Take one subsequence along which both families of sections converge in L² of the circle.
    refine IsSeqClosed.isClosed fun {u v} hu hv ↦ ?_
    have h₀ := tendstoInMeasure_of_tendsto_Lp ((fourierCircleEquiv.continuous.tendsto v).comp hv)
    have h₁ := tendstoInMeasure_of_tendsto_Lp
      (((fourierCircleEquiv.continuous.comp (quasiRegular 2 g).continuous).tendsto v).comp hv)
    obtain ⟨s, -, hs⟩ := (h₀.prodMk h₁).exists_seq_tendsto_ae
    filter_upwards [hs, ae_all_iff.2 hu] with ρ hρ hall U hU
    exact (isClosed_eq continuous_snd ((U g).continuous.comp continuous_fst)).mem_of_tendsto
      hρ (.of_forall fun i ↦ hall (s i) U hU)
  · rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp, dite_eq_right two_ne_zero]
    exact fourierCircleEquiv_quasiRegular_toLp g φ.integrable _

/-- **Positive-frequency decomposition.** The inverse Fourier transform identifies
the quasi-regular representation with the family `T_{2πρ}` for `ρ > 0`. -/
theorem fourierInvCircleEquiv_quasiRegular (g : MotionGroup 2) (f : V) :
    ∀ᵐ ρ : Ioi (0 : ℝ) ∂ν, ∀ U, IsCircleRealization (2 * π * (ρ : ℝ)) U →
      fourierInvCircleEquiv (quasiRegular 2 g f) ρ = U g (fourierInvCircleEquiv f ρ) := by
  filter_upwards [fourierCircleEquiv_quasiRegular g f,
    Lp.fourierInvCircleEquiv_ae_eq_translateLp (quasiRegular 2 g f),
    Lp.fourierInvCircleEquiv_ae_eq_translateLp f] with ρ h h₁ h₀ U hU
  obtain ⟨W, hW⟩ := exists_circleRealization (-(2 * π * (ρ : ℝ)))
  rw [h₁, h₀, h W hW]
  exact hW.translateLp_pi_intertwines (by rw [neg_neg]; exact hU) g _

end TauCeti.MotionGroup
