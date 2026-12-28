/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Rademacher.Basic
public import TauCeti.Statistics.Learning.Risk.Margin

/-!
# The Rademacher complexity of the ramp losses

The ramp loss `TauCeti.rampLoss ρ` is `|ρ|⁻¹`-Lipschitz, so Talagrand's contraction inequality
`TauCeti.empiricalRademacherComplexity_comp_le` bounds the empirical Rademacher complexity of the
class of ramp losses of the margins of a class `f` of scores by `|ρ|⁻¹` times that of `f` on the
features of the sample, the labels being absorbed by the symmetry of the Rademacher signs. With
`TauCeti.marginError_le_integral_rampLoss`, this is how a uniform deviation bound for the ramp
losses becomes a margin bound for the misclassification risk.

## Main results

* `TauCeti.empiricalRademacherComplexity_rampLoss_le`: the contraction bound for the class of
  ramp losses.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018: the proof of Thm. 5.8, pp. 94–95, whose contraction step for the class of margin
  losses is the bound here.
-/

public section

noncomputable section

namespace TauCeti

/-- **Contraction for the margin losses.** For a class `f : T → X → ℝ` of scores and a labelled
sample `z : Fin n → X × Bool`, the class of ramp losses `rampLoss ρ (labelSign y * f t x)` of the
margins has empirical Rademacher complexity at most `|ρ|⁻¹` times the complexity of `f` on the
features `(z i).1` of the sample. -/
theorem empiricalRademacherComplexity_rampLoss_le {T X : Type*} {n : ℕ} (f : T → X → ℝ) (ρ : ℝ)
    (z : Fin n → X × Bool) :
    empiricalRademacherComplexity (fun t w ↦ rampLoss ρ (labelSign w.2 * f t w.1)) z ≤
      ((|ρ|⁻¹ : ℝ) : EReal) * empiricalRademacherComplexity f fun i ↦ (z i).1 := by
  have h := empiricalRademacherComplexity_comp_le (fun t (w : X × Bool) ↦ labelSign w.2 * f t w.1)
    (fun _ ↦ rampLoss ρ) ‖ρ‖₊⁻¹ (fun _ ↦ lipschitzWith_rampLoss ρ) z
  rwa [empiricalRademacherComplexity_labelSign_mul (fun t (w : X × Bool) ↦ f t w.1) Prod.snd,
    empiricalRademacherComplexity_comp_right, NNReal.coe_inv, coe_nnNorm,
    Real.norm_eq_abs] at h

end TauCeti
