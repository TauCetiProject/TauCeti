/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Chart.Basic

/-!
# Radial potentials in isometric Euclidean cone charts

Half the squared cone radius extends smoothly from an isometric chart to the
model space. Its differential is nonzero precisely at positive-radius chart
points, and its global half-level is regular.

## References

* B. Kleiner and J. Lott, [Notes on Perelman's papers](https://arxiv.org/abs/math/0605667),
  Theorem 41.2, Case 2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open scoped ContDiff

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} (hc : RayComparison p)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half the squared radius in a distance-preserving Euclidean cone chart has a smooth extension.
The differential vanishes in the chart exactly at radius zero and is nonzero at every point of
the extension's half-level. -/
theorem exists_contDiff_asymptoticCone_radialPotential
    (F : OpenPartialHomeomorph E (AsymptoticCone p hc))
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x ∈ F.source, (asymptoticConeRadius hc (F x) : ℝ) ^ 2 / 2 = f x) ∧
      (∀ x ∈ F.source, fderiv ℝ f x ≠ 0 ↔ asymptoticConeRadius hc (F x) ≠ 0) ∧
      (∀ x, f x = 1 / 2 → fderiv ℝ f x ≠ 0) := by
  obtain ⟨c, hc'⟩ := exists_asymptoticConeRadius_eq_norm_sub hc F hF
  let f := fun x : E ↦ ‖x - c‖ ^ 2 / 2
  have hderiv (x : E) : ‖fderiv ℝ f x‖ = ‖x - c‖ := by
    have hnorm : HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
      simpa [ofNat_smul_eq_nsmul] using ((hasFDerivAt_id x).sub_const c).norm_sq
    have hscale : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
    have hd : HasFDerivAt f (innerSL ℝ (x - c)) x := by
      simpa only [f, div_eq_mul_inv, smul_smul, hscale, one_smul] using
        hnorm.mul_const (2 : ℝ)⁻¹
    rw [hd.fderiv, innerSL_apply_norm]
  refine ⟨f, ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _, ?_, ?_, ?_⟩
  · intro x hx
    rw [hc' x hx]
  · intro x hx
    rw [← norm_ne_zero_iff, hderiv, ← hc' x hx, Ne, NNReal.coe_eq_zero]
  · intro x hx
    rw [← norm_ne_zero_iff, hderiv]
    intro hzero
    simp [f, hzero] at hx

end TauCeti
