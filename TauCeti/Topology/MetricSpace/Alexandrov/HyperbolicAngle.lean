/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hyperbolic comparison angles

The angle opposite the third side in the curvature minus one model is given
by the hyperbolic cosine rule. Continuity only requires positivity of the two
adjacent sides, including when the triangle is degenerate.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)

* Burago–Gromov–Perelman (1992), Definition 2.3.
-/

open Filter Topology

public noncomputable section

namespace TauCeti

/-- The hyperbolic comparison angle with adjacent sides `r`, `s` and opposite
side `t`, in the model of constant curvature minus one. -/
def hyperbolicComparisonAngle (r s t : ℝ) : ℝ :=
  Real.arccos ((Real.cosh r * Real.cosh s - Real.cosh t) /
    (Real.sinh r * Real.sinh s))

/-- The hyperbolic cosine rule computes the comparison angle from its three side lengths. -/
theorem hyperbolicComparisonAngle_def (r s t : ℝ) :
    hyperbolicComparisonAngle r s t = Real.arccos
      ((Real.cosh r * Real.cosh s - Real.cosh t) / (Real.sinh r * Real.sinh s)) := (rfl)

/-- The totalized hyperbolic comparison angle is nonnegative for all real side inputs. -/
theorem hyperbolicComparisonAngle_nonneg (r s t : ℝ) : 0 ≤ hyperbolicComparisonAngle r s t :=
  Real.arccos_nonneg _

/-- The totalized hyperbolic comparison angle never exceeds pi. -/
theorem hyperbolicComparisonAngle_le_pi (r s t : ℝ) : hyperbolicComparisonAngle r s t ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Exchanging the two adjacent sides preserves the comparison angle. -/
theorem hyperbolicComparisonAngle_comm (r s t : ℝ) :
    hyperbolicComparisonAngle r s t = hyperbolicComparisonAngle s r t := by
  simp only [hyperbolicComparisonAngle, mul_comm]

/-- The hyperbolic cosine expression belongs to the domain of the inverse
cosine for side lengths satisfying the triangle inequalities. -/
theorem hyperbolicComparisonCos_mem_Icc {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hrs : |r - s| ≤ t) (htop : t ≤ r + s) :
    (Real.cosh r * Real.cosh s - Real.cosh t) / (Real.sinh r * Real.sinh s) ∈
      Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < Real.sinh r * Real.sinh s :=
    mul_pos (Real.sinh_pos_iff.mpr hr) (Real.sinh_pos_iff.mpr hs)
  have hupper : Real.cosh t ≤ Real.cosh (r + s) :=
    Real.cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg ht, abs_of_pos (add_pos hr hs)] using htop)
  have hlower : Real.cosh (r - s) ≤ Real.cosh t :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg ht] using hrs)
  rw [Real.cosh_add] at hupper
  rw [Real.cosh_sub] at hlower
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith
  · apply (div_le_iff₀ hden).mpr
    linarith

/-- The comparison angle satisfies the hyperbolic cosine rule without using
the totalized inverse cosine outside its geometric domain. -/
theorem cos_hyperbolicComparisonAngle {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hrs : |r - s| ≤ t) (htop : t ≤ r + s) :
    Real.cos (hyperbolicComparisonAngle r s t) =
      (Real.cosh r * Real.cosh s - Real.cosh t) / (Real.sinh r * Real.sinh s) := by
  exact Real.cos_arccos (hyperbolicComparisonCos_mem_Icc hr hs ht hrs htop).1
    (hyperbolicComparisonCos_mem_Icc hr hs ht hrs htop).2

/-- Hyperbolic comparison angles are continuous under convergence of the real
side inputs as long as both limiting adjacent sides are nonzero. -/
theorem tendsto_hyperbolicComparisonAngle {ι : Type*} {l : Filter ι}
    {r s t : ι → ℝ} {r₀ s₀ t₀ : ℝ}
    (hr : Tendsto r l (𝓝 r₀)) (hs : Tendsto s l (𝓝 s₀))
    (ht : Tendsto t l (𝓝 t₀)) (hr₀ : r₀ ≠ 0) (hs₀ : s₀ ≠ 0) :
    Tendsto (fun i ↦ hyperbolicComparisonAngle (r i) (s i) (t i)) l
      (𝓝 (hyperbolicComparisonAngle r₀ s₀ t₀)) := by
  exact Real.continuous_arccos.continuousAt.tendsto.comp
    (((Real.continuous_cosh.tendsto _ |>.comp hr).mul
      (Real.continuous_cosh.tendsto _ |>.comp hs) |>.sub
      (Real.continuous_cosh.tendsto _ |>.comp ht)).div
      ((Real.continuous_sinh.tendsto _ |>.comp hr).mul
        (Real.continuous_sinh.tendsto _ |>.comp hs))
      (mul_ne_zero (Real.sinh_ne_zero.mpr hr₀) (Real.sinh_ne_zero.mpr hs₀)))

end TauCeti
