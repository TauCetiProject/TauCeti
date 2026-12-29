/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor

/-!
# Secant slopes of Lipschitz maps

`LipschitzOnWith.norm_slope_le` bounds the norm of every secant slope by the Lipschitz
constant, including the zero slope at coincident points.
-/

public section

open scoped NNReal

/-- The Lipschitz constant bounds the norm of the slope between any two points of the set. -/
theorem LipschitzOnWith.norm_slope_le {𝕜 E P : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [PseudoMetricSpace P] [NormedAddTorsor E P] {f : 𝕜 → P} {s : Set 𝕜}
    {K : ℝ≥0} {a b : 𝕜} (hf : LipschitzOnWith K f s) (ha : a ∈ s) (hb : b ∈ s) :
    ‖slope f a b‖ ≤ K := by
  rcases eq_or_ne b a with rfl | hne
  · simp
  rw [slope, norm_smul, norm_inv]
  apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
  simpa only [dist_eq_norm_vsub E, dist_eq_norm, mul_comm (K : ℝ)] using hf.dist_le_mul b hb a ha
