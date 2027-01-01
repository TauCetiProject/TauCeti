/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry

/-!
# Quasi-isometries between normed spaces

A continuous linear equivalence between seminormed spaces is Lipschitz in both directions, so it is
a quasi-isometry.

## Main results

* `ContinuousLinearEquiv.quasiIsometric`: seminormed spaces related by a continuous linear
  equivalence are quasi-isometric.
-/

public section

open Metric

/-- Seminormed spaces related by a continuous linear equivalence are quasi-isometric. -/
theorem ContinuousLinearEquiv.quasiIsometric {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) : QuasiIsometric E F := by
  let L : ℝ := max 1 (max ‖(e : E →L[𝕜] F)‖ ‖(e.symm : F →L[𝕜] E)‖)
  refine (CoarseInverseWith.quasiIsometryWith (L := L) (C := 0) (f := e) (g := e.symm)
    (coarseInverseWith_iff.2 ⟨by simp, by simp⟩) ?_ ?_).quasiIsometric <;>
    refine coarseLipschitzWith_iff.2 ⟨le_max_left _ _, le_rfl, fun x y ↦ ?_⟩ <;>
    rw [add_zero]
  · refine ((e : E →L[𝕜] F).dist_le_opNorm x y).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine ((e.symm : F →L[𝕜] E).dist_le_opNorm x y).trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
