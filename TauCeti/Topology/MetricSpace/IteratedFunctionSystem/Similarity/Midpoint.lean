/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.LinearAlgebra.AffineSpace.MidpointZero

/-!
# The midpoint system

For a family of points `a : ι → P` of a real normed affine space, the maps
`x ↦ midpoint ℝ (a i) x` form an iterated function system `TauCeti.midpointIFS a` with every ratio
`1/2`, and it is a similarity system (`TauCeti.isSimilarity_midpointIFS`). Its attractor for the
vertices of a simplex is the Sierpiński simplex, and for the corners of a triangle the Sierpiński
gasket.
-/

public section

open AffineMap

namespace TauCeti

variable {ι V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The similarity system of the maps `x ↦ midpoint ℝ (a i) x`, with every ratio `1/2`. -/
@[expose] noncomputable def midpointIFS (a : ι → P) : IFS ι P where
  toFun i := midpoint ℝ (a i)
  ratio _ := 2⁻¹
  ratio_pos _ := by norm_num
  ratio_lt_one _ := by norm_num
  lipschitz i := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [← homothety_one_half, ← homothety_one_half, dist_homothety]
    norm_num

/-- The maps of the midpoint system take the midpoint with the points `a i`. -/
@[simp]
theorem midpointIFS_apply (a : ι → P) (i : ι) (x : P) :
    midpointIFS a i x = midpoint ℝ (a i) x :=
  rfl

/-- Every map of the midpoint system has ratio `1/2`. -/
@[simp]
theorem midpointIFS_ratio (a : ι → P) (i : ι) : (midpointIFS a).ratio i = 2⁻¹ :=
  rfl

/-- The midpoint system is a similarity system: each of its maps halves all distances. -/
theorem isSimilarity_midpointIFS (a : ι → P) : (midpointIFS a).IsSimilarity where
  dist_image i x y := by
    rw [midpointIFS_apply, midpointIFS_apply, midpointIFS_ratio, ← homothety_one_half,
      ← homothety_one_half, dist_homothety]
    norm_num

end TauCeti
