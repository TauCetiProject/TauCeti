/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Analysis.Normed.Group.Uniform

import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Norm bounds for low-degree cochain differentials

`TauCeti.ContCohomology.norm_d1_apply_sub_le` bounds the difference of two degree-one
differentials at a pair. Pointwise bounds on the cochain error and its translate therefore
bound the differential error without requiring an isometric action. The estimate uses the
formula `TauCeti.ContCohomology.d1_apply`.

`norm_d0_apply_le` and `tendstoUniformly_d0` control degree-zero differentials when the
scalar maps have a common Lipschitz constant.
-/

public section

namespace TauCeti.ContCohomology

open Filter Topology
open scoped NNReal

section DegreeZero

variable {G E : Type*} [SeminormedAddCommGroup E] [DistribSMul G E]

/-- A Lipschitz scalar map bounds its degree-zero differential with constant `K + 1`. -/
theorem norm_d0_apply_le {K : ℝ≥0} (g : G)
    (h : LipschitzWith K (fun y : E ↦ g • y)) (z : E) :
    ‖d0 G E z g‖ ≤ (K + 1 : ℝ) * ‖z‖ := by
  calc
    ‖d0 G E z g‖ ≤ ‖g • z‖ + ‖z‖ := by simpa only [d0_apply] using norm_sub_le (g • z) z
    _ ≤ K * ‖z‖ + ‖z‖ := add_le_add (h.norm_le_mul (smul_zero g) z) le_rfl
    _ = (K + 1 : ℝ) * ‖z‖ := by ring

/-- A common Lipschitz constant for the scalar maps makes convergence of primitives imply
uniform convergence of their coboundaries, for arbitrary seminormed coefficients. -/
theorem tendstoUniformly_d0 {ι : Type*} {l : Filter ι} {b : ι → E} {x : E} {K : ℝ≥0}
    (h : ∀ g : G, LipschitzWith K (fun y : E ↦ g • y)) (hb : Tendsto b l (𝓝 x)) :
    TendstoUniformly (fun i ↦ d0 G E (b i)) (d0 G E x) l := by
  have hbound : Tendsto (fun i ↦ (K + 1 : ℝ) * ‖b i - x‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hb).const_mul (K + 1 : ℝ)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hbound.eventually_lt_const hε] with i hi
  intro g
  have hdiff : d0 G E (b i) g - d0 G E x g = d0 G E (b i - x) g := by
    simp only [map_sub, Pi.sub_apply]
  rw [dist_comm, dist_eq_norm, hdiff]
  exact (norm_d0_apply_le g (h g) _).trans_lt hi

end DegreeZero

variable {G E : Type*} [Mul G] [SeminormedAddCommGroup E] [DistribSMul G E]

/-- The difference of two degree-one differentials is bounded pointwise by the sum of the norms of
the three terms of the differential of the difference. -/
theorem norm_d1_apply_sub_le (f a : G → E) (g h : G) :
    ‖d1 G E f (g, h) - d1 G E a (g, h)‖ ≤
      ‖g • (f h - a h)‖ + ‖f (g * h) - a (g * h)‖ + ‖f g - a g‖ := by
  have hdiff : d1 G E f (g, h) - d1 G E a (g, h) = d1 G E (f - a) (g, h) := by
    rw [map_sub, Pi.sub_apply]
  rw [hdiff, d1_apply]
  simp only [Pi.sub_apply]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

end TauCeti.ContCohomology
