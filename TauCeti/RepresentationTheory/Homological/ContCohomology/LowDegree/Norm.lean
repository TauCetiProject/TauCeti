/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Norm bounds for low-degree cochain differentials

`TauCeti.ContCohomology.norm_d1_apply_sub_le` bounds the difference of two degree-one
differentials at a pair. Pointwise bounds on the cochain error and its translate therefore
bound the differential error without requiring an isometric action. The estimate uses the
formula `TauCeti.ContCohomology.d1_apply`.
-/

public section

namespace TauCeti.ContCohomology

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
