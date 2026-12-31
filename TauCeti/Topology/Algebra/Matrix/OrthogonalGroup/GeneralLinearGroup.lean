/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal

/-!
# The orthogonal group as a topological subgroup of the general linear group

The inclusion `TauCeti.orthogonalGroupToGL : O(n) → GL(n, k)` is continuous
(`TauCeti.continuous_orthogonalGroupToGL`): the inverse of an orthogonal matrix is its transpose.
-/

public section

namespace TauCeti

/-- The inclusion of the orthogonal group in the general linear group is continuous. -/
theorem continuous_orthogonalGroupToGL (k : Type*) [CommRing k] [TopologicalSpace k] (n : ℕ) :
    Continuous (orthogonalGroupToGL k n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simpa only [Function.comp_def, orthogonalGroupToGL_coe] using continuous_subtypeVal
  · simp only [← map_inv, orthogonalGroupToGL_coe]
    exact continuous_subtypeVal.matrix_transpose

end TauCeti
