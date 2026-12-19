/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity of weight normalization away from zero total

A continuous family of weights stays continuous after normalization wherever its total
is nonzero. In particular, normalizing nonnegative real weights with positive total
produces a continuous map into the standard simplex.
-/

public section

namespace TauCeti

/-- Weight normalization is continuous at vectors with nonzero total. -/
@[fun_prop]
theorem continuousAt_normalizeWeights {R ι : Type*} [DivisionSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [ContinuousInv₀ R] [Fintype ι] {x : ι → R} (hx : ∑ i, x i ≠ 0) :
    ContinuousAt normalizeWeights x := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  simp only [normalizeWeights_apply]
  exact (continuous_apply i).continuousAt.div
    (continuous_finsetSum _ fun j _ ↦ continuous_apply j).continuousAt hx

end TauCeti
