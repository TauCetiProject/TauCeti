/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Ascoli

import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Lipschitz maps with values in a compact set

For a pseudo-emetric space `X` and an emetric space `Y`, the `C`-Lipschitz maps `X → Y` with
values in a compact set `K` form a compact subset of `C(X, Y)`
(`TauCeti.isCompact_setOf_lipschitzWith_forall_apply_mem`). This is the Arzelà–Ascoli theorem: a
common Lipschitz constant makes the family equicontinuous, and its values at each point lie in `K`.
Unlike `TauCeti.isCompact_setOfPred_lipschitzWith`, the target need not be compact, so this applies
to families of paths in a compact subset of a normed space, such as the paths `t ↦ u(s, t)` of a
map with bounded derivative on a half-strip.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- **Arzelà–Ascoli for Lipschitz maps into a compact set.** The `C`-Lipschitz maps with values in
a compact set `K` form a compact subset of `C(X, Y)`. -/
theorem isCompact_setOf_lipschitzWith_forall_apply_mem {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] (C : ℝ≥0) {K : Set Y} (hK : IsCompact K) :
    IsCompact {f : C(X, Y) | LipschitzWith C f ∧ ∀ x, f x ∈ K} := by
  set A := {f : C(X, Y) | LipschitzWith C f ∧ ∀ x, f x ∈ K}
  have hK' : IsClosed {f : C(X, Y) | ∀ x, f x ∈ K} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ hK.isClosed.preimage (continuous_eval_const (F := C(X, Y)) x)
  have hA : IsClosed A :=
    ((isClosed_setOfPred_lipschitzWith C).preimage continuous_coeFun).inter hK'
  have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (LipschitzWith.uniformEquicontinuous (fun f : A ↦ ⇑(f : C(X, Y))) C
      fun f ↦ f.property.1).equicontinuous
    fun x ↦ ⟨K, hK, fun f ↦ f.property.2 x⟩
  rw [Subtype.range_coe] at hrange
  exact hrange.of_isClosed_subset hA subset_closure

end TauCeti
