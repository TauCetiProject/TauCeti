/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Lipschitz bounds for finite maxima

A nonempty finite maximum of real-valued functions with a common Lipschitz bound
has the same bound.
-/

public section

open scoped NNReal

/-- The pointwise maximum of a nonempty finite family of uniformly Lipschitz
real-valued functions has the same Lipschitz constant. -/
theorem LipschitzWith.finset_sup'_apply {X ι : Type*} [PseudoEMetricSpace X]
    {K : ℝ≥0} {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, LipschitzWith K (f i)) :
    LipschitzWith K (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  simpa only [← Finset.sup'_apply] using
    Finset.sup'_induction hs f (p := LipschitzWith K)
      (fun g hg h hh ↦ by simpa only [Pi.sup_def, max_self] using hg.max hh) hf
