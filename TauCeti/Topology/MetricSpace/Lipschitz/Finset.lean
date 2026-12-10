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
theorem LipschitzWith.finset_sup' {X ι : Type*} [PseudoMetricSpace X]
    {K : ℝ≥0} {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, LipschitzWith K (f i)) :
    LipschitzWith K (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  have h (a b : X) : s.sup' hs (fun i ↦ f i a) - s.sup' hs (fun i ↦ f i b) ≤
      (K : ℝ) * dist a b := by
    obtain ⟨i, hi, hei⟩ := s.exists_mem_eq_sup' hs (fun i ↦ f i a)
    rw [hei]
    calc
      _ ≤ f i a - f i b := sub_le_sub_left (s.le_sup' (fun j ↦ f j b) hi) _
      _ ≤ |f i a - f i b| := le_abs_self _
      _ ≤ _ := by simpa only [Real.dist_eq] using (hf i hi).dist_le_mul a b
  exact ⟨h x y, by simpa only [dist_comm y x] using h y x⟩
