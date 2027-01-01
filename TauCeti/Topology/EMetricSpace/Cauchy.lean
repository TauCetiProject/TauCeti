/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Cauchy families by comparison of distances

A family whose pairwise extended distances are bounded by those of a Cauchy family along the same
filter is Cauchy. In particular it converges if its codomain is complete.

## Main results

* `Cauchy.map_of_edist_le`.
-/

public section

open Filter
open scoped Uniformity

/-- A family dominated in pairwise extended distance by a Cauchy family is Cauchy along the same
filter. -/
theorem Cauchy.map_of_edist_le {ι X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : ι → Y} {g : ι → X} {l : Filter ι} (hf : Cauchy (l.map f))
    (h : ∀ i j, edist (g i) (g j) ≤ edist (f i) (f j)) : Cauchy (l.map g) := by
  obtain ⟨hne, hlim⟩ := cauchy_map_iff.1 hf
  refine cauchy_map_iff.2 ⟨hne, ?_⟩
  rw [uniformity_basis_edist.tendsto_right_iff] at hlim ⊢
  exact fun ε hε ↦ (hlim ε hε).mono fun p hp ↦ (h p.1 p.2).trans_lt hp
