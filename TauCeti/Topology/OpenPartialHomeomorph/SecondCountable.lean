/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Second countability from a countable chart cover

For a locally compact space, a single nonempty chart into a real normed space forces the
model to be finite-dimensional. Thus a countable cover by such charts gives second countability
even when the dimension of the model is unknown.
-/

public section

open Set TopologicalSpace

namespace TauCeti

/-- A locally compact space covered by the sources of countably many open partial
homeomorphisms into a real normed space is second countable. -/
theorem secondCountableTopology_of_iUnion_source {X V α : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [Countable α]
    {φ : α → OpenPartialHomeomorph X V} (hcov : ⋃ i, (φ i).source = univ) :
    SecondCountableTopology X := by
  rcases isEmpty_or_nonempty X with h | h
  · infer_instance
  obtain ⟨x⟩ := h
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcov x
  obtain ⟨K, hK, hsub, hcomp⟩ := local_compact_nhds ((φ i).open_source.mem_nhds hi)
  have : FiniteDimensional ℝ V := .of_totallyBounded_nhds ℝ ((φ i).image_mem_nhds hi hK)
    (hcomp.image_of_continuousOn ((φ i).continuousOn.mono hsub)).totallyBounded
  have (j : α) : SecondCountableTopology (φ j).source := (φ j).secondCountableTopology_source
  exact secondCountableTopology_of_countable_cover (fun j ↦ (φ j).open_source) hcov

end TauCeti
