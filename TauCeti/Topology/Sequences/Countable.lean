/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Sequences

/-!
# Countability of sequentially isolated points

A type that maps to a second-countable space is countable if each of its points is sequentially
isolated in the induced topology (`TauCeti.countable_of_forall_seq_eventually_eq`). This is how
isolated solutions of an equation are counted, when limits of solutions are controlled by a
compactness theorem for sequences.
-/

public section

open Filter Topology

namespace TauCeti

/-- A type is countable if it maps to a second-countable space so that every sequence whose images
converge to the image of a point is eventually equal to that point. -/
theorem countable_of_forall_seq_eventually_eq {α β : Type*} [TopologicalSpace β]
    [SecondCountableTopology β] (F : α → β)
    (h : ∀ a (s : ℕ → α), Tendsto (fun n ↦ F (s n)) atTop (𝓝 (F a)) → ∀ᶠ n in atTop, s n = a) :
    Countable α := by
  let : TopologicalSpace α := .induced F inferInstance
  have : SecondCountableTopology α := TopologicalSpace.secondCountableTopology_induced α β F
  have : DiscreteTopology α := discreteTopology_iff_nhds.2 fun a ↦ by
    refine le_antisymm ?_ (pure_le_nhds a)
    refine tendsto_id'.1 (tendsto_of_seq_tendsto fun s hs ↦ tendsto_pure.2 (h a s ?_))
    rw [nhds_induced] at hs
    exact tendsto_comap_iff.1 hs
  exact countable_of_Lindelof_of_discrete

end TauCeti
