/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Charts of a subspace depend on its germ

Whether a subspace `s` of a topological space has a chart at a point `a` depends only on `s` near
`a`: if the sets `s` and `t` agree near `a`, a chart of `t` at `a` gives a chart of `s` at `a` with
the same values (`OpenPartialHomeomorph.exists_mem_source_of_eventually_mem_iff`). So a subset
which is described near `a` by an equation, such as the set of small solutions of a nonlinear
problem, has the charts of the zero set of the equation.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- **Charts of a subspace depend on its germ.** If two sets `s` and `t` agree near a point `a`, a
chart of the subspace `t` at `a` gives a chart of the subspace `s` at `a`, whose source consists of
points of `t` and which takes the same values. -/
theorem exists_mem_source_of_eventually_mem_iff {s t : Set X} {a : X}
    (h : ∀ᶠ x in 𝓝 a, x ∈ s ↔ x ∈ t) (has : a ∈ s) (hat : a ∈ t) (φ : OpenPartialHomeomorph t E)
    (ha : ⟨a, hat⟩ ∈ φ.source) : ∃ ψ : OpenPartialHomeomorph s E, ⟨a, has⟩ ∈ ψ.source ∧
      ∀ x ∈ ψ.source, ∃ hx : x.val ∈ t, ψ x = φ ⟨x, hx⟩ := by
  obtain ⟨U, hUst, hU, haU⟩ := mem_nhds_iff.1 h
  have hs : U ∩ t ⊆ s := fun x hx ↦ (hUst hx.1).2 hx.2
  have hi : IsOpenEmbedding (inclusion hs) := .inclusion hs <| by
    convert hU.preimage (continuous_subtypeVal (p := (· ∈ s))) using 1
    exact ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (hUst hx).1 x.property⟩⟩
  have hj : IsOpenEmbedding (inclusion (inter_subset_right : U ∩ t ⊆ t)) :=
    .inclusion _ <| by
      convert hU.preimage (continuous_subtypeVal (p := (· ∈ t))) using 1
      exact ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩
  have : Nonempty ↥(U ∩ t) := ⟨⟨a, haU, hat⟩⟩
  have : Nonempty E := ⟨φ ⟨a, hat⟩⟩
  refine ⟨((hj.toOpenPartialHomeomorph _).trans φ).liftOpenEmbedding hi,
    by simpa using ⟨⟨haU, hat⟩, ha⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact ⟨x.property.2, by rw [liftOpenEmbedding_apply, trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]⟩

end OpenPartialHomeomorph
