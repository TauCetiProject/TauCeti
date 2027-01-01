/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Topology.Compactness.Compact

/-!
# Uniform scales on compact sets in extended pseudometric spaces

If near each point of a compact set a property of a neighbourhood holds with some constant, and the
property passes to smaller sets and to larger constants, then it holds with one constant on the
balls of one finite radius about all points of the set
(`IsCompact.exists_forall_eball_of_forall_exists_nhds`). Mathlib's Lebesgue number lemmas give the
common radius, and `IsCompact.exists_forall_of_forall_exists_eventually` the common constant.
-/

public section

open Filter Metric Topology
open scoped NNReal

/-- **One constant at one scale on a compact set.** Let `p a T` be a property of a constant `a` and
a set `T` which passes to subsets of `T` and to constants above `a` for a directed relation `r`. If
each point of a compact set `K` has a neighbourhood with the property for some constant, then there
are one radius `δ > 0` and one constant `a` such that the ball of radius `δ` about every point of
`K` has the property with the constant `a`. -/
theorem IsCompact.exists_forall_eball_of_forall_exists_nhds {X α : Type*} [PseudoEMetricSpace X]
    {r : α → α → Prop} [IsDirected α r] [Nonempty α] {K : Set X} (hK : IsCompact K)
    {p : α → Set X → Prop} (hr : ∀ ⦃a b⦄, r a b → ∀ ⦃T⦄, p a T → p b T)
    (hp : ∀ ⦃a S T⦄, S ⊆ T → p a T → p a S) (h : ∀ x ∈ K, ∃ T ∈ 𝓝 x, ∃ a, p a T) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ a, ∀ x ∈ K, p a (eball x δ) := by
  obtain ⟨a, ha⟩ := hK.exists_forall_of_forall_exists_eventually (r := r)
    (p := fun a x ↦ ∃ T ∈ 𝓝 x, p a T) (fun _ _ hab _ ⟨T, hT, hpT⟩ ↦ ⟨T, hT, hr hab hpT⟩)
    fun x hx ↦ by
      obtain ⟨T, hT, a, hpT⟩ := h x hx
      exact ⟨a, nhdsWithin_le_nhds ((eventually_mem_nhds_iff.2 hT).mono fun _ hy ↦ ⟨T, hy, hpT⟩)⟩
  choose! T hT hpT using ha
  -- A Lebesgue number of the cover of `K` by the sets `T y`.
  obtain ⟨δ, hδ, hδT⟩ := uniformity_basis_edist_nnreal.lebesgue_number_lemma_nhds'
    (U := fun y _ ↦ T y) hK hT
  refine ⟨δ, hδ, a, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hδT x hx
  exact hp (fun z hz ↦ hy (mem_eball.1 hz)) (hpT y y.property)
