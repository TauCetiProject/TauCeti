/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.CantorScheme

/-!
# Closed domains of complete Cantor schemes

A closure-antitone scheme with vanishing diameter on a complete metric space
has closed induced-map domain. A branch belongs to the domain exactly when each
of its nodes is nonempty; empty nodes are permitted elsewhere in the scheme.
As in Mathlib's Cantor-scheme API, the scheme is indexed by an arbitrary type;
closedness of the domain additionally asks that index to be discrete, which is
the hypothesis under which `VanishingDiam.map_continuous` is stated.

The proof of `CantorScheme.VanishingDiam.mem_domain_of_nonempty` adapts the proof of Mathlib's
`CantorScheme.ClosureAntitone.map_of_vanishingDiam` in `Mathlib.Topology.MetricSpace.CantorScheme`,
whose total nonemptiness hypothesis `∀ l, (A l).Nonempty` is here weakened to nonemptiness of the
nodes along a single branch.
-/

public section

open Set Filter Topology PiNat

namespace CantorScheme

variable {β X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
  {A : List β → Set X}

namespace VanishingDiam

/-- A branch through nonempty nodes of a complete shrinking scheme has a limit. -/
theorem mem_domain_of_nonempty (hdiam : VanishingDiam A) (hanti : ClosureAntitone A)
    {x : ℕ → β} (hne : ∀ n, (A (res x n)).Nonempty) : x ∈ (inducedMap A).1 := by
  classical
  choose u hu using hne
  have hmon : Antitone fun n ↦ A (res x n) := antitone_nat_of_succ_le fun n ↦
    hanti.antitone (res x n) (x n)
  have humem (n m : ℕ) (h : n ≤ m) : u m ∈ A (res x n) := hmon h (hu m)
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := hdiam.dist_lt ε hε x
    exact ⟨n, fun i hi j hj ↦ hn (u i) (humem n i hi) (u j) (humem n j hj)⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, mem_iInter.2 fun n ↦ ?_⟩
  apply hanti (res x n) (x n)
  apply mem_closure_of_tendsto hz
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  exact humem (n + 1) m hm

/-- The domain of a complete shrinking scheme consists of branches with nonempty nodes. -/
theorem mem_domain_iff_nonempty (hdiam : VanishingDiam A) (hanti : ClosureAntitone A)
    (x : ℕ → β) : x ∈ (inducedMap A).1 ↔ ∀ n, (A (res x n)).Nonempty := by
  refine ⟨fun hx n ↦ ⟨(inducedMap A).2 ⟨x, hx⟩, map_mem ⟨x, hx⟩ n⟩,
    fun hx ↦ mem_domain_of_nonempty hdiam hanti hx⟩

/-- Allowing empty nodes in a complete shrinking scheme gives a closed domain. -/
theorem isClosed_domain [TopologicalSpace β] [DiscreteTopology β] (hdiam : VanishingDiam A)
    (hanti : ClosureAntitone A) : IsClosed (inducedMap A).1 := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨n, hn⟩ : ∃ n, ¬ (A (res x n)).Nonempty := by
    by_contra h
    push Not at h
    exact hx (mem_domain_of_nonempty hdiam hanti h)
  apply mem_of_superset ((isOpen_cylinder (fun _ ↦ β) x n).mem_nhds
    (self_mem_cylinder x n))
  intro y hy hd
  rw [cylinder_eq_res] at hy
  exact hn ⟨(inducedMap A).2 ⟨y, hd⟩, by rw [← hy]; exact map_mem ⟨y, hd⟩ n⟩

end VanishingDiam

end CantorScheme
