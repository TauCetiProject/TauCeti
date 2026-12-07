/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# A countable family of compact sets between compact and open sets

In a locally compact, second-countable space there is a countable family of compact sets such
that every compact set `C` and every open set `W ⊇ C` have a member `K` of the family with
`C ⊆ K ⊆ W` (`TauCeti.exists_countable_compact_between`). This is the countable form of
Mathlib's `exists_compact_between`; it is what makes hyperspace topologies defined through
compact sets, such as the Fell topology on the closed sets, second countable. No separation
axiom is needed.

The members of the family are finite unions of compact sets `K` chosen, for each pair of basic
open sets `b`, `b'` of a countable basis for which one exists, with `b ⊆ K ⊆ b'`.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

/-- **A countable family of compact sets between compact and open sets.** In a locally compact,
second-countable space there is a countable family of compact sets such that every compact set
`C` and every open set `W` containing it have a member `K` of the family with `C ⊆ K ⊆ W`. -/
theorem exists_countable_compact_between (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    ∃ 𝒦 : Set (Set X), 𝒦.Countable ∧ (∀ K ∈ 𝒦, IsCompact K) ∧
      ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ K ∈ 𝒦, C ⊆ K ∧ K ⊆ W := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  have := hBc.to_subtype
  let P : B × B → Set X → Prop := fun p K ↦ IsCompact K ∧ (p.1 : Set X) ⊆ K ∧ K ⊆ p.2
  -- For each pair of basic sets `(b, b')`, a compact `K` with `b ⊆ K ⊆ b'` if there is one.
  have hchoice (p : B × B) : ∃ K, IsCompact K ∧ ((∃ K', P p K') → P p K) := by
    by_cases h : ∃ K', P p K'
    · exact ⟨h.choose, h.choose_spec.1, fun _ ↦ h.choose_spec⟩
    · exact ⟨∅, isCompact_empty, fun h' ↦ absurd h' h⟩
  choose K hK hKP using hchoice
  refine ⟨range fun s : Finset (B × B) ↦ ⋃ p ∈ s, K p, countable_range _,
    forall_mem_range.2 fun s ↦ s.isCompact_biUnion fun p _ ↦ hK p, fun C W hC hW hCW ↦ ?_⟩
  -- Every point of `C` lies in a basic set `b` with `b ⊆ K ⊆ b' ⊆ W` for a compact `K`.
  have hloc (x : X) (hx : x ∈ C) :
      ∃ p : B × B, x ∈ (p.1 : Set X) ∧ (∃ K, P p K) ∧ (p.2 : Set X) ⊆ W := by
    obtain ⟨b', hb', hxb', hb'W⟩ := hB.exists_subset_of_mem_open (hCW hx) hW
    obtain ⟨N, hN, hNb', hNc⟩ := local_compact_nhds ((hB.isOpen hb').mem_nhds hxb')
    obtain ⟨b, hb, hxb, hbN⟩ := hB.mem_nhds_iff.1 hN
    exact ⟨(⟨b, hb⟩, ⟨b', hb'⟩), hxb, ⟨N, hNc, hbN, hNb'⟩, hb'W⟩
  choose p hxp hpK hpW using hloc
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun x hx ↦ ((p x hx).1 : Set X))
    fun x hx ↦ (hB.isOpen (p x hx).1.property).mem_nhds (hxp x hx)
  refine ⟨_, ⟨t.image fun x : C ↦ p x x.property, rfl⟩, fun y hy ↦ ?_, iUnion₂_subset fun q hq ↦ ?_⟩
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_biUnion (Finset.mem_image_of_mem _ hxt) ((hKP _ (hpK x x.property)).2.1 hyx)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact (hKP _ (hpK x x.property)).2.2.trans (hpW x x.property)

end TauCeti
