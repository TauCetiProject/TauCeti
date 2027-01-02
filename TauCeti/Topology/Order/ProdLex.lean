/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Order.Basic
import TauCeti.Order.Prod

/-!
# Separability of lexicographic products

In the order topology of a lexicographic product `α ×ₗ β`, the vertical open intervals
`((x, a), (x, b))`, one for each `x : α`, are pairwise disjoint. If `β` has a nonempty open interval
`(a, b)`, they are nonempty, so a separable lexicographic product has a countable first factor.

For a nonempty `α` and a linear order `β` with a nonempty open interval this is the only obstruction
beyond the separability of `β`: the product is separable exactly when `α` is countable and `β` is
separable (`Prod.Lex.separableSpace_iff`). In particular the lexicographically ordered unit square
is not separable.

The nonempty open interval in `β` matters: `ℝ ×ₗ Bool` is separable, although `ℝ` is uncountable
(see Mathlib's `Counterexamples.SeparableNotSecondCountable`).

Both directions compare `β` with the vertical fibres of the product:
`Prod.Lex.isEmbedding_toLex_mk` says that `b ↦ (x, b)` is a topological embedding of `β` for the
order topologies.
-/

public section

open Set Topology TopologicalSpace

namespace Prod.Lex

variable {α β : Type*} [Preorder α] [TopologicalSpace (α ×ₗ β)]

section Preorder

variable [Preorder β] [OrderTopology (α ×ₗ β)]

/-- If a lexicographic product `α ×ₗ β` is separable for its order topology, and `β` has a nonempty
open interval, then `α` is countable: the open intervals `((x, a), (x, b))` are pairwise
disjoint. -/
theorem countable_of_separableSpace [SeparableSpace (α ×ₗ β)] {a b : β} (h : (Ioo a b).Nonempty) :
    Countable α := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun x : α ↦ Ioo (toLex (x, a)) (toLex (x, b))) (fun x y hxy ↦ ?_)
    (fun _ ↦ isOpen_Ioo' _ _) fun x ↦ Ioo_toLex_toLex x a b ▸ h.image _
  refine disjoint_left.2 fun p hp hq ↦ hxy ?_
  simp only [Ioo_toLex_toLex] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hq
  exact (congrArg (fun p ↦ (ofLex p).1) h).symm

/-- For every `x : α`, the map `b ↦ (x, b)` from `β` onto a vertical fibre of the lexicographic
product `α ×ₗ β` is a topological embedding for the order topologies. -/
theorem isEmbedding_toLex_mk [TopologicalSpace β] [OrderTopology β] (x : α) :
    IsEmbedding fun b : β ↦ toLex (x, b) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 ?_) ?_⟩, fun _ _ h ↦ by simpa using h⟩
  · rw [OrderTopology.topology_eq_generate_intervals (X := α ×ₗ β), continuous_generateFrom_iff]
    rintro _ ⟨p, rfl | rfl⟩ <;> obtain ⟨⟨y, c⟩, rfl⟩ := toLex.surjective p
    · convert (isOpen_const (X := β) (p := y < x)).union
        ((isOpen_const (p := y = x)).inter (isOpen_Ioi' c)) using 1
      ext; simp [toLex_lt_toLex]
    · convert (isOpen_const (X := β) (p := x < y)).union
        ((isOpen_const (p := x = y)).inter (isOpen_Iio' c)) using 1
      ext; simp [toLex_lt_toLex]
  · rw [OrderTopology.topology_eq_generate_intervals (X := β)]
    refine le_generateFrom ?_
    rintro _ ⟨c, rfl | rfl⟩
    · exact ⟨_, isOpen_Ioi' (toLex (x, c)), by ext; simp [toLex_lt_toLex]⟩
    · exact ⟨_, isOpen_Iio' (toLex (x, c)), by ext; simp [toLex_lt_toLex]⟩

/-- If a set is dense in `β`, then the pairs with second coordinate in that set are dense in the
lexicographic product `α ×ₗ β`. -/
theorem _root_.Dense.setOfPred_snd_ofLex_mem [TopologicalSpace β] [OrderTopology β] {D : Set β}
    (hD : Dense D) : Dense {p : α ×ₗ β | (ofLex p).2 ∈ D} := by
  refine dense_iff_inter_open.2 fun U hU ⟨p, hp⟩ ↦ ?_
  obtain ⟨b, hb, hbD⟩ := hD.inter_open_nonempty _
    (hU.preimage (isEmbedding_toLex_mk (ofLex p).1).continuous) ⟨(ofLex p).2, hp⟩
  exact ⟨_, hb, hbD⟩

end Preorder

/-- If `α` is nonempty and the linear order `β` has a nonempty open interval, then the lexicographic
product `α ×ₗ β` is separable for its order topology exactly when `α` is countable and `β` is
separable. -/
theorem separableSpace_iff [LinearOrder β] [OrderTopology (α ×ₗ β)] [TopologicalSpace β]
    [OrderTopology β] [Nonempty α] {a b : β} (h : (Ioo a b).Nonempty) :
    SeparableSpace (α ×ₗ β) ↔ Countable α ∧ SeparableSpace β := by
  refine ⟨fun _ ↦ ⟨countable_of_separableSpace h, ?_⟩, fun ⟨_, _⟩ ↦ ?_⟩
  · obtain ⟨D, hDc, hD⟩ := exists_countable_dense (α ×ₗ β)
    obtain ⟨x⟩ := ‹Nonempty α›
    -- The fibre over `x` is open away from the extrema of `β`, which are added to the dense set.
    refine ⟨(fun p ↦ (ofLex p).2) '' D ∪ ({b | IsMin b} ∪ {b | IsMax b}), (hDc.image _).union
      (.union (Subsingleton.countable fun _ hb _ hc ↦ ?_)
        (Subsingleton.countable fun _ hb _ hc ↦ ?_)), dense_iff_inter_open.2 fun U hU ⟨e, he⟩ ↦ ?_⟩
    · exact (hb.isBot _).antisymm (hc.isBot _)
    · exact (hc.isTop _).antisymm (hb.isTop _)
    by_cases hmin : IsMin e
    · exact ⟨e, he, .inr (.inl hmin)⟩
    by_cases hmax : IsMax e
    · exact ⟨e, he, .inr (.inr hmax)⟩
    obtain ⟨c, hc⟩ := not_isMin_iff.1 hmin
    obtain ⟨d, hd⟩ := not_isMax_iff.1 hmax
    obtain ⟨W, hW, rfl⟩ := (isEmbedding_toLex_mk x).isOpen_iff.1 hU
    obtain ⟨p, ⟨hpW, hp⟩, hpD⟩ := hD.inter_open_nonempty _
      (hW.inter (isOpen_Ioo' (toLex (x, c)) (toLex (x, d))))
      ⟨toLex (x, e), he, Ioo_toLex_toLex x c d ▸ mem_image_of_mem _ ⟨hc, hd⟩⟩
    obtain ⟨f, -, rfl⟩ := Ioo_toLex_toLex x c d ▸ hp
    exact ⟨f, hpW, .inl ⟨_, hpD, by simp only [ofLex_toLex]⟩⟩
  · obtain ⟨D, hDc, hD⟩ := exists_countable_dense β
    refine ⟨_, ?_, hD.setOfPred_snd_ofLex_mem⟩
    refine ((countable_univ (α := α)).prod hDc).image toLex |>.mono ?_
    exact fun p hp ↦ ⟨ofLex p, ⟨mem_univ _, hp⟩, toLex_ofLex p⟩

end Prod.Lex

end
