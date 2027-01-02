/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Order.Basic
import TauCeti.Order.Prod
import TauCeti.Topology.Order.Inseparable

/-!
# Separability of lexicographic products

In the order topology of a lexicographic product `α ×ₗ β`, the vertical open intervals
`((x, a), (x, b))`, one for each `x : α`, are pairwise disjoint. If `β` has a nonempty open interval
`(a, b)`, they are nonempty, so a separable lexicographic product has a countable first factor.

Conversely, a countable `α` and a separable `β` have a separable lexicographic product
(`Prod.Lex.instSeparableSpace`), and for a nonempty `α` and a linear order `β`, or more generally a
preorder `β` directed in both directions, a separable product has a separable second factor
(`Prod.Lex.separableSpace_right`). So if moreover `β` has a nonempty open interval, the product is
separable exactly when `α` is countable and `β` is separable (`Prod.Lex.separableSpace_iff`). In
particular the lexicographically ordered unit square is not separable.

The nonempty open interval in `β` matters: `ℝ ×ₗ Bool` is separable, although `ℝ` is uncountable
(see Mathlib's `Counterexamples.SeparableNotSecondCountable`).

The results on the separability of `β` compare it with the vertical fibres of the product:
`Prod.Lex.isEmbedding_toLex_mk` says that `b ↦ (x, b)` is a topological embedding of `β` for the
order topologies.
-/

public section

open Set Topology TopologicalSpace

namespace Prod.Lex

variable {α β : Type*} [Preorder α] [Preorder β] [TopologicalSpace (α ×ₗ β)]
  [OrderTopology (α ×ₗ β)]

/-- If a lexicographic product `α ×ₗ β` is separable for its order topology, and `β` has a nonempty
open interval, then `α` is countable: the open intervals `((x, a), (x, b))` are pairwise
disjoint. -/
theorem countable_of_separableSpace [SeparableSpace (α ×ₗ β)] {a b : β} (h : (Ioo a b).Nonempty) :
    Countable α := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun x : α ↦ Ioo (toLex (x, a)) (toLex (x, b))) (fun x y hxy ↦ ?_)
    (fun _ ↦ isOpen_Ioo' _ _) fun x ↦ Ioo_toLex_toLex x a b ▸ h.image _
  simp only [Function.onFun, Ioo_toLex_toLex]
  exact disjoint_image_image fun _ _ _ _ h ↦ hxy (Prod.mk.inj (toLex_inj.1 h)).1

/-- For every `x : α`, the map `b ↦ (x, b)` from `β` onto a vertical fibre of the lexicographic
product `α ×ₗ β` is a topological embedding for the order topologies. -/
theorem isEmbedding_toLex_mk [TopologicalSpace β] [OrderTopology β] (x : α) :
    IsEmbedding fun b : β ↦ toLex (x, b) := by
  refine ⟨⟨OrderTopology.topology_eq_generate_intervals.trans
    (induced_topology_eq_preorder (by simp [toLex_lt_toLex]) ?_ ?_).symm⟩,
    fun _ _ h ↦ by simpa using h⟩ <;> intro a p c hp hc <;>
    obtain ⟨⟨y, d⟩, rfl⟩ := toLex.surjective p <;>
    simp only [toLex_lt_toLex, toLex_le_toLex] at hp hc ⊢ <;> grind

/-- If a set is dense in `β`, then the pairs with second coordinate in that set are dense in the
lexicographic product `α ×ₗ β`. -/
theorem _root_.Dense.setOfPred_snd_ofLex_mem [TopologicalSpace β] [OrderTopology β] {D : Set β}
    (hD : Dense D) : Dense {p : α ×ₗ β | (ofLex p).2 ∈ D} := fun p ↦ by
  have h : MapsTo (fun b ↦ toLex ((ofLex p).1, b)) D {p : α ×ₗ β | (ofLex p).2 ∈ D} :=
    fun b hb ↦ by simpa using hb
  simpa using h.closure (isEmbedding_toLex_mk (ofLex p).1).continuous (hD (ofLex p).2)

/-- If `α` is countable and `β` is separable, then the lexicographic product `α ×ₗ β` is separable
for its order topology. -/
instance instSeparableSpace [TopologicalSpace β] [OrderTopology β] [Countable α]
    [SeparableSpace β] : SeparableSpace (α ×ₗ β) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense β
  refine ⟨_, ?_, hD.setOfPred_snd_ofLex_mem⟩
  simpa [preimage] using ((countable_univ (α := α)).prod hDc).preimage ofLex.injective

variable [IsDirectedOrder β] [IsCodirectedOrder β]

/-- If a set is dense in the lexicographic product `α ×ₗ β`, then the second coordinates of its
elements, together with the least and the greatest elements of `β`, are dense in `β`. The extrema
have to be added because a vertical fibre of the product is open only away from them. -/
theorem _root_.Dense.image_snd_ofLex_union [Nonempty α] [TopologicalSpace β] [OrderTopology β]
    {D : Set (α ×ₗ β)} (hD : Dense D) :
    Dense ((fun p ↦ (ofLex p).2) '' D ∪ ({b | IsBot b} ∪ {b | IsTop b})) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  refine dense_iff_inter_open.2 fun U hU ⟨e, he⟩ ↦ ?_
  obtain hbot | ⟨c, hc⟩ := isBot_or_exists_lt e
  · exact ⟨e, he, .inr (.inl hbot)⟩
  obtain htop | ⟨d, hd⟩ := isTop_or_exists_gt e
  · exact ⟨e, he, .inr (.inr htop)⟩
  obtain ⟨W, hW, rfl⟩ := (isEmbedding_toLex_mk x).isOpen_iff.1 hU
  obtain ⟨p, ⟨hpW, hp⟩, hpD⟩ := hD.inter_open_nonempty _
    (hW.inter (isOpen_Ioo' (toLex (x, c)) (toLex (x, d))))
    ⟨toLex (x, e), he, Ioo_toLex_toLex x c d ▸ mem_image_of_mem _ ⟨hc, hd⟩⟩
  obtain ⟨f, -, rfl⟩ := Ioo_toLex_toLex x c d ▸ hp
  exact ⟨f, hpW, .inl ⟨_, hpD, by simp only [ofLex_toLex]⟩⟩

variable (α) in
/-- If `α` is nonempty, `β` is directed in both directions (for example, a linear order), and the
lexicographic product `α ×ₗ β` is separable for its order topology, then `β` is separable. -/
theorem separableSpace_right [Nonempty α] [TopologicalSpace β] [OrderTopology β]
    [SeparableSpace (α ×ₗ β)] : SeparableSpace β := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense (α ×ₗ β)
  refine hD.image_snd_ofLex_union.isSeparable_iff.1 <|
    (hDc.image _).isSeparable.union (.union ?_ ?_)
  · obtain h | ⟨b, hb⟩ := {b : β | IsBot b}.eq_empty_or_nonempty
    · exact h ▸ countable_empty.isSeparable
    · exact ⟨{b}, countable_singleton b, fun c hc ↦
        (AntisymmRel.inseparable ⟨hb c, hc b⟩).specializes.mem_closure⟩
  · obtain h | ⟨b, hb⟩ := {b : β | IsTop b}.eq_empty_or_nonempty
    · exact h ▸ countable_empty.isSeparable
    · exact ⟨{b}, countable_singleton b, fun c hc ↦
        (AntisymmRel.inseparable ⟨hc b, hb c⟩).specializes.mem_closure⟩

/-- If `α` is nonempty, `β` is directed in both directions (for example, a linear order), and `β`
has a nonempty open interval, then the lexicographic product `α ×ₗ β` is separable for its order
topology exactly when `α` is countable and `β` is separable. -/
theorem separableSpace_iff [Nonempty α] [TopologicalSpace β] [OrderTopology β] {a b : β}
    (h : (Ioo a b).Nonempty) : SeparableSpace (α ×ₗ β) ↔ Countable α ∧ SeparableSpace β :=
  ⟨fun _ ↦ ⟨countable_of_separableSpace h, separableSpace_right α⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

end Prod.Lex

end
