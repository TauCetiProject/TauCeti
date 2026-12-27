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

For a nontrivial densely ordered `β` this is the only obstruction beyond the separability of `β`:
the product is separable exactly when `α` is countable and `β` is separable
(`Prod.Lex.separableSpace_iff`). In particular the lexicographically ordered unit square is not
separable.

Density of the order of `β` matters: `ℝ ×ₗ Bool` is separable, although `ℝ` is uncountable (see
Mathlib's `Counterexamples.SeparableNotSecondCountable`).
-/

public section

open Set Topology TopologicalSpace

namespace Prod.Lex

variable {α β : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace (α ×ₗ β)]
  [OrderTopology (α ×ₗ β)]

/-- If a lexicographic product `α ×ₗ β` is separable for its order topology, and `β` has a nonempty
open interval, then `α` is countable: the open intervals `((x, a), (x, b))` are pairwise
disjoint. -/
theorem countable_of_separableSpace [SeparableSpace (α ×ₗ β)] {a b : β} (h : (Ioo a b).Nonempty) :
    Countable α := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun x : α ↦ Ioo (toLex (x, a)) (toLex (x, b))) (fun x y hxy ↦ ?_) (fun _ ↦ isOpen_Ioo)
    fun x ↦ Ioo_toLex_toLex x a b ▸ h.image _
  refine disjoint_left.2 fun p hp hq ↦ hxy ?_
  simp only [Ioo_toLex_toLex] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hq
  exact (congrArg (fun p ↦ (ofLex p).1) h).symm

/-- If a set is dense in `β`, and `β` is nontrivial and densely ordered, then the pairs with second
coordinate in that set are dense in the lexicographic product `α ×ₗ β`. -/
theorem _root_.Dense.setOfPred_snd_ofLex_mem [TopologicalSpace β] [OrderTopology β] [Nontrivial β]
    [DenselyOrdered β] {D : Set β} (hD : Dense D) : Dense {p : α ×ₗ β | (ofLex p).2 ∈ D} := by
  refine dense_iff_inter_open.2 fun U hU ⟨p, hp⟩ ↦ ?_
  obtain ⟨⟨x, b⟩, rfl⟩ := toLex.surjective p
  -- `U` contains a vertical interval with one end at `(x, b)`, on a side where `β` has room.
  suffices ∃ c d, c < d ∧ Ioo (toLex (x, c)) (toLex (x, d)) ⊆ U by
    obtain ⟨c, d, hcd, hsub⟩ := this
    obtain ⟨e, heD, he⟩ := hD.exists_between hcd
    exact ⟨toLex (x, e), hsub (Ioo_toLex_toLex x c d ▸ mem_image_of_mem _ he), heD⟩
  obtain ⟨c, hc⟩ := exists_ne b
  rcases hc.lt_or_gt with hcb | hbc
  · obtain ⟨l, ⟨hcl, hlb⟩, hsub⟩ := exists_Ioc_subset_of_mem_nhds' (hU.mem_nhds hp)
      (toLex_lt_toLex.2 (.inr ⟨rfl, hcb⟩) : toLex (x, c) < toLex (x, b))
    obtain ⟨⟨y, l⟩, rfl⟩ := toLex.surjective l
    obtain rfl : y = x := le_antisymm (monotone_fst _ _ hlb.le) (monotone_fst _ _ hcl)
    exact ⟨l, b, by simpa [toLex_lt_toLex] using hlb, Ioo_subset_Ioc_self.trans hsub⟩
  · obtain ⟨u, ⟨hbu, huc⟩, hsub⟩ := exists_Ico_subset_of_mem_nhds' (hU.mem_nhds hp)
      (toLex_lt_toLex.2 (.inr ⟨rfl, hbc⟩) : toLex (x, b) < toLex (x, c))
    obtain ⟨⟨y, u⟩, rfl⟩ := toLex.surjective u
    obtain rfl : y = x := le_antisymm (monotone_fst _ _ huc) (monotone_fst _ _ hbu.le)
    exact ⟨b, u, by simpa [toLex_lt_toLex] using hbu, Ioo_subset_Ico_self.trans hsub⟩

/-- For a nonempty linear order `α` and a nontrivial, densely ordered `β`, the lexicographic product
`α ×ₗ β` is separable for its order topology exactly when `α` is countable and `β` is separable. -/
theorem separableSpace_iff [TopologicalSpace β] [OrderTopology β] [Nonempty α] [Nontrivial β]
    [DenselyOrdered β] : SeparableSpace (α ×ₗ β) ↔ Countable α ∧ SeparableSpace β := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_lt β
    refine ⟨countable_of_separableSpace (nonempty_Ioo.2 hab), ?_⟩
    obtain ⟨D, hDc, hD⟩ := exists_countable_dense (α ×ₗ β)
    obtain ⟨x⟩ := ‹Nonempty α›
    refine ⟨(fun p ↦ (ofLex p).2) '' D, hDc.image _, dense_of_exists_between fun c d hcd ↦ ?_⟩
    obtain ⟨p, hp, hpD⟩ := hD.inter_open_nonempty _
      (isOpen_Ioo (a := toLex (x, c)) (b := toLex (x, d)))
      (Ioo_toLex_toLex x c d ▸ (nonempty_Ioo.2 hcd).image _)
    obtain ⟨e, he, rfl⟩ := Ioo_toLex_toLex x c d ▸ hp
    exact ⟨e, ⟨_, hpD, rfl⟩, he⟩
  · obtain ⟨D, hDc, hD⟩ := exists_countable_dense β
    refine ⟨_, ?_, hD.setOfPred_snd_ofLex_mem⟩
    refine ((countable_univ (α := α)).prod hDc).image toLex |>.mono ?_
    exact fun p hp ↦ ⟨ofLex p, ⟨mem_univ _, hp⟩, rfl⟩

end Prod.Lex

end
