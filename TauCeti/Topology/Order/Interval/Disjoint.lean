/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Order.PiLex
public import Mathlib.Topology.Order.OrderClosed

/-!
# Counting disjoint intervals

In a separable densely ordered space, a family of disjoint closed intervals of positive
length can be indexed only by a countable type. Requiring positive length rules out, for
instance, the family of all singleton intervals in the real line.

The order need not be dense if open intervals are used, provided that they are nonempty. In a
lexicographic rectangle, the vertical open intervals over the points of the first factor are
pairwise disjoint. So, if the rectangle is separable and the second factor has a nonempty open
interval, then the first factor is countable (`TauCeti.countable_of_separableSpace_piLex_fin_two`).
-/

public section

open Set Function TopologicalSpace

/-- Pairwise disjoint nondegenerate closed intervals in a separable densely ordered space
form a countable family. -/
theorem Pairwise.countable_of_disjoint_Icc {α ι : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] [SeparableSpace α]
    {a b : ι → α}
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hab : ∀ i, a i < b i) :
    Countable ι := by
  have ho : Pairwise (Disjoint on fun i ↦ Ioo (a i) (b i)) :=
    pairwise_disjoint_mono hd fun _ ↦ Ioo_subset_Icc_self
  exact ho.countable_of_isOpen_disjoint (fun _ ↦ isOpen_Ioi.inter isOpen_Iio)
    fun i ↦ nonempty_Ioo.mpr (hab i)

/-- Let `L 0` and `L 1` be linear orders. Consider on their product, here the space of dependent
functions on `Fin 2`, the lexicographic order and a topology for which this order is closed, for
instance the order topology. If this space is separable, and `L 1` has a nonempty open interval,
then `L 0` is countable.

The same argument for the order topology on `α ×ₗ β` is `Prod.Lex.countable_of_separableSpace` in
TauCeti pull request #73212. -/
theorem TauCeti.countable_of_separableSpace_piLex_fin_two {L : Fin 2 → Type*}
    [∀ i, LinearOrder (L i)] [TopologicalSpace (Πₗ i, L i)] [OrderClosedTopology (Πₗ i, L i)]
    [SeparableSpace (Πₗ i, L i)] {a b : L 1} (h : (Ioo a b).Nonempty) : Countable (L 0) := by
  obtain ⟨c, hac, hcb⟩ := h
  -- The open intervals from `(x, a)` to `(x, b)` contain `(x, c)`, and the first coordinate is
  -- constant on each of them.
  let f (x : L 0) : ∀ i, L i := Fin.cons x (Fin.cons c finZeroElim)
  let g (x : L 0) (y : L 1) : Πₗ i, L i := toLex (update (f x) 1 y)
  have hg {x : L 0} {z : Πₗ i, L i} (hz : z ∈ Ioo (g x a) (g x b)) : z 0 = x :=
    le_antisymm (Pi.apply_le_of_toLex (i := 0) hz.2.le (by simp))
      (Pi.apply_le_of_toLex (i := 0) hz.1.le (by simp))
  exact Pairwise.countable_of_isOpen_disjoint
    (fun x y hxy ↦ disjoint_left.2 fun z hx hy ↦ hxy ((hg hx).symm.trans (hg hy)))
    (fun _ ↦ isOpen_Ioo) fun x ↦ ⟨toLex (f x), Pi.toLex_update_lt_self_iff.2 hac,
      Pi.lt_toLex_update_self_iff.2 hcb⟩
