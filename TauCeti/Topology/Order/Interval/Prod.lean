/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Data.Finset.Jumps

/-!
# Comparing half-open and closed rectangles

This file compares half-open rectangles with the closed rectangles that have the same sides, in a
product of two densely ordered linear orders.

Two half-open rectangles are disjoint if and only if the closed ones have disjoint interiors
(`Set.disjoint_interior_Icc_prod_Icc_iff`). Neither order may be a single point: there the
half-open intervals are empty, while a closed interval can be the whole space, which is open.

Finitely many nondegenerate half-open rectangles `[x i, x' i) × [y i, y' i)` have union
`[a, a') × [b, b')` if and only if the closed rectangles with the same sides have union
`[a, a'] × [b, b']` (`Set.iUnion_Ico_prod_Ico_eq_iff`). The half-open rectangles need not be
disjoint.

Both implications of this second comparison fail for infinite families, already for intervals of
real numbers. The intervals `[1 - 1 / n, 1 - 1 / (n + 1))` with `n ≥ 1` have union `[0, 1)`, but
the closed ones do not contain `1`. The closed intervals `[-1, 0]` and `[1 / (n + 1), 1 / n]` with
`n ≥ 1` have union `[-1, 1]`, but the half-open ones do not contain `0`.
-/

public section

namespace Set

variable {ι α β : Type*} [LinearOrder α] [DenselyOrdered α] [LinearOrder β] [DenselyOrdered β]

/-- In a densely ordered linear order with more than one point, the closed interval `[a, b]` has
empty interior if and only if `b ≤ a`. -/
theorem interior_Icc_eq_empty_iff [Nontrivial α] [TopologicalSpace α] [OrderTopology α]
    {a b : α} : interior (Icc a b) = ∅ ↔ b ≤ a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← not_lt, ← Ioo_eq_empty_iff, ← subset_empty_iff, ← h]
    exact interior_maximal Ioo_subset_Icc_self isOpen_Ioo
  · exact subset_empty_iff.1 ((interior_mono (Icc_subset_Icc_right h)).trans (by simp))

/-- Two closed rectangles have disjoint interiors if and only if the half-open rectangles with the
same sides are disjoint. -/
theorem disjoint_interior_Icc_prod_Icc_iff [Nontrivial α] [TopologicalSpace α] [OrderTopology α]
    [Nontrivial β] [TopologicalSpace β] [OrderTopology β] {a a' c c' : α} {b b' d d' : β} :
    Disjoint (interior (Icc a a' ×ˢ Icc b b')) (interior (Icc c c' ×ˢ Icc d d')) ↔
      Disjoint (Ico a a' ×ˢ Ico b b') (Ico c c' ×ˢ Ico d d') := by
  simp only [disjoint_iff_inter_eq_empty, ← interior_inter, prod_inter_prod, Icc_inter_Icc,
    Ico_inter_Ico, interior_prod_eq, prod_eq_empty_iff, interior_Icc_eq_empty_iff,
    Ico_eq_empty_iff, not_lt]

/-- Finitely many half-open rectangles have the half-open rectangle `[a, a') × [b, b')` as their
union if and only if the closed rectangles with the same sides have the closed rectangle
`[a, a'] × [b, b']` as their union, provided that no side has equal endpoints. -/
theorem iUnion_Ico_prod_Ico_eq_iff [Finite ι] {x x' : ι → α} {y y' : ι → β} {a a' : α} {b b' : β}
    (hx : ∀ i, x i ≠ x' i) (hy : ∀ i, y i ≠ y' i) (ha : a ≠ a') (hb : b ≠ b') :
    ⋃ i, Ico (x i) (x' i) ×ˢ Ico (y i) (y' i) = Ico a a' ×ˢ Ico b b' ↔
      ⋃ i, Icc (x i) (x' i) ×ˢ Icc (y i) (y' i) = Icc a a' ×ˢ Icc b b' := by
  constructor
  · intro h
    let := Preorder.topology α
    have : OrderTopology α := ⟨rfl⟩
    let := Preorder.topology β
    have : OrderTopology β := ⟨rfl⟩
    simpa only [closure_iUnion_of_finite, closure_prod_eq, closure_Ico (hx _),
      closure_Ico (hy _), closure_Ico ha, closure_Ico hb] using congrArg closure h
  · intro h
    refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hi := h ▸ subset_iUnion (fun i => Icc (x i) (x' i) ×ˢ Icc (y i) (y' i)) i
      have hxi := hu.1.trans hu.2.le
      have hyi := hv.1.trans hv.2.le
      rw [prod_subset_prod_iff' ((nonempty_Icc.2 hxi).prod (nonempty_Icc.2 hyi)),
        Icc_subset_Icc_iff hxi, Icc_subset_Icc_iff hyi] at hi
      exact ⟨Ico_subset_Ico hi.1.1 hi.1.2 hu, Ico_subset_Ico hi.2.1 hi.2.2 hv⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      -- A closed rectangle containing a point slightly above and to the right of `(u, v)`
      -- contains `(u, v)`, and `(u, v)` is on neither its right side nor its top side.
      obtain ⟨s, hus, hsa, hsx⟩ := (finite_range x).toFinset.exists_right_gap hu.2
      obtain ⟨t, hvt, htb, hty⟩ := (finite_range y).toFinset.exists_right_gap hv.2
      simp only [Finite.mem_toFinset, forall_mem_range] at hsx hty
      have hst : (s, t) ∈ Icc a a' ×ˢ Icc b b' :=
        ⟨⟨hu.1.trans hus.le, hsa.le⟩, hv.1.trans hvt.le, htb.le⟩
      rw [← h, mem_iUnion] at hst
      obtain ⟨i, hi, hi'⟩ := hst
      exact mem_iUnion.2 ⟨i, ⟨not_lt.1 fun hlt => (hsx i hlt).not_ge hi.1, hus.trans_le hi.2⟩,
        not_lt.1 fun hlt => (hty i hlt).not_ge hi'.1, hvt.trans_le hi'.2⟩

end Set
