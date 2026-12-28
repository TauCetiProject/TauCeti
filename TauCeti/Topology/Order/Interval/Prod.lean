/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Finite covers of a rectangle by half-open and by closed rectangles

In a product of two densely ordered linear orders, finitely many nondegenerate half-open
rectangles `[x i, x' i) × [y i, y' i)` have union `[a, a') × [b, b')` if and only if the closed
rectangles with the same sides have union `[a, a'] × [b, b']`
(`Set.iUnion_Ico_prod_Ico_eq_iff`). The half-open rectangles need not be disjoint.

Both implications fail for infinite families, already for intervals of real numbers. The intervals
`[1 - 1 / n, 1 - 1 / (n + 1))` with `n ≥ 1` have union `[0, 1)`, but the closed ones do not contain
`1`. The closed intervals `[-1, 0]` and `[1 / (n + 1), 1 / n]` with `n ≥ 1` have union `[-1, 1]`,
but the half-open ones do not contain `0`.
-/

public section

open Filter Topology

namespace Set

variable {ι α β : Type*} [Finite ι] [LinearOrder α] [DenselyOrdered α]
  [LinearOrder β] [DenselyOrdered β]

/-- Slightly to the right of `u` there is a point that has passed none of the finitely many
points `x i` to the right of `u`. -/
private theorem exists_mem_Ioo_forall_lt {u a : α} (h : u < a) (x : ι → α) :
    ∃ t ∈ Ioo u a, ∀ i, u < x i → t < x i := by
  let := Preorder.topology α
  have : OrderTopology α := ⟨rfl⟩
  have := nhdsGT_neBot_of_exists_gt ⟨a, h⟩
  have hx : ∀ᶠ t in 𝓝[>] u, ∀ i, u < x i → t < x i := eventually_all.2 fun i => by
    by_cases hi : u < x i
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hi)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ hi' => absurd hi' hi
  have hu : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u a := Ioo_mem_nhdsGT h
  exact (hu.and hx).exists

/-- Finitely many half-open rectangles have the half-open rectangle `[a, a') × [b, b')` as their
union if and only if the closed rectangles with the same sides have the closed rectangle
`[a, a'] × [b, b']` as their union, provided that no side has equal endpoints. -/
theorem iUnion_Ico_prod_Ico_eq_iff {x x' : ι → α} {y y' : ι → β} {a a' : α} {b b' : β}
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
      obtain ⟨s, hs, hsx⟩ := exists_mem_Ioo_forall_lt hu.2 x
      obtain ⟨t, ht, hty⟩ := exists_mem_Ioo_forall_lt hv.2 y
      have hst : (s, t) ∈ Icc a a' ×ˢ Icc b b' :=
        ⟨⟨hu.1.trans hs.1.le, hs.2.le⟩, hv.1.trans ht.1.le, ht.2.le⟩
      rw [← h, mem_iUnion] at hst
      obtain ⟨i, hi, hi'⟩ := hst
      exact mem_iUnion.2 ⟨i, ⟨not_lt.1 fun hlt => (hsx i hlt).not_ge hi.1, hs.1.trans_le hi.2⟩,
        not_lt.1 fun hlt => (hty i hlt).not_ge hi'.1, ht.1.trans_le hi'.2⟩

end Set
