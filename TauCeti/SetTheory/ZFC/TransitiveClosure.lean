/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Cardinal
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# The transitive closure of a set

The *transitive closure* `ZFSet.transitiveClosure x` of a set `x` is the least transitive set that
includes `x`: its members are the members of `x`, the members of members of `x`, and so on. It is
defined by recursion on membership, as `x` together with the transitive closures of the members of
`x` (`ZFSet.transitiveClosure_eq_union_iUnion`).

The transitive closure measures the size of the sets on which `x` is built: it is the domain of the
membership relation that `x` sees hereditarily. Its cardinality is what the sets `H_κ` of sets of
hereditary cardinality below `κ` bound, and its rank is the rank of `x`. The ranks of the members
of the transitive closure are exactly the ordinals below the rank of `x`
(`ZFSet.image_rank_transitiveClosure`), so the transitive closure has at least as many members as
the rank of `x` has predecessors (`ZFSet.card_rank_le_card_transitiveClosure`).

## Main declarations

* `ZFSet.transitiveClosure`: the transitive closure of a set.
* `ZFSet.transitiveClosure_eq_union_iUnion`, `ZFSet.mem_transitiveClosure`: the recursive equation
  `transitiveClosure x = x ∪ ⋃ y ∈ x, transitiveClosure y`.
* `ZFSet.subset_transitiveClosure`, `ZFSet.isTransitive_transitiveClosure`,
  `ZFSet.transitiveClosure_subset`: the transitive closure of `x` is the least transitive set
  including `x`.
* `ZFSet.transitiveClosure_eq_self_iff`: a set is its own transitive closure exactly when it is
  transitive.
* `ZFSet.transitiveClosure_mono`, `ZFSet.transitiveClosure_union`,
  `ZFSet.transitiveClosure_singleton`, `ZFSet.transitiveClosure_insert`,
  `ZFSet.transitiveClosure_sUnion_subset`, `ZFSet.transitiveClosure_powerset`: monotonicity and the
  interaction with unions, singletons, `insert`, `⋃₀` and power sets.
* `ZFSet.notMem_transitiveClosure_self`: no set is a member of its own transitive closure.
* `ZFSet.rank_transitiveClosure`: the transitive closure of `x` has the rank of `x`.
* `ZFSet.image_rank_transitiveClosure`, `ZFSet.card_rank_le_card_transitiveClosure`: the ranks of
  the members of the transitive closure of `x` are the ordinals below the rank of `x`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6 (the
  transitive closure and the rank).
-/

public section

universe u

open Cardinal Order

namespace ZFSet

variable {x y : ZFSet.{u}}

/-- The *transitive closure* of a set `x`: the least transitive set that includes `x`
(`ZFSet.subset_transitiveClosure`, `ZFSet.isTransitive_transitiveClosure`,
`ZFSet.transitiveClosure_subset`). It is defined by recursion on membership as the union of `x`
with the transitive closures of the members of `x`. -/
noncomputable def transitiveClosure : ZFSet.{u} → ZFSet.{u} :=
  mem_wf.fix fun x ih ↦ x ∪ ⋃ y : x, ih y.val y.property

/-- The recursive equation of the transitive closure: the transitive closure of `x` is `x`
together with the transitive closures of the members of `x`. -/
theorem transitiveClosure_eq_union_iUnion (x : ZFSet.{u}) :
    transitiveClosure x = x ∪ ⋃ y : x, transitiveClosure y.val := by
  rw [transitiveClosure, WellFounded.fix_eq]

/-- A set lies in the transitive closure of `x` exactly when it is a member of `x` or lies in the
transitive closure of a member of `x`. -/
theorem mem_transitiveClosure :
    y ∈ transitiveClosure x ↔ y ∈ x ∨ ∃ z ∈ x, y ∈ transitiveClosure z := by
  rw [transitiveClosure_eq_union_iUnion]
  simp

/-- Every set is included in its transitive closure. -/
theorem subset_transitiveClosure (x : ZFSet.{u}) : x ⊆ transitiveClosure x :=
  fun _ hy ↦ mem_transitiveClosure.2 (.inl hy)

/-- The transitive closure of a member of `x` is included in the transitive closure of `x`. -/
theorem transitiveClosure_subset_transitiveClosure_of_mem (h : y ∈ x) :
    transitiveClosure y ⊆ transitiveClosure x :=
  fun _ hz ↦ mem_transitiveClosure.2 (.inr ⟨y, h, hz⟩)

/-- The transitive closure of a set is transitive. -/
theorem isTransitive_transitiveClosure (x : ZFSet.{u}) : (transitiveClosure x).IsTransitive := by
  induction x using inductionOn with | _ x ih
  intro y hy z hz
  rcases mem_transitiveClosure.1 hy with hy | ⟨w, hw, hy⟩
  · exact transitiveClosure_subset_transitiveClosure_of_mem hy (subset_transitiveClosure y hz)
  · exact transitiveClosure_subset_transitiveClosure_of_mem hw (ih w hw y hy hz)

/-- The transitive closure of `x` is included in every transitive set that includes `x`. -/
theorem transitiveClosure_subset (hy : y.IsTransitive) (h : x ⊆ y) : transitiveClosure x ⊆ y := by
  induction x using inductionOn with | _ x ih
  intro z hz
  rcases mem_transitiveClosure.1 hz with hz | ⟨w, hw, hz⟩
  · exact h hz
  · exact ih w hw (hy.subset_of_mem (h hw)) hz

/-- The transitive closure of `x` is included in a transitive set exactly when `x` is. -/
theorem transitiveClosure_subset_iff (hy : y.IsTransitive) : transitiveClosure x ⊆ y ↔ x ⊆ y :=
  ⟨(subset_transitiveClosure x).trans, transitiveClosure_subset hy⟩

/-- A transitive set is its own transitive closure. -/
theorem IsTransitive.transitiveClosure_eq (hx : x.IsTransitive) : transitiveClosure x = x :=
  (transitiveClosure_subset hx subset_rfl).antisymm (subset_transitiveClosure x)

/-- A set is its own transitive closure exactly when it is transitive. -/
theorem transitiveClosure_eq_self_iff : transitiveClosure x = x ↔ x.IsTransitive :=
  ⟨fun h ↦ h ▸ isTransitive_transitiveClosure x, IsTransitive.transitiveClosure_eq⟩

/-- The transitive closure is monotone. -/
@[gcongr]
theorem transitiveClosure_mono (h : x ⊆ y) : transitiveClosure x ⊆ transitiveClosure y :=
  transitiveClosure_subset (isTransitive_transitiveClosure y) (h.trans (subset_transitiveClosure y))

/-- The transitive closure is idempotent. -/
@[simp]
theorem transitiveClosure_transitiveClosure (x : ZFSet.{u}) :
    transitiveClosure (transitiveClosure x) = transitiveClosure x :=
  (isTransitive_transitiveClosure x).transitiveClosure_eq

/-- The transitive closure of the empty set is empty. -/
@[simp]
theorem transitiveClosure_empty : transitiveClosure (∅ : ZFSet.{u}) = ∅ :=
  isTransitive_empty.transitiveClosure_eq

/-- The transitive closure of an ordinal is the ordinal itself. -/
@[simp]
theorem transitiveClosure_toZFSet (o : Ordinal.{u}) : transitiveClosure o.toZFSet = o.toZFSet :=
  (isOrdinal_toZFSet o).isTransitive.transitiveClosure_eq

/-- The transitive closure of a binary union is the union of the transitive closures. -/
@[simp]
theorem transitiveClosure_union (x y : ZFSet.{u}) :
    transitiveClosure (x ∪ y) = transitiveClosure x ∪ transitiveClosure y := by
  refine (transitiveClosure_subset ((isTransitive_transitiveClosure x).union
    (isTransitive_transitiveClosure y)) ?_).antisymm ?_
  · intro z
    simp only [mem_union]
    exact Or.imp (subset_transitiveClosure x ·) (subset_transitiveClosure y ·)
  · intro z
    simp only [mem_union]
    exact Or.rec (transitiveClosure_mono (fun _ ↦ mem_union.2 ∘ .inl) ·)
      (transitiveClosure_mono (fun _ ↦ mem_union.2 ∘ .inr) ·)

/-- The transitive closure of `{y}` consists of `y` and the transitive closure of `y`. -/
@[simp]
theorem transitiveClosure_singleton (y : ZFSet.{u}) :
    transitiveClosure {y} = insert y (transitiveClosure y) := by
  refine (transitiveClosure_subset ?_ ?_).antisymm ?_
  · intro z hz w hw
    rcases mem_insert_iff.1 hz with rfl | hz
    · exact mem_insert_of_mem _ (subset_transitiveClosure z hw)
    · exact mem_insert_of_mem _ (isTransitive_transitiveClosure y z hz hw)
  · intro z hz
    rw [mem_singleton.1 hz]
    exact mem_insert _ _
  · intro z hz
    rcases mem_insert_iff.1 hz with rfl | hz
    · exact subset_transitiveClosure _ (mem_singleton.2 rfl)
    · exact transitiveClosure_subset_transitiveClosure_of_mem (mem_singleton.2 rfl) hz

/-- The transitive closure of `insert y x` consists of `y`, the transitive closure of `y` and the
transitive closure of `x`. -/
@[simp]
theorem transitiveClosure_insert (y x : ZFSet.{u}) :
    transitiveClosure (insert y x) = insert y (transitiveClosure y ∪ transitiveClosure x) := by
  rw [insert_eq, transitiveClosure_union, transitiveClosure_singleton]
  ext
  simp [or_assoc]

/-- The transitive closure of the union of a set is included in the transitive closure of the
set. -/
theorem transitiveClosure_sUnion_subset (x : ZFSet.{u}) :
    transitiveClosure (⋃₀ x) ⊆ transitiveClosure x := by
  refine transitiveClosure_subset (isTransitive_transitiveClosure x) fun z hz ↦ ?_
  obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
  exact isTransitive_transitiveClosure x y (subset_transitiveClosure x hy) hzy

/-- The transitive closure of the power set of `x` consists of the power set of `x` and the
transitive closure of `x`. -/
@[simp]
theorem transitiveClosure_powerset (x : ZFSet.{u}) :
    transitiveClosure (powerset x) = powerset x ∪ transitiveClosure x := by
  refine (transitiveClosure_subset ?_ fun _ hz ↦ mem_union.2 (.inl hz)).antisymm ?_
  · intro y hy z hz
    rcases mem_union.1 hy with hy | hy
    · exact mem_union.2 (.inr (subset_transitiveClosure x (mem_powerset.1 hy hz)))
    · exact mem_union.2 (.inr (isTransitive_transitiveClosure x y hy hz))
  · intro z hz
    rcases mem_union.1 hz with hz | hz
    · exact subset_transitiveClosure (powerset x) hz
    · refine transitiveClosure_subset (isTransitive_transitiveClosure (powerset x)) ?_ hz
      intro w hw
      exact isTransitive_transitiveClosure (powerset x) {w}
        (subset_transitiveClosure (powerset x)
          (mem_powerset.2 fun t ht ↦ (mem_singleton.1 ht).symm ▸ hw))
        (mem_singleton.2 rfl)

/-! ### Rank -/

/-- The transitive closure of `x` is included in the level of the cumulative hierarchy indexed by
the rank of `x`. -/
theorem transitiveClosure_subset_vonNeumann_rank (x : ZFSet.{u}) :
    transitiveClosure x ⊆ V_ (rank x) :=
  transitiveClosure_subset (isTransitive_vonNeumann _) (subset_vonNeumann_self x)

/-- Every member of the transitive closure of `x` has rank smaller than `x`. -/
theorem rank_lt_of_mem_transitiveClosure (h : y ∈ transitiveClosure x) : rank y < rank x :=
  mem_vonNeumann.1 (transitiveClosure_subset_vonNeumann_rank x h)

/-- No set is a member of its own transitive closure: the transitive closure of `x` includes `x`
but never contains `x`. -/
theorem notMem_transitiveClosure_self (x : ZFSet.{u}) : x ∉ transitiveClosure x :=
  fun h ↦ (rank_lt_of_mem_transitiveClosure h).false

/-- The transitive closure of a set has the same rank as the set. -/
@[simp]
theorem rank_transitiveClosure (x : ZFSet.{u}) : rank (transitiveClosure x) = rank x :=
  (subset_vonNeumann.1 (transitiveClosure_subset_vonNeumann_rank x)).antisymm
    (rank_mono (subset_transitiveClosure x))

/-- The ranks of the members of the transitive closure of `x` are exactly the ordinals smaller
than the rank of `x`. -/
theorem image_rank_transitiveClosure (x : ZFSet.{u}) :
    rank '' (transitiveClosure x : Set ZFSet.{u}) = Set.Iio (rank x) := by
  refine Set.Subset.antisymm ?_ fun o ho ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact rank_lt_of_mem_transitiveClosure hy
  induction x using inductionOn generalizing o with | _ x ih
  obtain ⟨y, hy, hoy⟩ := lt_rank_iff.1 ho
  rcases hoy.eq_or_lt with rfl | hlt
  · exact ⟨y, subset_transitiveClosure x hy, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := ih y hy _ hlt
    exact ⟨z, transitiveClosure_subset_transitiveClosure_of_mem hy hz, rfl⟩

/-- The transitive closure of `x` has at least as many members as there are ordinals below the
rank of `x`. -/
theorem card_rank_le_card_transitiveClosure (x : ZFSet.{u}) :
    (rank x).card ≤ card (transitiveClosure x) := by
  rw [← lift_le.{u + 1}, ← cardinalMk_coe_sort, ← Ordinal.cardinalMk_Iio,
    ← image_rank_transitiveClosure]
  exact mk_image_le

/-- A set has at most as many members as its transitive closure. -/
theorem card_le_card_transitiveClosure (x : ZFSet.{u}) : card x ≤ card (transitiveClosure x) :=
  card_mono (subset_transitiveClosure x)

end ZFSet
