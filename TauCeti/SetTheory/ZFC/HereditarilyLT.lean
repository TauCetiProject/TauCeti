/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Basic
public import TauCeti.SetTheory.ZFC.Cardinal
public import TauCeti.SetTheory.ZFC.TransitiveClosure
public import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# The sets of hereditary cardinality below a cardinal

For a cardinal `κ`, the set `H_ κ = ZFSet.hereditarilyLT κ` consists of the sets whose transitive
closure has cardinality smaller than `κ`: the sets built, hereditarily, from fewer than `κ` sets.
Since the rank of a set has no more predecessors than its transitive closure has members, every
such set has rank smaller than `κ.ord`, so `H_ κ` is cut out of the level `V_ κ.ord` of the
cumulative hierarchy by separation.

These sets are the standard transitive models of the axioms of set theory without Power Set (for
uncountable regular `κ`), and the structures in which elementary substructure arguments take
place. This file proves their basic properties.

* `H_ κ` is transitive, closed under subsets and increasing in `κ`, and the ordinals in `H_ κ` are
  those below `κ.ord`.
* For a regular cardinal `κ`, a set lies in `H_ κ` exactly when it is included in `H_ κ` and has
  fewer than `κ` members. For a singular infinite cardinal this fails: there is a set included in
  `H_ κ` with fewer than `κ` members that does not lie in `H_ κ` (for instance, a set of fewer than
  `κ` ordinals that is cofinal in `κ.ord`).
* `H_ κ ⊆ V_ κ.ord`, with equality when `V_ κ.ord` has at most `κ` members, for instance when `κ`
  is a regular strong limit cardinal, that is, `ℵ₀` or an inaccessible cardinal. In particular
  `H_ ℵ₀ = V_ ω`: a set is hereditarily finite exactly when its transitive closure is finite. For
  infinite `κ` that is not a strong limit the inclusion is strict: for some `μ < κ` the power set
  of `μ.ord` lies in `V_ κ.ord` and not in `H_ κ`.
* Every subset of `μ.ord` for a cardinal `μ < κ` lies in `H_ κ`.

## Main declarations

* `ZFSet.hereditarilyLT`: the set `H_ κ` of the sets of hereditary cardinality below `κ`.
* `ZFSet.mem_hereditarilyLT`: `x ∈ H_ κ` exactly when the transitive closure of `x` has cardinality
  smaller than `κ`.
* `ZFSet.isTransitive_hereditarilyLT`, `ZFSet.mem_hereditarilyLT_of_subset`,
  `ZFSet.hereditarilyLT_mono`, `ZFSet.toZFSet_mem_hereditarilyLT_iff`: transitivity, closure under
  subsets, monotonicity and the ordinals of `H_ κ`.
* `ZFSet.sUnion_mem_hereditarilyLT`, `ZFSet.insert_mem_hereditarilyLT_iff`,
  `ZFSet.singleton_mem_hereditarilyLT_iff`, `ZFSet.pair_mem_hereditarilyLT_iff`,
  `ZFSet.mem_hereditarilyLT_of_subset_of_finite`,
  `ZFSet.prod_mem_hereditarilyLT`, `ZFSet.IsFunc.mem_hereditarilyLT`,
  `ZFSet.powerset_mem_hereditarilyLT_iff`: closure properties of
  `H_ κ`.
* `ZFSet.range_mem_hereditarilyLT`, `ZFSet.exists_mem_hereditarilyLT_forall_exists_mem`: range
  closure and collection in `H_ κ` for regular `κ`.
* `ZFSet.IsTransitive.mem_hereditarilyLT_iff`, `ZFSet.powerset_toZFSet_ord_mem_hereditarilyLT_iff`:
  a transitive set lies in `H_ κ` exactly when it has fewer than `κ` members; in particular the
  power set of `μ.ord` lies in `H_ κ` exactly when `2 ^ μ < κ`.
* `ZFSet.mem_hereditarilyLT_iff_of_isRegular`: the characterization of `H_ κ` for regular `κ`, and
  `ZFSet.exists_subset_hereditarilyLT_notMem_of_not_isRegular`: its failure for singular `κ`.
* `ZFSet.hereditarilyLT_subset_vonNeumann`, `ZFSet.hereditarilyLT_eq_vonNeumann`,
  `ZFSet.hereditarilyLT_aleph0`, `ZFSet.mem_vonNeumann_omega0_iff_finite_transitiveClosure`: the
  comparison with the cumulative hierarchy.
* `ZFSet.isStrongLimit_of_hereditarilyLT_eq_vonNeumann`: for infinite `κ`, `H_ κ = V_ κ.ord` only
  if `κ` is a strong limit.
* `ZFSet.mem_hereditarilyLT_of_subset_toZFSet_ord`: subsets of smaller cardinals lie in `H_ κ`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12 (the sets
  `H_κ`, there written `H(κ)`).
-/

public section

universe u

open Cardinal Order
open scoped Ordinal

namespace ZFSet

variable {κ μ : Cardinal.{u}} {x y : ZFSet.{u}}

/-- The set `H_ κ` of the sets of *hereditary cardinality below* `κ`: the sets whose transitive
closure has cardinality smaller than `κ` (`ZFSet.mem_hereditarilyLT`). Such a set has rank
smaller than `κ.ord`, so `H_ κ` is defined by separation from the level `V_ κ.ord` of the
cumulative hierarchy. -/
noncomputable def hereditarilyLT (κ : Cardinal.{u}) : ZFSet.{u} :=
  (V_ κ.ord).sep fun x ↦ card (transitiveClosure x) < κ

@[inherit_doc]
scoped notation "H_ " => hereditarilyLT

/-- A set lies in `H_ κ` exactly when its transitive closure has cardinality smaller than `κ`. -/
theorem mem_hereditarilyLT : x ∈ H_ κ ↔ card (transitiveClosure x) < κ := by
  rw [hereditarilyLT, mem_sep, mem_vonNeumann, lt_ord]
  exact and_iff_right_of_imp (card_rank_le_card_transitiveClosure x).trans_lt

/-- A member of `H_ κ` has fewer than `κ` members. -/
theorem card_lt_of_mem_hereditarilyLT (hx : x ∈ H_ κ) : card x < κ :=
  (card_le_card_transitiveClosure x).trans_lt (mem_hereditarilyLT.1 hx)

/-- The set `H_ κ` is transitive. -/
theorem isTransitive_hereditarilyLT (κ : Cardinal.{u}) : (H_ κ).IsTransitive := by
  intro x hx y hy
  rw [mem_hereditarilyLT] at hx ⊢
  exact (card_mono (transitiveClosure_subset_transitiveClosure_of_mem hy)).trans_lt hx

/-- The set `H_ κ` is closed under subsets. -/
theorem mem_hereditarilyLT_of_subset (h : x ⊆ y) (hy : y ∈ H_ κ) : x ∈ H_ κ :=
  mem_hereditarilyLT.2 ((card_mono (transitiveClosure_mono h)).trans_lt (mem_hereditarilyLT.1 hy))

/-- The sets `H_ κ` increase with `κ`. -/
@[gcongr]
theorem hereditarilyLT_mono (h : κ ≤ μ) : H_ κ ⊆ H_ μ :=
  fun _ hx ↦ mem_hereditarilyLT.2 ((mem_hereditarilyLT.1 hx).trans_le h)

/-- A transitive set lies in `H_ κ` exactly when it has fewer than `κ` members. -/
theorem IsTransitive.mem_hereditarilyLT_iff (hx : x.IsTransitive) : x ∈ H_ κ ↔ card x < κ := by
  rw [mem_hereditarilyLT, hx.transitiveClosure_eq]

/-- The von Neumann ordinal of `β` lies in `H_ κ` exactly when `β < κ.ord`. -/
@[simp]
theorem toZFSet_mem_hereditarilyLT_iff {β : Ordinal.{u}} : β.toZFSet ∈ H_ κ ↔ β < κ.ord := by
  rw [(isOrdinal_toZFSet β).isTransitive.mem_hereditarilyLT_iff, Ordinal.card_toZFSet, lt_ord]

/-- The power set of the von Neumann ordinal of `μ.ord` lies in `H_ κ` exactly when
`2 ^ μ < κ`. -/
theorem powerset_toZFSet_ord_mem_hereditarilyLT_iff :
    powerset μ.ord.toZFSet ∈ H_ κ ↔ 2 ^ μ < κ := by
  rw [(isOrdinal_toZFSet _).isTransitive.powerset.mem_hereditarilyLT_iff, card_powerset,
    Ordinal.card_toZFSet, card_ord]

/-- For a cardinal `μ < κ`, every subset of the von Neumann ordinal of `μ.ord` lies in `H_ κ`. -/
theorem mem_hereditarilyLT_of_subset_toZFSet_ord (h : μ < κ) (hy : y ⊆ μ.ord.toZFSet) :
    y ∈ H_ κ :=
  mem_hereditarilyLT_of_subset hy (toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 h))

/-! ### Closure properties -/

/-- For every cardinal `κ`, `H_ κ` is closed under unions `⋃₀`. -/
theorem sUnion_mem_hereditarilyLT (hx : x ∈ H_ κ) : ⋃₀ x ∈ H_ κ :=
  mem_hereditarilyLT.2 ((card_mono (transitiveClosure_sUnion_subset x)).trans_lt
    (mem_hereditarilyLT.1 hx))

/-- For an infinite cardinal `κ`, `H_ κ` is closed under `insert`. -/
theorem insert_mem_hereditarilyLT_iff (hκ : ℵ₀ ≤ κ) :
    insert x y ∈ H_ κ ↔ x ∈ H_ κ ∧ y ∈ H_ κ := by
  refine ⟨fun h ↦ ⟨(isTransitive_hereditarilyLT κ).mem_trans (mem_insert x y) h,
    mem_hereditarilyLT_of_subset (fun _ hz ↦ mem_insert_of_mem x hz) h⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  rw [mem_hereditarilyLT, transitiveClosure_insert]
  refine card_insert_le.trans_lt (add_lt_of_lt hκ ?_ (one_lt_aleph0.trans_le hκ))
  exact card_union_le.trans_lt
    (add_lt_of_lt hκ (mem_hereditarilyLT.1 hx) (mem_hereditarilyLT.1 hy))

/-- For an infinite cardinal `κ`, `H_ κ` is closed under singletons. -/
theorem singleton_mem_hereditarilyLT_iff (hκ : ℵ₀ ≤ κ) : {x} ∈ H_ κ ↔ x ∈ H_ κ := by
  have hempty : (∅ : ZFSet.{u}) ∈ H_ κ := by
    rw [mem_hereditarilyLT, transitiveClosure_empty, card_empty]
    exact aleph0_pos.trans_le hκ
  rw [← insert_empty_eq, insert_mem_hereditarilyLT_iff hκ, and_iff_left hempty]

/-- For an infinite cardinal `κ`, `H_ κ` is closed under Kuratowski ordered pairs. -/
theorem pair_mem_hereditarilyLT_iff (hκ : ℵ₀ ≤ κ) : pair x y ∈ H_ κ ↔ x ∈ H_ κ ∧ y ∈ H_ κ := by
  rw [pair, insert_mem_hereditarilyLT_iff hκ, singleton_mem_hereditarilyLT_iff hκ,
    singleton_mem_hereditarilyLT_iff hκ, insert_mem_hereditarilyLT_iff hκ,
    singleton_mem_hereditarilyLT_iff hκ, and_self_left]

/-- For an infinite cardinal `κ`, every finite subset of `H_ κ` belongs to `H_ κ`. -/
theorem mem_hereditarilyLT_of_subset_of_finite (hκ : ℵ₀ ≤ κ) {s : ZFSet.{u}}
    (hsub : s ⊆ H_ κ) (hs : (s : Set ZFSet.{u}).Finite) : s ∈ H_ κ :=
  induction_on_finite (p := fun s ↦ s ⊆ H_ κ → s ∈ H_ κ) hs
    (fun _ ↦ by
      rw [mem_hereditarilyLT, transitiveClosure_empty, card_empty]
      exact aleph0_pos.trans_le hκ)
    (fun a _ _ _ ih hsub' ↦ (insert_mem_hereditarilyLT_iff hκ).2
      ⟨hsub' (mem_insert a _), ih fun _ hz ↦ hsub' (mem_insert_of_mem a hz)⟩)
    hsub

/-- A transitive superset of `prod x y` built from `prod x y`, the singletons `{a}` (`a ∈ x`),
the pairs `{a, b}` (`a ∈ x, b ∈ y`), and the transitive closures of `x` and `y`. -/
private theorem isTransitive_prod_envelope (x y : ZFSet.{u}) :
    (prod x y ∪ (range fun a : x ↦ ({a.val} : ZFSet.{u})) ∪
      (range fun p : x × y ↦ ({p.1.val, p.2.val} : ZFSet.{u})) ∪
      transitiveClosure x ∪ transitiveClosure y).IsTransitive := by
  intro w hw z hz
  simp only [mem_union] at hw ⊢
  rcases hw with (((hw | hw) | hw) | hw) | hw
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hw
    rw [pair, mem_insert_iff, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact .inl (.inl (.inl (.inr (mem_range.2 ⟨⟨a, ha⟩, rfl⟩))))
    · exact .inl (.inl (.inr (mem_range.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)))
  · obtain ⟨a, rfl⟩ := mem_range.1 hw
    rw [mem_singleton.1 hz]
    exact .inl (.inr (subset_transitiveClosure x a.property))
  · obtain ⟨p, rfl⟩ := mem_range.1 hw
    rcases mem_pair.1 hz with rfl | rfl
    · exact .inl (.inr (subset_transitiveClosure x p.1.property))
    · exact .inr (subset_transitiveClosure y p.2.property)
  · exact .inl (.inr (isTransitive_transitiveClosure x w hw hz))
  · exact .inr (isTransitive_transitiveClosure y w hw hz)

/-- For an infinite cardinal `κ`, `H_ κ` is closed under Cartesian products `ZFSet.prod`. -/
theorem prod_mem_hereditarilyLT (hκ : ℵ₀ ≤ κ) (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) :
    prod x y ∈ H_ κ := by
  have hcard_range_prod (g : x × y → ZFSet.{u}) : card (range g) < κ := by
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt hκ (card_lt_of_mem_hereditarilyLT hx)
      (card_lt_of_mem_hereditarilyLT hy))
    rw [← lift_le.{u + 1}]
    exact (lift_card_range_le.{u + 1, u} (f := g)).trans_eq
      (by simp only [mk_prod, cardinalMk_coe_sort, lift_id, ← lift_mul, lift_lift])
  have hS_lt : card (range fun a : x ↦ ({a.val} : ZFSet.{u})) < κ :=
    (card_range_le _).trans_lt (card_lt_of_mem_hereditarilyLT hx)
  rw [mem_hereditarilyLT]
  refine (card_mono (transitiveClosure_subset (isTransitive_prod_envelope x y)
    fun _ hz ↦ by simp [hz])).trans_lt ?_
  refine card_union_le.trans_lt (add_lt_of_lt hκ ?_ (mem_hereditarilyLT.1 hy))
  refine card_union_le.trans_lt (add_lt_of_lt hκ ?_ (mem_hereditarilyLT.1 hx))
  refine card_union_le.trans_lt (add_lt_of_lt hκ ?_ (hcard_range_prod _))
  exact card_union_le.trans_lt (add_lt_of_lt hκ (prod_eq_range_pair x y ▸ hcard_range_prod _) hS_lt)

/-- For an infinite cardinal `κ`, the graph of any function between members of `H_ κ` belongs to
`H_ κ`. -/
theorem IsFunc.mem_hereditarilyLT {f : ZFSet.{u}} (hf : IsFunc x y f) (hκ : ℵ₀ ≤ κ)
    (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) : f ∈ H_ κ :=
  mem_hereditarilyLT_of_subset hf.1 (prod_mem_hereditarilyLT hκ hx hy)

/-- For a strong pre-limit cardinal `κ` (that is, `0` or a strong limit cardinal), `H_ κ` is
closed under power sets. -/
theorem powerset_mem_hereditarilyLT_iff (hκ : κ.IsStrongPrelimit) :
    powerset x ∈ H_ κ ↔ x ∈ H_ κ := by
  refine ⟨fun h ↦ (isTransitive_hereditarilyLT κ).mem_trans (mem_powerset.2 subset_rfl) h,
    fun hx ↦ ?_⟩
  have hκ0 : κ ≠ 0 := fun h0 ↦ by
    subst h0
    exact (not_lt_bot (mem_hereditarilyLT.1 hx)).elim
  have hκlim : κ.IsStrongLimit := ⟨hκ0, hκ⟩
  rw [mem_hereditarilyLT, transitiveClosure_powerset]
  refine card_union_le.trans_lt (add_lt_of_lt hκlim.aleph0_le ?_ (mem_hereditarilyLT.1 hx))
  rw [card_powerset]
  exact hκ (card_lt_of_mem_hereditarilyLT hx)

/-- The set `H_ κ` is included in the level `V_ κ.ord` of the cumulative hierarchy. -/
theorem hereditarilyLT_subset_vonNeumann (κ : Cardinal.{u}) : H_ κ ⊆ V_ κ.ord :=
  sep_subset

/-- For a regular cardinal `κ`, a set lies in `H_ κ` exactly when it is included in `H_ κ` and
has fewer than `κ` members. -/
theorem mem_hereditarilyLT_iff_of_isRegular (hκ : κ.IsRegular) :
    x ∈ H_ κ ↔ x ⊆ H_ κ ∧ card x < κ := by
  refine ⟨fun hx ↦ ⟨(isTransitive_hereditarilyLT κ).subset_of_mem hx,
    card_lt_of_mem_hereditarilyLT hx⟩, fun ⟨hsub, hcard⟩ ↦ ?_⟩
  rw [mem_hereditarilyLT, transitiveClosure_eq_union_iUnion]
  refine card_union_le.trans_lt (add_lt_of_lt hκ.aleph0_le hcard ?_)
  refine card_iUnion_lt_of_isRegular hκ ?_ fun y ↦ mem_hereditarilyLT.1 (hsub y.property)
  rwa [cardinalMk_coe_sort, lift_lift, lift_lt]

/-- For a regular cardinal `κ`, the range of a function from a set of cardinality smaller than `κ`
into `H_ κ` lies in `H_ κ`. -/
theorem range_mem_hereditarilyLT (hκ : κ.IsRegular) {u : ZFSet.{u}} (hu : card u < κ)
    {f : u → ZFSet.{u}} (hf : ∀ a, f a ∈ H_ κ) : range f ∈ H_ κ :=
  (mem_hereditarilyLT_iff_of_isRegular hκ).2
    ⟨fun _ hz ↦ by obtain ⟨a, rfl⟩ := mem_range.1 hz; exact hf a,
      (card_range_le f).trans_lt hu⟩

/-- **Collection in `H_ κ`.** For a regular cardinal `κ`, if every member of a set `u` of
cardinality smaller than `κ` is related by `R` to some member of `H_ κ`, then there is a single
member `v ∈ H_ κ` containing a witness for every member of `u`. -/
theorem exists_mem_hereditarilyLT_forall_exists_mem (hκ : κ.IsRegular) {u : ZFSet.{u}}
    (hu : card u < κ) {R : ZFSet.{u} → ZFSet.{u} → Prop} (h : ∀ x ∈ u, ∃ y ∈ H_ κ, R x y) :
    ∃ v ∈ H_ κ, ∀ x ∈ u, ∃ y ∈ v, R x y := by
  choose f hf hR using h
  refine ⟨range fun x : u ↦ f x.val x.property,
    range_mem_hereditarilyLT hκ hu fun x ↦ hf x.val x.property,
    fun x hx ↦ ⟨f x hx, mem_range_self (⟨x, hx⟩ : u), hR x hx⟩⟩

/-- For a singular infinite cardinal `κ`, the characterization of `H_ κ` for regular cardinals
fails: there is a set included in `H_ κ` with fewer than `κ` members that is not a member of
`H_ κ` (for instance, a set of fewer than `κ` ordinals that is cofinal in `κ.ord`). -/
theorem exists_subset_hereditarilyLT_notMem_of_not_isRegular (hκ : ℵ₀ ≤ κ)
    (hreg : ¬κ.IsRegular) : ∃ x ⊆ H_ κ, card x < κ ∧ x ∉ H_ κ := by
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (Set.Iio κ.ord)
  refine ⟨range fun i : s ↦ i.val.val.toZFSet, fun y hy ↦ ?_, ?_, fun hx ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_range.1 hy
    exact toZFSet_mem_hereditarilyLT_iff.2 i.val.property
  · rw [← lift_lt.{u, u + 1}]
    refine lift_card_range_le.trans_lt ?_
    rw [hcard, Ordinal.cof_Iio, ← Ordinal.lift_cof]
    simp only [lift_lift, lift_lt]
    exact (Ordinal.cof_ord_le κ).lt_of_ne fun h ↦ hreg ⟨hκ, h.ge⟩
  · obtain ⟨i, his, hle⟩ := hs ⟨_, mem_vonNeumann.1 (hereditarilyLT_subset_vonNeumann κ hx)⟩
    refine (Subtype.mk_le_mk.1 hle).not_gt ?_
    simpa using rank_lt_of_mem (mem_range_self (f := fun i : s ↦ i.val.val.toZFSet) ⟨i, his⟩)

/-! ### Comparison with the cumulative hierarchy -/

/-- If the level `V_ κ.ord` of the cumulative hierarchy has at most `κ` members, then `H_ κ` is
that level. This applies to a regular strong limit cardinal `κ`, that is, `ℵ₀` or an inaccessible
cardinal, by `ZFSet.card_vonNeumann_ord`. -/
theorem hereditarilyLT_eq_vonNeumann (h : card (V_ κ.ord) ≤ κ) : H_ κ = V_ κ.ord := by
  refine (hereditarilyLT_subset_vonNeumann κ).antisymm fun x hx ↦ mem_hereditarilyLT.2 ?_
  calc card (transitiveClosure x) ≤ card (V_ (rank x)) :=
        card_mono (transitiveClosure_subset_vonNeumann_rank x)
    _ < card (V_ κ.ord) := card_lt_card_vonNeumann (vonNeumann_mem_of_lt (mem_vonNeumann.1 hx))
    _ ≤ κ := h

/-- The sets of hereditary cardinality below `ℵ₀` are the hereditarily finite sets `V_ ω`. -/
theorem hereditarilyLT_aleph0 : H_ ℵ₀ = V_ ω := by
  rw [hereditarilyLT_eq_vonNeumann (by rw [ord_aleph0, card_vonNeumann_omega0]), ord_aleph0]

/-- A set lies in `V_ ω` exactly when its transitive closure is finite. -/
theorem mem_vonNeumann_omega0_iff_finite_transitiveClosure :
    x ∈ V_ ω ↔ (transitiveClosure x : Set ZFSet.{u}).Finite := by
  rw [← hereditarilyLT_aleph0, mem_hereditarilyLT, finite_coe_iff_card_lt_aleph0]

/-- For an infinite cardinal `κ`, if `H_ κ` is the level `V_ κ.ord` of the cumulative hierarchy
then `κ` is a strong limit. -/
theorem isStrongLimit_of_hereditarilyLT_eq_vonNeumann (hκ : ℵ₀ ≤ κ) (h : H_ κ = V_ κ.ord) :
    κ.IsStrongLimit := by
  refine ⟨(aleph0_pos.trans_le hκ).ne', fun μ hμ ↦ ?_⟩
  rwa [← powerset_toZFSet_ord_mem_hereditarilyLT_iff, h,
    powerset_mem_vonNeumann_iff (isSuccLimit_ord hκ).isSuccPrelimit, toZFSet_mem_vonNeumann_iff,
    ord_lt_ord]

end ZFSet
