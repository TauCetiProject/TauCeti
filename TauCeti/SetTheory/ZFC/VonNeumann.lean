/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.SetTheory.ZFC.Ordinal
public import TauCeti.SetTheory.ZFC.Rank

/-!
# Closure properties and cardinalities of the cumulative hierarchy

Mathlib's cumulative hierarchy `V_ o = ZFSet.vonNeumann o` consists of the sets of rank smaller
than `o` (`ZFSet.mem_vonNeumann`), and its cardinality is `preBeth o` (`ZFSet.card_vonNeumann`).
This file adds the facts used to show that the levels `V_ λ` are models of fragments of set
theory.

* **Ordinals.** The von Neumann ordinal of `β` lies in `V_ α` exactly when `β < α`; in particular
  `ZFSet.omega ∈ V_ α` exactly when `ω < α`.
* **Closure.** Every level `V_ o` is closed under binary unions and unions `⋃₀`, and (by
  Mathlib's `ZFSet.mem_vonNeumann_of_subset`) contains every subset of each of its members. When
  `o` is a successor-prelimit ordinal, that is, `0` or a limit ordinal, `V_ o` is moreover
  closed under `insert`, singletons, ordered pairs, power sets, the products `ZFSet.prod` and the
  function sets `ZFSet.funs`. Closure under singletons characterizes these ordinals: at a successor
  `o = a + 1`, the member `V_ a` of `V_ o` has its singleton outside `V_ o`.
* **Cardinalities.** `V_ ω` is countably infinite, `V_ (ω + α)` has cardinality `ℶ_ α`, and for a
  regular strong limit cardinal `κ` (that is, `ℵ₀` or an inaccessible cardinal) the level
  `V_ κ.ord` has cardinality `κ` and consists exactly of the subsets of `V_ κ.ord` of cardinality
  smaller than `κ`.

## Main declarations

* `ZFSet.toZFSet_mem_vonNeumann_iff`, `ZFSet.omega_mem_vonNeumann_iff`: the ordinals in a level.
* `ZFSet.union_mem_vonNeumann_iff`, `ZFSet.sUnion_mem_vonNeumann`: closure of every level under
  unions.
* `ZFSet.insert_mem_vonNeumann_iff`, `ZFSet.singleton_mem_vonNeumann_iff`,
  `ZFSet.pair_mem_vonNeumann_iff`, `ZFSet.powerset_mem_vonNeumann_iff`,
  `ZFSet.prod_mem_vonNeumann`, `ZFSet.funs_mem_vonNeumann`: closure of a level indexed by `0` or a
  limit ordinal.
* `ZFSet.isSuccPrelimit_iff_forall_singleton_mem_vonNeumann`: a level is closed under singletons
  exactly when it is indexed by `0` or a limit ordinal.
* `ZFSet.card_vonNeumann_omega0`, `ZFSet.card_vonNeumann_omega0_add`: `card (V_ ω) = ℵ₀` and
  `card (V_ (ω + α)) = ℶ_ α`.
* `ZFSet.card_vonNeumann_ord`: `card (V_ κ.ord) = κ` for a regular strong limit cardinal `κ`.
* `ZFSet.mem_vonNeumann_of_subset_of_card_lt_cof`: a subset of `V_ o` of cardinality smaller than
  the cofinality of `o` is a member of `V_ o`.
* `ZFSet.card_lt_card_vonNeumann`: every member of `V_ o` has cardinality smaller than `V_ o`.
* `ZFSet.mem_vonNeumann_ord_iff`: for a regular strong limit cardinal `κ`, a set lies in
  `V_ κ.ord` exactly when it is included in `V_ κ.ord` and has cardinality smaller than `κ`.
* `ZFSet.range_mem_vonNeumann_iff_of_omega0_le`, `ZFSet.range_mem_vonNeumann_iff`: above `ω`,
  closure of `V_ o` under ranges of arbitrary functions from members of `V_ o` characterizes the
  initial ordinals of regular strong limit (respectively inaccessible) cardinals.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6 (the
  cumulative hierarchy) and Chapter 12 (the models `V_ κ` for inaccessible `κ`).
* Akihiro Kanamori, *The Higher Infinite*, 2nd ed., Springer (2009), §1.
-/

public section

universe u

open Cardinal Order Ordinal

namespace ZFSet

variable {o : Ordinal.{u}} {x y : ZFSet.{u}}

/-! ### Ordinals in the cumulative hierarchy -/

/-- The von Neumann ordinal of `β` lies in `V_ α` exactly when `β < α`. -/
@[simp]
theorem toZFSet_mem_vonNeumann_iff {α β : Ordinal.{u}} : β.toZFSet ∈ V_ α ↔ β < α := by
  rw [mem_vonNeumann, rank_toZFSet]

/-- The set `ZFSet.omega` lies in `V_ α` exactly when `ω < α`. -/
@[simp]
theorem omega_mem_vonNeumann_iff {α : Ordinal.{u}} : omega ∈ V_ α ↔ ω < α := by
  rw [mem_vonNeumann, rank_omega]

/-! ### Closure properties -/

/-- Every level of the cumulative hierarchy is closed under binary unions, and a binary union lies
in a level only if both sets do. -/
@[simp]
theorem union_mem_vonNeumann_iff : x ∪ y ∈ V_ o ↔ x ∈ V_ o ∧ y ∈ V_ o := by
  simp only [mem_vonNeumann, rank_union, max_lt_iff]

/-- Every level of the cumulative hierarchy is closed under unions. -/
theorem sUnion_mem_vonNeumann (hx : x ∈ V_ o) : ⋃₀ x ∈ V_ o :=
  mem_vonNeumann.2 ((rank_sUnion_le x).trans_lt (mem_vonNeumann.1 hx))

/-- A level of the cumulative hierarchy indexed by `0` or a limit ordinal is closed under
`insert`: `insert x y` lies in it exactly when `x` and `y` do. -/
theorem insert_mem_vonNeumann_iff (ho : IsSuccPrelimit o) :
    insert x y ∈ V_ o ↔ x ∈ V_ o ∧ y ∈ V_ o := by
  simp only [mem_vonNeumann, rank_insert, max_lt_iff, ho.succ_lt_iff]

/-- A level of the cumulative hierarchy indexed by `0` or a limit ordinal is closed under
singletons: `{x}` lies in it exactly when `x` does. -/
theorem singleton_mem_vonNeumann_iff (ho : IsSuccPrelimit o) : {x} ∈ V_ o ↔ x ∈ V_ o := by
  simp only [mem_vonNeumann, rank_singleton, ho.succ_lt_iff]

/-- A level of the cumulative hierarchy indexed by `0` or a limit ordinal is closed under ordered
pairs: `ZFSet.pair x y = {{x}, {x, y}}` lies in it exactly when `x` and `y` do. -/
theorem pair_mem_vonNeumann_iff (ho : IsSuccPrelimit o) :
    pair x y ∈ V_ o ↔ x ∈ V_ o ∧ y ∈ V_ o := by
  simp only [mem_vonNeumann, rank_pair_eq_succ_succ_max, ho.succ_lt_iff, max_lt_iff]

/-- A level of the cumulative hierarchy indexed by `0` or a limit ordinal is closed under power
sets: `powerset x` lies in it exactly when `x` does. -/
theorem powerset_mem_vonNeumann_iff (ho : IsSuccPrelimit o) : powerset x ∈ V_ o ↔ x ∈ V_ o := by
  simp only [mem_vonNeumann, rank_powerset, ho.succ_lt_iff]

/-- A level of the cumulative hierarchy indexed by `0` or a limit ordinal is closed under the
products `ZFSet.prod`. -/
theorem prod_mem_vonNeumann (ho : IsSuccPrelimit o) (hx : x ∈ V_ o) (hy : y ∈ V_ o) :
    prod x y ∈ V_ o := by
  rw [mem_vonNeumann] at *
  exact (rank_prod_le x y).trans_lt (ho.succ_lt (ho.succ_lt (max_lt hx hy)))

/-- A level of the cumulative hierarchy indexed by `0` or a limit ordinal is closed under the
function sets `ZFSet.funs`. -/
theorem funs_mem_vonNeumann (ho : IsSuccPrelimit o) (hx : x ∈ V_ o) (hy : y ∈ V_ o) :
    funs x y ∈ V_ o := by
  rw [mem_vonNeumann] at *
  exact (rank_funs_le x y).trans_lt (ho.succ_lt (ho.succ_lt (ho.succ_lt (max_lt hx hy))))

/-- A level `V_ o` of the cumulative hierarchy is closed under singletons exactly when `o` is `0`
or a limit ordinal. At a successor `o = a + 1`, the singleton of the member `V_ a` of `V_ o` has
rank `o`, so it does not lie in `V_ o`. -/
theorem isSuccPrelimit_iff_forall_singleton_mem_vonNeumann :
    IsSuccPrelimit o ↔ ∀ x ∈ V_ o, {x} ∈ V_ o := by
  refine ⟨fun ho _ ↦ (singleton_mem_vonNeumann_iff ho).2, fun h ↦ ?_⟩
  by_contra ho
  obtain ⟨a, rfl⟩ := not_isSuccPrelimit_iff_mem_range_succ.1 ho
  have hmem := mem_vonNeumann.1 (h _ (vonNeumann_mem_of_lt (lt_succ a)))
  rw [rank_singleton, rank_vonNeumann] at hmem
  exact hmem.false

/-! ### Cardinalities -/

/-- The level `V_ ω` of the hereditarily finite sets is countably infinite. -/
@[simp]
theorem card_vonNeumann_omega0 : card (V_ ω) = ℵ₀ := by
  rw [card_vonNeumann, preBeth_omega]

/-- The level `V_ (ω + α)` of the cumulative hierarchy has cardinality `ℶ_ α`. -/
@[simp]
theorem card_vonNeumann_omega0_add (α : Ordinal.{u}) : card (V_ (ω + α)) = ℶ_ α := by
  rw [card_vonNeumann, beth_eq_preBeth]

/-- For a regular strong limit cardinal `κ`, that is, `ℵ₀` or an inaccessible cardinal, the level
`V_ κ.ord` of the cumulative hierarchy has cardinality `κ`. -/
theorem card_vonNeumann_ord {κ : Cardinal.{u}} (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit) :
    card (V_ κ.ord) = κ := by
  obtain rfl | h := hlim.aleph0_le.eq_or_lt
  · rw [ord_aleph0, card_vonNeumann_omega0]
  · rw [card_vonNeumann, (isInaccessible_def.2 ⟨h, hreg, hlim⟩).preBeth_ord]

/-- A subset of `V_ o` of cardinality smaller than the cofinality of `o` is a member of `V_ o`:
the ranks of its members are fewer than `o.cof`, so they are bounded below `o`. -/
theorem mem_vonNeumann_of_subset_of_card_lt_cof (hsub : x ⊆ V_ o) (hcard : card x < o.cof) :
    x ∈ V_ o := by
  have hlt : ⨆ y : x, rank y.val + 1 < o := by
    refine lift_iSup_add_one_lt_of_lt_cof ?_ fun y ↦ mem_vonNeumann.1 (hsub y.property)
    rw [cardinalMk_coe_sort, Cardinal.lift_lift, ← lift_cof, Cardinal.lift_lt]
    exact hcard
  refine mem_vonNeumann.2 ((rank_le_iff.2 fun y hy ↦ ?_).trans_lt hlt)
  exact lt_iSup_add_one (fun y : x ↦ rank y.val) ⟨y, hy⟩

/-- Every member of a level `V_ o` of the cumulative hierarchy has cardinality smaller than that
of `V_ o`. -/
theorem card_lt_card_vonNeumann (hx : x ∈ V_ o) : card x < card (V_ o) :=
  calc card x ≤ card (V_ (rank x)) := card_mono (subset_vonNeumann_self x)
    _ < card (V_ o) := by
      rw [card_vonNeumann, card_vonNeumann, preBeth_lt_preBeth]
      exact mem_vonNeumann.1 hx

/-- For a regular strong limit cardinal `κ`, every member of `V_ κ.ord` has cardinality smaller
than `κ`. -/
theorem card_lt_of_mem_vonNeumann_ord {κ : Cardinal.{u}} (hreg : κ.IsRegular)
    (hlim : κ.IsStrongLimit) (hx : x ∈ V_ κ.ord) : card x < κ :=
  (card_lt_card_vonNeumann hx).trans_eq (card_vonNeumann_ord hreg hlim)

/-- For a regular strong limit cardinal `κ`, that is, `ℵ₀` or an inaccessible cardinal, a set lies
in `V_ κ.ord` exactly when it is included in `V_ κ.ord` and has cardinality smaller than `κ`. -/
theorem mem_vonNeumann_ord_iff {κ : Cardinal.{u}} (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit) :
    x ∈ V_ κ.ord ↔ x ⊆ V_ κ.ord ∧ card x < κ :=
  ⟨fun hx ↦ ⟨(isTransitive_vonNeumann _).subset_of_mem hx,
      card_lt_of_mem_vonNeumann_ord hreg hlim hx⟩,
    fun h ↦ mem_vonNeumann_of_subset_of_card_lt_cof h.1 (h.2.trans_eq hreg.cof_ord.symm)⟩

/-! ### Closure under ranges of arbitrary functions -/

/-- If a limit level `V_ o` contains the range of every function from a member of `V_ o` into
`V_ o`, then every lower level `V_ a` (`a < o`) has cardinality smaller than the cofinality of
`o`. -/
private theorem card_vonNeumann_lt_cof_of_range_mem (hlim : IsSuccLimit o)
    (hP : ∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o)
    {a : Ordinal.{u}} (ha : a < o) : card (V_ a) < o.cof := by
  by_contra! hle
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (Set.Iio o)
  have hle' : #s ≤ #(V_ a) := by
    rw [hcard, Ordinal.cof_Iio, ← Ordinal.lift_cof, cardinalMk_coe_sort]
    exact Cardinal.lift_le.2 hle
  obtain ⟨e⟩ := (Cardinal.le_def s (V_ a)).1 hle'
  have : Nonempty s := by
    obtain ⟨b, hb, -⟩ := hs ⟨0, hlim.bot_lt⟩
    exact ⟨⟨b, hb⟩⟩
  let q : V_ a → s := Function.invFun e
  have hq : Function.Surjective q := Function.invFun_surjective e.injective
  let f : V_ a → ZFSet.{u} := fun y ↦ (q y).val.val.toZFSet
  have hf : ∀ y, f y ∈ V_ o := fun y ↦ toZFSet_mem_vonNeumann_iff.2 (q y).val.property
  have hr : rank (range f) + 1 < o :=
    hlim.add_one_lt (mem_vonNeumann.1 (hP _ (vonNeumann_mem_of_lt ha) f hf))
  obtain ⟨b, hb, hle_b⟩ := hs ⟨rank (range f) + 1, hr⟩
  obtain ⟨y, hy⟩ := hq ⟨b, hb⟩
  have hb_mem : b.val.toZFSet ∈ range f := mem_range.2 ⟨y, by simp [f, hy]⟩
  have hb_lt : b.val < rank (range f) := by
    simpa only [rank_toZFSet] using rank_lt_of_mem hb_mem
  exact (lt_of_lt_of_le (hb_lt.trans (lt_add_one _)) hle_b).false

/-- For an ordinal `o ≥ ω`, the level `V_ o` contains the range of every function from a member of
`V_ o` into `V_ o` exactly when `o = κ.ord` for a regular strong limit cardinal `κ` (that is, `ℵ₀`
or an inaccessible cardinal). -/
theorem range_mem_vonNeumann_iff_of_omega0_le (ho : ω ≤ o) :
    (∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) ↔
      ∃ κ : Cardinal.{u}, κ.IsRegular ∧ κ.IsStrongLimit ∧ o = κ.ord := by
  constructor
  · intro hP
    have hpre : IsSuccPrelimit o :=
      isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun y hy ↦ by
      have h1 : ({∅} : ZFSet.{u}) ∈ V_ o := by
        have h1eq : (1 : Ordinal.{u}).toZFSet = {∅} := by
          rw [← zero_add (1 : Ordinal.{u}), toZFSet_add_one, toZFSet_zero, insert_empty_eq]
        rw [← h1eq]
        exact toZFSet_mem_vonNeumann_iff.2 (one_lt_omega0.trans_le ho)
      have hrange : range (fun _ : ({∅} : ZFSet.{u}) ↦ y) = {y} := by
        ext z
        simp only [mem_range, mem_singleton, Subtype.exists, exists_prop, exists_eq_left, eq_comm]
      exact hrange ▸ hP _ h1 _ fun _ ↦ hy
    have hlim : IsSuccLimit o := ⟨not_isMin_iff.2 ⟨0, omega0_pos.trans_le ho⟩, hpre⟩
    have hcard : ∀ a < o, card (V_ a) < o.cof :=
      fun _ ha ↦ card_vonNeumann_lt_cof_of_range_mem hlim hP ha
    refine ⟨o.cof, isRegular_cof hlim, ⟨(isRegular_cof hlim).pos.ne', fun μ hμ ↦ ?_⟩, ?_⟩
    · have hμo : μ.ord < o :=
        (ord_lt_ord.2 hμ).trans_le ((ord_le_ord.2 (cof_le_card o)).trans (ord_card_le o))
      calc 2 ^ μ = 2 ^ μ.ord.card := by rw [card_ord]
        _ ≤ 2 ^ card (V_ μ.ord) :=
            power_le_power_left two_ne_zero (Ordinal.card_le_card_vonNeumann _)
        _ = card (V_ (μ.ord + 1)) := by rw [vonNeumann_add_one, card_powerset]
        _ < o.cof := hcard _ (hlim.add_one_lt hμo)
    · refine le_antisymm ?_ ((ord_le_ord.2 (cof_le_card o)).trans (ord_card_le o))
      by_contra! hlt
      exact (hcard _ hlt).not_ge
        (by simpa [card_ord] using Ordinal.card_le_card_vonNeumann o.cof.ord)
  · rintro ⟨κ, hreg, hlim, rfl⟩ x hx f hf
    refine (mem_vonNeumann_ord_iff hreg hlim).2 ⟨fun z hz ↦ ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := mem_range.1 hz
      exact hf a
    · refine lt_of_le_of_lt ?_ (card_lt_of_mem_vonNeumann_ord hreg hlim hx)
      rw [← Cardinal.lift_le.{u + 1}]
      exact (lift_card_range_le.{u + 1, u} (f := f)).trans_eq
        (by rw [cardinalMk_coe_sort, Cardinal.lift_lift])

/-- For an ordinal `o > ω`, the level `V_ o` contains the range of every function from a member of
`V_ o` into `V_ o` exactly when `o = κ.ord` for an inaccessible cardinal `κ`. -/
theorem range_mem_vonNeumann_iff (ho : ω < o) :
    (∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) ↔
      ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ o = κ.ord := by
  rw [range_mem_vonNeumann_iff_of_omega0_le ho.le]
  refine exists_congr fun κ ↦ ?_
  rw [isInaccessible_def]
  constructor
  · rintro ⟨hreg, hlim, rfl⟩
    exact ⟨⟨omega0_lt_ord.1 ho, hreg, hlim⟩, rfl⟩
  · rintro ⟨⟨-, hreg, hlim⟩, rfl⟩
    exact ⟨hreg, hlim, rfl⟩

end ZFSet
