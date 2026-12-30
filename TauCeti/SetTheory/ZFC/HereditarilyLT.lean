/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Basic
public import TauCeti.SetTheory.ZFC.Cardinal
public import TauCeti.SetTheory.ZFC.TransitiveClosure
public import TauCeti.SetTheory.ZFC.Class.Collapse
public import TauCeti.SetTheory.ZFC.VonNeumann
import TauCeti.SetTheory.Cardinal.Arithmetic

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
* `ZFSet.card_transitiveClosure_collapse_le`, `ZFSet.collapse_mem_hereditarilyLT_succ`,
  `ZFSet.mem_hereditarilyLT_succ_iff_exists_collapse`: coding sets in `H_ (Order.succ κ)` as
  collapses of well-founded extensional relations on types of cardinality at most `κ`.
* `ZFSet.two_powerlt_le_card_hereditarilyLT`, `ZFSet.card_hereditarilyLT`,
  `ZFSet.card_hereditarilyLT_succ`: `card (H_ κ) = 2 ^< κ` for infinite `κ`, and
  `card (H_ (Order.succ κ)) = 2 ^ κ`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6 (the
  Mostowski collapsing theorem) and Chapter 12 (the sets `H_κ`, there written `H(κ)`).
-/

public section

universe u v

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

/-! ### Coding by relations and cardinality -/

/-- The transitive closure of the collapse of a point under a well-founded relation on a small
type has cardinality at most that of the type. -/
theorem card_transitiveClosure_collapse_le {X : Type v} [Small.{u} X] (r : X → X → Prop)
    [WellFounded r] (t : X) :
    lift.{v} (card (transitiveClosure (WellFounded.collapse.{u} r t))) ≤ lift.{u} #X := by
  have hsub : transitiveClosure (WellFounded.collapse.{u} r t) ⊆
      range (WellFounded.collapse.{u} r) :=
    transitiveClosure_subset (WellFounded.isTransitive_zfsetRange_collapse r)
      fun _ hz ↦ (WellFounded.isTransitive_zfsetRange_collapse r).mem_trans hz (mem_range_self t)
  exact (lift_le.2 (card_mono hsub)).trans lift_card_range_le

/-- The collapse of a point under a well-founded relation on a type `X : Type u` belongs to
`H_ (Order.succ #X)`. -/
theorem collapse_mem_hereditarilyLT_succ {X : Type u} (r : X → X → Prop) [WellFounded r] (t : X) :
    WellFounded.collapse.{u} r t ∈ H_ (Order.succ #X) := by
  rw [mem_hereditarilyLT, lt_succ_iff]
  simpa using card_transitiveClosure_collapse_le.{u, u} r t

/-- **Coding sets in `H_ (Order.succ κ)` by relations.** For an infinite cardinal `κ`, a set `x`
belongs to `H_ (Order.succ κ)` exactly when it is the collapse of a point in some type `X` of
cardinality at most `κ` equipped with a well-founded extensional relation. -/
theorem mem_hereditarilyLT_succ_iff_exists_collapse {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {x : ZFSet.{u}} :
    x ∈ H_ (Order.succ κ) ↔
      ∃ (X : Type u) (r : X → X → Prop) (hwf : WellFounded r),
        #X ≤ κ ∧ (∀ a b, (∀ c, r c a ↔ r c b) → a = b) ∧
          ∃ t : X, WellFounded.collapse.{u} (hwf := hwf) r t = x := by
  constructor
  · intro hx
    rw [mem_hereditarilyLT, lt_succ_iff] at hx
    let S : ZFSet.{u} := transitiveClosure {x}
    have hStr : S.IsTransitive := isTransitive_transitiveClosure {x}
    have hxS : x ∈ S := subset_transitiveClosure {x} (mem_singleton.2 rfl)
    have hScard : card S ≤ κ := by
      calc card S = card (insert x (transitiveClosure x)) := by
            dsimp only [S]; rw [transitiveClosure_singleton]
        _ ≤ card (transitiveClosure x) + 1 := card_insert_le
        _ ≤ κ + 1 := by gcongr
        _ = κ := add_eq_left hκ (one_le_aleph0.trans hκ)
    let X : Type u := Shrink.{u} S
    let e : X ≃ S := (equivShrink S).symm
    let r : X → X → Prop := fun a b ↦ (e a : ZFSet.{u}) ∈ (e b : ZFSet.{u})
    have hwf : WellFounded r := mem_wf.onFun
    have hXcard : #X ≤ κ := by
      have h : lift.{u + 1} #X = #S := by
        simpa only [lift_id] using (lift_mk_eq.{u, u + 1, u + 1}).2 ⟨e⟩
      rw [cardinalMk_coe_sort, lift_inj] at h
      exact h.le.trans hScard
    have hext : ∀ a b : X, (∀ c : X, r c a ↔ r c b) → a = b := by
      intro a b hab
      apply e.injective
      apply Subtype.ext
      ext z
      refine ⟨fun hza ↦ ?_, fun hzb ↦ ?_⟩
      · have hz := (hab (e.symm ⟨z, hStr.mem_trans hza (e a).property⟩)).1
          (by simpa [r] using hza)
        simpa [r] using hz
      · have hz := (hab (e.symm ⟨z, hStr.mem_trans hzb (e b).property⟩)).2
          (by simpa [r] using hzb)
        simpa [r] using hz
    have hcol : (fun a : X ↦ (e a : ZFSet.{u})) = WellFounded.collapse.{u} (hwf := hwf) r := by
      refine WellFounded.eq_collapse (hwf := hwf) fun a z ↦ ⟨fun hza ↦ ?_, ?_⟩
      · exact ⟨e.symm ⟨z, hStr.mem_trans hza (e a).property⟩, by simpa [r] using hza, by simp⟩
      · rintro ⟨b, hba, rfl⟩
        exact hba
    exact ⟨X, r, hwf, hXcard, hext, e.symm ⟨x, hxS⟩, by
      rw [← congrFun hcol (e.symm ⟨x, hxS⟩), Equiv.apply_symm_apply]⟩
  · rintro ⟨X, r, hwf, hX, -, t, rfl⟩
    exact hereditarilyLT_mono (Order.succ_le_succ hX) (collapse_mem_hereditarilyLT_succ r t)

/-- The collapsing map commutes with transporting a well-founded relation along an embedding. -/
private theorem collapse_relationMap {X α : Type u} {r : X → X → Prop} (hwf : WellFounded r)
    (ι : X ↪ α) (u : X) :
    WellFounded.collapse.{u} (hwf := ι.injective.wellFounded_map_iff.2 hwf)
      (Relation.Map r ι ι) (ι u) = WellFounded.collapse.{u} (hwf := hwf) r u := by
  induction u using hwf.induction with
  | _ u ih =>
    ext z
    simp only [WellFounded.mem_collapse, Relation.map_apply]
    constructor
    · rintro ⟨_, ⟨y, u', hyu', rfl, hu'⟩, rfl⟩
      have hyu : r y u := ι.injective hu' ▸ hyu'
      exact ⟨y, hyu, (ih y hyu).symm⟩
    · rintro ⟨y, hyu, rfl⟩
      exact ⟨ι y, ⟨y, u, hyu, rfl, rfl⟩, ih y hyu⟩

/-- Every set `H_ κ` has cardinality at least `2 ^< κ`. -/
theorem two_powerlt_le_card_hereditarilyLT (κ : Cardinal.{u}) : 2 ^< κ ≤ card (H_ κ) := by
  refine powerlt_le.2 fun μ hμ ↦ ?_
  calc 2 ^ μ = card (powerset μ.ord.toZFSet) := by
        rw [card_powerset, Ordinal.card_toZFSet, card_ord]
    _ ≤ card (H_ κ) := card_mono fun y hy ↦
        mem_hereditarilyLT_of_subset_toZFSet_ord hμ (mem_powerset.1 hy)

/-- For an infinite cardinal `μ`, `card (H_ (Order.succ μ)) ≤ 2 ^ μ`. -/
private theorem card_hereditarilyLT_succ_le {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    card (H_ (Order.succ μ)) ≤ 2 ^ μ := by
  classical
  let α : Type u := μ.ord.ToType
  have hα : #α = μ := by simp [α]
  let decode : (α → α → Prop) × α → ZFSet.{u} := fun p ↦
    if h : WellFounded p.1 then WellFounded.collapse.{u} (hwf := h) p.1 p.2 else ∅
  have hsub : (H_ (Order.succ μ) : Set ZFSet.{u}) ⊆ Set.range decode := by
    intro x hx
    obtain ⟨X, r, hwf, hX, -, t, rfl⟩ := (mem_hereditarilyLT_succ_iff_exists_collapse hμ).1 hx
    obtain ⟨ι⟩ := (Cardinal.le_def X α).1 (hX.trans_eq hα.symm)
    refine ⟨(Relation.Map r ι ι, ι t), ?_⟩
    simp only [decode, dite_eq_left (ι.injective.wellFounded_map_iff.2 hwf)]
    exact collapse_relationMap hwf ι t
  have hcard_dom : #((α → α → Prop) × α) = 2 ^ μ := by
    calc #((α → α → Prop) × α) = (2 ^ μ) ^ μ * μ := by simp [mk_prod, hα]
      _ = 2 ^ μ * μ := by rw [← power_mul, mul_eq_self hμ]
      _ = 2 ^ μ := mul_eq_left (hμ.trans (cantor μ).le) (cantor μ).le (aleph0_pos.trans_le hμ).ne'
  have hle : lift.{u + 1} (card (H_ (Order.succ μ))) ≤ lift.{u + 1} #((α → α → Prop) × α) := by
    have h1 := (lift_le.{u}.2 (mk_le_mk_of_subset hsub)).trans (mk_range_le_lift (f := decode))
    simpa only [SetLike.coe_sort_coe, cardinalMk_coe_sort, lift_lift] using h1
  rw [lift_le, hcard_dom] at hle
  exact hle

/-- For every infinite cardinal `κ`, the cardinality of `H_ κ` is `2 ^< κ`. -/
theorem card_hereditarilyLT {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : card (H_ κ) = 2 ^< κ := by
  refine le_antisymm ?_ (two_powerlt_le_card_hereditarilyLT κ)
  rcases hκ.eq_or_lt with rfl | hκ'
  · rw [hereditarilyLT_aleph0, card_vonNeumann_omega0, Cardinal.powerlt_aleph0_of_two_le le_rfl]
    exact le_max_right _ _
  · have hcov : (H_ κ : Set ZFSet.{u}) ⊆
        ⋃ μ : Set.Iio κ, (H_ (Order.succ (max ℵ₀ μ.val)) : Set ZFSet.{u}) := by
      intro x hx
      rw [SetLike.mem_coe, mem_hereditarilyLT] at hx
      exact Set.mem_iUnion.2 ⟨⟨_, hx⟩, mem_hereditarilyLT.2
        ((le_max_right _ _).trans_lt (lt_succ _))⟩
    have hle : lift.{u + 1} (card (H_ κ)) ≤
        #(Set.Iio κ) * ⨆ μ : Set.Iio κ, #(H_ (Order.succ (max ℵ₀ μ.val)) : Set ZFSet.{u}) := by
      rw [← cardinalMk_coe_sort]
      exact (mk_le_mk_of_subset hcov).trans (mk_iUnion_le _)
    have hsup : ⨆ μ : Set.Iio κ, #(H_ (Order.succ (max ℵ₀ μ.val)) : Set ZFSet.{u}) ≤
        lift.{u + 1} (2 ^< κ) := by
      refine ciSup_le' fun μ ↦ ?_
      rw [SetLike.coe_sort_coe, cardinalMk_coe_sort, lift_le]
      exact (card_hereditarilyLT_succ_le (le_max_left _ _)).trans (le_powerlt 2 (max_lt hκ' μ.prop))
    have hmul : lift.{u + 1} (card (H_ κ)) ≤ lift.{u + 1} (2 ^< κ) := by
      refine hle.trans ((mul_le_mul' (Cardinal.mk_Iio_le_lift κ) hsup).trans ?_)
      rw [← lift_mul]
      exact lift_le.2 (mul_le_of_le (hκ.trans (Cardinal.le_powerlt_of_two_le le_rfl))
        (Cardinal.le_powerlt_of_two_le le_rfl) le_rfl)
    exact lift_le.1 hmul

/-- For every infinite cardinal `κ`, the cardinality of `H_ (Order.succ κ)` is `2 ^ κ`. -/
theorem card_hereditarilyLT_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    card (H_ (Order.succ κ)) = 2 ^ κ := by
  rw [card_hereditarilyLT (hκ.trans (Order.le_succ κ)), powerlt_succ two_ne_zero]

end ZFSet
