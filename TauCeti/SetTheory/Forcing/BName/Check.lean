/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.Forcing.BName

/-!
# Canonical names of pre-sets and valuations of Boolean-weighted names

The canonical name `x.toBName` of a pre-set `x` (the check name of the literature) is the
Boolean-weighted name with the canonical names of the members of `x` as children, each with
weight `⊤`. Canonical names are how the ground sets enter the Boolean-valued universe of set
theory: Boolean equality and membership between canonical names take only the values `⊥` and
`⊤`. Over any frame `B` they take the value `⊤` when extensional equivalence, respectively
membership, holds between the pre-sets, and `⊥` otherwise: this is the equation
`eqVal x.toBName y.toBName = if x.Equiv y then ⊤ else ⊥`, and similarly for membership. For a
nontrivial `B`, where `⊥ ≠ ⊤`, the value is therefore `⊤` exactly when equivalence, respectively
membership, holds, so the canonical names reflect equivalence and membership.

The valuation `x.val U` of a name `x` at a set `U` of truth values is the pre-set of the
valuations of the children whose weight lies in `U`. For `U` containing `⊤` the valuation of a
canonical name `x.toBName` is equivalent to `x`. In the two-element algebra `Prop`, valuation at
the ultrafilter `{⊤}` turns Boolean equality and membership into extensional equivalence and
membership of pre-sets, and every name is Boolean-equal to the canonical name of its valuation:
the two-valued universe is the ordinary universe of pre-sets. Accordingly a two-valued name `x`
denotes the set `x.toZFSet = ZFSet.mk (x.val {⊤})`; Boolean equality and membership of names are
equality and membership of the sets they denote, and the canonical name of a pre-set denotes the
set it represents, so every set is denoted by a name.

## Main declarations

* `PSet.toBName`: the canonical name of a pre-set.
* `TauCeti.Forcing.BName.eqVal_toBName`, `TauCeti.Forcing.BName.memVal_toBName`: Boolean
  equality and membership of canonical names are `⊤` or `⊥` according to whether equivalence,
  respectively membership, holds.
* `TauCeti.Forcing.BName.eqVal_toBName_eq_top_iff`,
  `TauCeti.Forcing.BName.memVal_toBName_eq_top_iff`: over a nontrivial frame, canonical names
  reflect equivalence and membership.
* `TauCeti.Forcing.BName.eqVal_toBName_eq_or_disjoint`: the Boolean equalities of a name with the
  canonical names of two pre-sets are equal or disjoint, according to whether the pre-sets are
  equivalent.
* `TauCeti.Forcing.BName.val`: the valuation of a name at a set of truth values, and
  `TauCeti.Forcing.BName.rank_val_le`: its rank is at most the rank of the name.
* `TauCeti.Forcing.BName.rank_toBName`: the canonical name of a pre-set has the rank of the
  pre-set.
* `PSet.toBName_val_equiv`: the valuation of `x.toBName` at a set containing `⊤` is equivalent
  to `x`.
* `TauCeti.Forcing.BName.eqVal_iff_val_equiv`, `TauCeti.Forcing.BName.memVal_iff_val_mem`:
  agreement of the two-valued universe with pre-sets.
* `TauCeti.Forcing.BName.eqVal_toBName_val`: every two-valued name is Boolean-equal to the
  canonical name of its valuation.
* `TauCeti.Forcing.BName.toZFSet`: the set denoted by a two-valued name, with
  `TauCeti.Forcing.BName.toZFSet_eq_toZFSet_iff` and
  `TauCeti.Forcing.BName.toZFSet_mem_toZFSet_iff`.
* `PSet.toZFSet_toBName`: the canonical name of a pre-set denotes the set it represents; hence
  `TauCeti.Forcing.BName.surjOn_toZFSet`, a domain containing the canonical names denotes every
  set.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (canonical names and their
  equality and membership values).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (canonical
  names in the Boolean-valued model `V^B`).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (the bound on the rank of the valuation of a name by the rank of the name,
  adapted in `TauCeti.Forcing.BName.rank_val_le`).
* Jesse Michael Han and Floris van Doorn, *A formal proof of the independence of the continuum
  hypothesis*, CPP 2020: the Flypitch project formalizes canonical names of pre-sets in Lean 3 as
  `bSet.check`.
-/

public section

universe v w

open TauCeti.Forcing

namespace PSet

variable {B : Type v}

/-- The canonical name of a pre-set `x`, the check name of the literature: the Boolean-weighted
name whose children are the canonical names of the members of `x`, each with weight `⊤`. -/
def toBName [Top B] : PSet.{w} → BName.{v, w} B
  | ⟨α, A⟩ => .mk α (fun a ↦ toBName (A a)) fun _ ↦ ⊤

@[simp]
theorem toBName_mk [Top B] (α : Type w) (A : α → PSet.{w}) :
    (mk α A).toBName = BName.mk α (fun a ↦ (A a).toBName) (fun _ ↦ (⊤ : B)) := by
  rw [toBName]

/-- The canonical name of `x` has the canonical names of the members of `x` as children, each
with weight `⊤`. -/
theorem toBName_def [Top B] (x : PSet.{w}) :
    (x.toBName : BName.{v, w} B) =
      BName.mk x.Type (fun a ↦ (x.Func a).toBName) (fun _ ↦ ⊤) := by
  cases x
  exact toBName_mk _ _

end PSet

namespace TauCeti.Forcing.BName

variable {B : Type v}

/-! ### Boolean equality and membership of canonical names -/

section Frame

variable [Order.Frame B] {x y : PSet.{w}}

/-- Membership of a name in the canonical name of `y` is the join of its equality with the
canonical names of the members of `y`. -/
theorem memVal_toBName_eq_iSup (z : BName.{v, w} B) (y : PSet.{w}) :
    memVal z y.toBName = ⨆ b, eqVal z (y.Func b).toBName := by
  simp only [y.toBName_def, memVal_mk, top_inf_eq]

/-- Canonical names of equivalent pre-sets are Boolean-equal with value `⊤`. -/
@[simp]
theorem eqVal_toBName_of_equiv (h : x.Equiv y) :
    eqVal (x.toBName : BName.{v, w} B) y.toBName = ⊤ := by
  induction x generalizing y with
  | mk α A ih =>
    obtain ⟨β, C⟩ := y
    obtain ⟨h₁, h₂⟩ := PSet.equiv_iff.1 h
    rw [PSet.toBName_mk, PSet.toBName_mk]
    refine eqVal_eq_top_iff.2 ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨b, hb⟩ := h₁ a
      simp only [child_mk, weight_mk, memVal_mk, top_inf_eq]
      exact le_iSup_of_le b (ih a hb).ge
    · obtain ⟨a, ha⟩ := h₂ b
      simp only [child_mk, weight_mk, memVal_mk, top_inf_eq]
      exact le_iSup_of_le a (by rw [eqVal_comm]; exact (ih a ha).ge)

/-- Canonical names of inequivalent pre-sets have Boolean equality `⊥`. -/
@[simp]
theorem eqVal_toBName_of_not_equiv (h : ¬x.Equiv y) :
    eqVal (x.toBName : BName.{v, w} B) y.toBName = ⊥ := by
  induction x generalizing y with
  | mk α A ih =>
    obtain ⟨β, C⟩ := y
    rw [PSet.equiv_iff] at h
    simp only [not_and_or, not_forall, not_exists] at h
    rw [PSet.toBName_mk, PSet.toBName_mk, eqVal_mk_mk]
    simp only [top_himp, top_inf_eq]
    rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine eq_bot_iff.2 (inf_le_left.trans ((iInf_le _ a).trans ?_))
      exact (iSup_eq_bot.2 fun b ↦ ih a (ha b)).le
    · refine eq_bot_iff.2 (inf_le_right.trans ((iInf_le _ b).trans ?_))
      exact (iSup_eq_bot.2 fun a ↦ ih a (hb a)).le

/-- Boolean equality of canonical names is `⊤` or `⊥` according to whether the pre-sets are
equivalent. -/
theorem eqVal_toBName [Decidable (x.Equiv y)] :
    eqVal (x.toBName : BName.{v, w} B) y.toBName = if x.Equiv y then ⊤ else ⊥ := by
  split_ifs with h
  exacts [eqVal_toBName_of_equiv h, eqVal_toBName_of_not_equiv h]

/-- Over a nontrivial frame, canonical names reflect equivalence. -/
@[simp]
theorem eqVal_toBName_eq_top_iff [Nontrivial B] :
    eqVal (x.toBName : BName.{v, w} B) y.toBName = ⊤ ↔ x.Equiv y := by
  refine ⟨fun h ↦ by_contra fun hxy ↦ bot_ne_top ((eqVal_toBName_of_not_equiv hxy).symm.trans h),
    eqVal_toBName_of_equiv⟩

/-- Over a nontrivial frame, canonical names have Boolean equality `⊥` exactly when the pre-sets
are inequivalent. -/
@[simp]
theorem eqVal_toBName_eq_bot_iff [Nontrivial B] :
    eqVal (x.toBName : BName.{v, w} B) y.toBName = ⊥ ↔ ¬x.Equiv y := by
  refine ⟨fun h hxy ↦ top_ne_bot ((eqVal_toBName_of_equiv hxy).symm.trans h),
    eqVal_toBName_of_not_equiv⟩

/-- The canonical name of a member of `y` lies in `y.toBName` with value `⊤`. -/
@[simp]
theorem memVal_toBName_of_mem (h : x ∈ y) :
    memVal (x.toBName : BName.{v, w} B) y.toBName = ⊤ := by
  obtain ⟨b, hb⟩ := PSet.mem_def.1 h
  rw [memVal_toBName_eq_iSup]
  exact eq_top_iff.2 (le_iSup_of_le b (eqVal_toBName_of_equiv hb).ge)

/-- The canonical name of a non-member of `y` lies in `y.toBName` with value `⊥`. -/
@[simp]
theorem memVal_toBName_of_notMem (h : x ∉ y) :
    memVal (x.toBName : BName.{v, w} B) y.toBName = ⊥ := by
  rw [memVal_toBName_eq_iSup]
  exact iSup_eq_bot.2 fun b ↦ eqVal_toBName_of_not_equiv fun hb ↦ h (PSet.mem_def.2 ⟨b, hb⟩)

/-- Boolean membership of canonical names is `⊤` or `⊥` according to whether membership holds
between the pre-sets. -/
theorem memVal_toBName [Decidable (x ∈ y)] :
    memVal (x.toBName : BName.{v, w} B) y.toBName = if x ∈ y then ⊤ else ⊥ := by
  split_ifs with h
  exacts [memVal_toBName_of_mem h, memVal_toBName_of_notMem h]

/-- Over a nontrivial frame, canonical names reflect membership. -/
@[simp]
theorem memVal_toBName_eq_top_iff [Nontrivial B] :
    memVal (x.toBName : BName.{v, w} B) y.toBName = ⊤ ↔ x ∈ y := by
  refine ⟨fun h ↦ by_contra fun hxy ↦ bot_ne_top ((memVal_toBName_of_notMem hxy).symm.trans h),
    memVal_toBName_of_mem⟩

/-- Over a nontrivial frame, the canonical name of `x` lies in `y.toBName` with value `⊥` exactly
when `x` is not a member of `y`. -/
@[simp]
theorem memVal_toBName_eq_bot_iff [Nontrivial B] :
    memVal (x.toBName : BName.{v, w} B) y.toBName = ⊥ ↔ x ∉ y := by
  refine ⟨fun h hxy ↦ top_ne_bot ((memVal_toBName_of_mem hxy).symm.trans h),
    memVal_toBName_of_notMem⟩

/-- Equivalent pre-sets give the same Boolean equality with a name `τ`. -/
theorem eqVal_toBName_eq_of_equiv (τ : BName.{v, w} B) (h : x.Equiv y) :
    eqVal τ x.toBName = eqVal τ y.toBName :=
  eqVal_eq_of_eqVal_eq_top (eqVal_self τ) (eqVal_toBName_of_equiv h)

/-- Inequivalent pre-sets give disjoint Boolean equalities with a name `τ`: `τ` cannot equal both
canonical names at once. -/
theorem disjoint_eqVal_toBName_of_not_equiv (τ : BName.{v, w} B) (h : ¬x.Equiv y) :
    Disjoint (eqVal τ x.toBName) (eqVal τ y.toBName) := by
  rw [disjoint_iff_inf_le, eqVal_comm τ]
  exact (eqVal_trans _ τ _).trans (eqVal_toBName_of_not_equiv h).le

/-- The Boolean equalities of a name `τ` with the canonical names of two pre-sets are equal or
disjoint. -/
theorem eqVal_toBName_eq_or_disjoint (τ : BName.{v, w} B) (x y : PSet.{w}) :
    eqVal τ x.toBName = eqVal τ y.toBName ∨ Disjoint (eqVal τ x.toBName) (eqVal τ y.toBName) :=
  (em (x.Equiv y)).imp (eqVal_toBName_eq_of_equiv τ) (disjoint_eqVal_toBName_of_not_equiv τ)

/-- Membership of a name `τ` in canonical names is monotone in the pre-set. -/
theorem memVal_toBName_mono (τ : BName.{v, w} B) (h : x ⊆ y) :
    memVal τ x.toBName ≤ memVal τ y.toBName := by
  rw [memVal_toBName_eq_iSup, memVal_toBName_eq_iSup]
  refine iSup_le fun a ↦ ?_
  obtain ⟨a', ha'⟩ := h a
  exact le_iSup_of_le a' (eqVal_toBName_eq_of_equiv τ ha').le

end Frame

/-! ### Valuations -/

/-- The valuation of a name at a set `U` of truth values: the pre-set of the valuations of the
children whose weight lies in `U`. -/
def val : BName.{v, w} B → Set B → PSet.{w}
  | mk _ c wt, U => ⟨{i // wt i ∈ U}, fun i ↦ val (c i.val) U⟩

@[simp]
theorem val_mk (ι : Type w) (c : ι → BName.{v, w} B) (wt : ι → B) (U : Set B) :
    (mk ι c wt).val U = ⟨{i // wt i ∈ U}, fun i ↦ (c i.val).val U⟩ := by
  rw [val]

/-- The valuation of `x` at `U` is the pre-set of the valuations of the children of `x` whose
weight lies in `U`. -/
theorem val_def (x : BName.{v, w} B) (U : Set B) :
    x.val U = ⟨{i : x.Index // x.weight i ∈ U}, fun i ↦ (x.child i.val).val U⟩ := by
  cases x
  exact val_mk _ _ _ _

/-- A pre-set belongs to the valuation of `x` exactly when it is equivalent to the valuation of
a child of `x` whose weight lies in `U`. -/
theorem mem_val_iff {x : BName.{v, w} B} {U : Set B} {z : PSet.{w}} :
    z ∈ x.val U ↔ ∃ i, x.weight i ∈ U ∧ z.Equiv ((x.child i).val U) := by
  cases x
  simp only [val_mk, PSet.mem_def, Subtype.exists, exists_prop]
  -- The two sides differ only in the index type of the bound variable, written `ι` on the left
  -- and `(mk ι c wt).Index` on the right, which reduces to `ι` (`index_mk`).
  exact Iff.rfl

/-- The valuation of `x` at `U` is a subset of a pre-set `z` exactly when the valuation of each
child of `x` whose weight lies in `U` is a member of `z`. -/
theorem val_subset_iff {x : BName.{v, w} B} {U : Set B} {z : PSet.{w}} :
    x.val U ⊆ z ↔ ∀ i, x.weight i ∈ U → (x.child i).val U ∈ z := by
  simp only [PSet.subset_iff, mem_val_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi, .refl _⟩, fun h _ ⟨i, hi, hw⟩ ↦ (PSet.Mem.congr_left hw).2 (h i hi)⟩

/-- **Rank bound for valuations.** The valuation of a name at any set of truth values has rank at
most the rank of the name: it keeps some of the children, valued recursively. This is the rank
estimate for the valuations of `P`-names in Kunen (1980), Chapter VII, §2, transposed to
Boolean-weighted names. -/
theorem rank_val_le (x : BName.{v, w} B) (U : Set B) : (x.val U).rank ≤ x.rank := by
  induction x with
  | mk ι c wt ih =>
    refine PSet.rank_le_iff.2 fun z hz ↦ ?_
    obtain ⟨i, -, hz⟩ := mem_val_iff.1 hz
    rw [PSet.rank_congr hz]
    exact (ih i).trans_lt (rank_child_lt (mk ι c wt) i)

/-- The canonical name of a pre-set has the rank of the pre-set: its children are the canonical
names of the members. -/
@[simp]
theorem rank_toBName [Top B] (x : PSet.{w}) : (x.toBName : BName.{v, w} B).rank = x.rank := by
  induction x with
  | mk α A ih => simp only [PSet.toBName_mk, rank_mk, ih, PSet.rank]

end TauCeti.Forcing.BName

namespace PSet

variable {B : Type v}

/-- The valuation of the canonical name `x.toBName` at a set of truth values containing `⊤` is
equivalent to `x`. -/
@[simp]
theorem toBName_val_equiv [Top B] (x : PSet.{w}) {U : Set B} (hU : ⊤ ∈ U) :
    ((x.toBName : BName.{v, w} B).val U).Equiv x := by
  induction x with
  | mk α A ih =>
    rw [toBName_mk, BName.val_mk, equiv_iff]
    exact ⟨fun a ↦ ⟨a.val, ih a.val⟩, fun a ↦ ⟨⟨a, hU⟩, ih a⟩⟩

end PSet

namespace TauCeti.Forcing.BName

/-! ### The two-valued universe

In the two-element algebra `Prop`, valuation at the ultrafilter `{⊤}` identifies the
Boolean-valued universe with the universe of pre-sets. -/

/-- In the two-element algebra, Boolean equality is extensional equivalence of valuations at
`{⊤}`. -/
theorem eqVal_iff_val_equiv (x y : BName.{0, w} Prop) :
    eqVal x y ↔ (x.val {⊤}).Equiv (y.val {⊤}) := by
  induction x generalizing y with
  | mk ι cx wx ih =>
    obtain ⟨κ, cy, wy⟩ := y
    rw [eqVal_mk_mk, val_mk, val_mk, PSet.equiv_iff]
    simp [ih, iInf_Prop_eq, iSup_Prop_eq, himp_iff_imp]

/-- In the two-element algebra, Boolean membership is membership of valuations at `{⊤}`. -/
theorem memVal_iff_val_mem (x y : BName.{0, w} Prop) :
    memVal x y ↔ x.val {⊤} ∈ y.val {⊤} := by
  obtain ⟨κ, cy, wy⟩ := y
  rw [memVal_mk, val_mk, PSet.mem_def]
  simp [eqVal_iff_val_equiv, iSup_Prop_eq]

/-- In the two-element algebra, every name is Boolean-equal to the canonical name of its
valuation at `{⊤}`. -/
theorem eqVal_toBName_val (x : BName.{0, w} Prop) : eqVal (x.val {⊤}).toBName x := by
  rw [eqVal_iff_val_equiv]
  exact PSet.toBName_val_equiv _ rfl

/-! ### The set denoted by a two-valued name -/

/-- The set denoted by a name over the two-element algebra: the class of its valuation at the
ultrafilter `{⊤}`. -/
def toZFSet (x : BName.{0, w} Prop) : ZFSet.{w} :=
  ZFSet.mk (x.val {⊤})

theorem toZFSet_def (x : BName.{0, w} Prop) : x.toZFSet = ZFSet.mk (x.val {⊤}) :=
  (rfl)

/-- Two two-valued names denote the same set exactly when they are Boolean-equal. -/
@[simp]
theorem toZFSet_eq_toZFSet_iff {x y : BName.{0, w} Prop} : x.toZFSet = y.toZFSet ↔ eqVal x y := by
  rw [toZFSet_def, toZFSet_def, ZFSet.eq, eqVal_iff_val_equiv]

/-- The set denoted by one two-valued name is a member of the set denoted by another exactly when
the first name is a Boolean member of the second. -/
@[simp]
theorem toZFSet_mem_toZFSet_iff {x y : BName.{0, w} Prop} :
    x.toZFSet ∈ y.toZFSet ↔ memVal x y := by
  rw [toZFSet_def, toZFSet_def, ZFSet.mk_mem_iff, memVal_iff_val_mem]

end TauCeti.Forcing.BName

namespace PSet

/-- The canonical name of a pre-set denotes the set it represents. -/
@[simp]
theorem toZFSet_toBName (x : PSet.{w}) : (x.toBName : BName.{0, w} Prop).toZFSet = ZFSet.mk x :=
  ZFSet.sound (x.toBName_val_equiv (Set.mem_singleton _))

end PSet

namespace TauCeti.Forcing.BName

/-- Choosing a representing pre-set and taking its canonical name is a right inverse of
`TauCeti.Forcing.BName.toZFSet`: it names every set. -/
theorem rightInverse_toBName_out :
    Function.RightInverse (fun z : ZFSet.{w} ↦ (z.out.toBName : BName.{0, w} Prop)) toZFSet :=
  fun z ↦ by rw [PSet.toZFSet_toBName, ZFSet.mk_out]

/-- A domain of two-valued names containing the canonical names of all pre-sets denotes every
set. -/
theorem surjOn_toZFSet {D : Set (BName.{0, w} Prop)} (hD : Set.range PSet.toBName ⊆ D) :
    Set.SurjOn toZFSet D Set.univ := fun z _ ↦
  ⟨_, hD (Set.mem_range_self _), rightInverse_toBName_out z⟩

theorem toZFSet_surjective : Function.Surjective (toZFSet : BName.{0, w} Prop → ZFSet.{w}) :=
  rightInverse_toBName_out.surjective

end TauCeti.Forcing.BName
