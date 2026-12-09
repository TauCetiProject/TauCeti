/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finmap
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite partial functions as forcing conditions

A **finite partial function** with values in `β : ι → Type v` assigns a value in `β i` to each
coordinate `i` of a finite domain. Ordered by reverse extension, finite partial functions form a
forcing poset; Cohen forcing is the case `β := fun _ : ℕ => Bool`.

Following the forcing convention, smaller conditions are stronger: `q ≤ p` means that every entry
of `p` is an entry of `q`, so `q` decides every coordinate that `p` decides, in the same way. The
empty condition decides nothing and is the weakest condition `⊤`. The order and `⊤` are defined
from the entries of the underlying finite map, and need no decidable equality on `ι`.

Conditions wrap Mathlib's `Finmap`, so the forcing order is an instance on the wrapper and not on
`Finmap` itself. Inserting a value at a coordinate replaces any value already there, so insertion
strengthens a condition only when the coordinate is fresh or the value agrees.

Two conditions **agree** when they assign the same value at every coordinate both decide. They
have a common strengthening exactly when they agree. Their left-biased union strengthens the left
condition always, and is the greatest lower bound of an agreeing pair; a conflicting pair has no
common lower bound at all.

## Main definitions

* `TauCeti.Forcing.FinitePartialFunction β`: finite partial functions with values in `β`.
* `TauCeti.Forcing.FinitePartialFunction.lookup`, `keys`, `insert` and `union`: the value at a
  coordinate, the finite domain, insertion at one coordinate, and the left-biased union.
* `TauCeti.Forcing.FinitePartialFunction.Agree`: agreement on the common domain.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.instPartialOrder` and `instOrderTop`: the forcing order,
  with the empty condition as `⊤`; `le_def` describes it by lookups.
* `TauCeti.Forcing.FinitePartialFunction.insert_le_self_iff`: insertion at a coordinate
  strengthens a condition exactly when the coordinate is fresh or the value agrees.
* `TauCeti.Forcing.FinitePartialFunction.le_union_iff`: the union of agreeing conditions is their
  greatest lower bound.
* `TauCeti.Forcing.FinitePartialFunction.exists_lookup_eq_none`: over an infinite index type, every
  condition leaves some coordinate undecided.
* `TauCeti.Forcing.FinitePartialFunction.exists_le_le_iff_agree`: two conditions have a common
  strengthening exactly when they agree.

## References

* Ported from `cameronfreer/forcing` at commit `5d77761d`, `Forcing/FinitePartialFunction.lean`.
* Divergences from that source: the order is lifted from the entries of the finite map, so the
  order, `⊤`, agreement and compatibility need no decidable equality; extensionality is stated by
  lookups; there is no membership instance, the domain being `keys`; the universal property of
  the union and the domain lemmas are added; the common strengthening is stated directly as
  `∃ r, r ≤ p ∧ r ≤ q`, without the source's compatibility predicate.
-/

public section

universe u v

namespace TauCeti.Forcing

/-- A **finite partial function**: an assignment of a value in `β i` to each coordinate `i` of a
finite domain, as a forcing condition. -/
structure FinitePartialFunction {ι : Type u} (β : ι → Type v) where
  /-- The underlying finite map. -/
  toFinmap : Finmap β

namespace FinitePartialFunction

variable {ι : Type u} {β : ι → Type v}
variable {p q r : FinitePartialFunction β} {i j : ι} {b : β i}

/-! ### The forcing order -/

/-- The **forcing order**, reverse extension: `q ≤ p` when every entry of `p` is an entry of `q`. -/
instance instPartialOrder : PartialOrder (FinitePartialFunction β) :=
  PartialOrder.lift (fun p => OrderDual.toDual p.toFinmap.entries) fun p q h => by
    cases p; cases q
    exact congrArg _ (Finmap.ext (OrderDual.toDual.injective h))

/-- The forcing order is reverse inclusion of the entries of the finite maps. -/
theorem le_iff_entries : q ≤ p ↔ p.toFinmap.entries ≤ q.toFinmap.entries :=
  Iff.rfl

/-- The empty condition, deciding nothing. -/
instance : EmptyCollection (FinitePartialFunction β) :=
  ⟨⟨∅⟩⟩

/-- The empty condition wraps the empty finite map. -/
@[simp]
theorem toFinmap_empty : (∅ : FinitePartialFunction β).toFinmap = ∅ :=
  rfl

/-- The empty condition is the weakest condition `⊤`: every condition strengthens it. -/
instance instOrderTop : OrderTop (FinitePartialFunction β) where
  top := ∅
  le_top p := le_iff_entries.2 (Multiset.zero_le p.toFinmap.entries)

/-- The weakest condition is the empty one. -/
theorem top_eq_empty : (⊤ : FinitePartialFunction β) = ∅ :=
  rfl

/-- The finite set of coordinates a condition decides. -/
def keys (p : FinitePartialFunction β) : Finset ι :=
  p.toFinmap.keys

/-- The domain of a wrapped finite map is the domain of the map. -/
@[simp]
theorem keys_mk (m : Finmap β) : (⟨m⟩ : FinitePartialFunction β).keys = m.keys :=
  (rfl)

/-- The empty condition decides no coordinate. -/
@[simp]
theorem keys_empty : (∅ : FinitePartialFunction β).keys = ∅ :=
  Finmap.keys_empty

/-- The weakest condition decides no coordinate. -/
@[simp]
theorem keys_top : (⊤ : FinitePartialFunction β).keys = ∅ :=
  keys_empty

/-- **Finite domain.** Over an infinite index type, every condition leaves some coordinate out of
its domain. -/
theorem exists_notMem_keys [Infinite ι] (p : FinitePartialFunction β) : ∃ i, i ∉ p.keys :=
  Infinite.exists_notMem_finset p.keys

/-! ### Lookup -/

section Lookup

variable [DecidableEq ι]

/-- The value a condition assigns to a coordinate, if it decides it. -/
def lookup (p : FinitePartialFunction β) (i : ι) : Option (β i) :=
  p.toFinmap.lookup i

/-- The lookup of a wrapped finite map is the lookup of the map. -/
@[simp]
theorem lookup_mk (m : Finmap β) (i : ι) : (⟨m⟩ : FinitePartialFunction β).lookup i = m.lookup i :=
  (rfl)

/-- A condition assigns `b` to `i` exactly when `⟨i, b⟩` is an entry of its finite map. -/
theorem lookup_eq_some_iff : p.lookup i = some b ↔ (⟨i, b⟩ : Σ i, β i) ∈ p.toFinmap.entries := by
  rw [lookup]
  exact Finmap.lookup_eq_some_iff

/-- **Extensionality.** Conditions with the same lookups are equal. -/
@[ext (iff := false)]
theorem ext (h : ∀ i, p.lookup i = q.lookup i) : p = q := by
  cases p; cases q
  exact congrArg _ (Finmap.ext_lookup h)

/-- A condition decides a coordinate exactly when it assigns it a value. -/
theorem mem_keys : i ∈ p.keys ↔ (p.lookup i).isSome := by
  rw [keys, lookup, Finmap.mem_keys]
  exact Finmap.lookup_isSome.symm

/-- A condition decides a coordinate exactly when it assigns it some value. -/
theorem mem_keys_iff_exists : i ∈ p.keys ↔ ∃ b, p.lookup i = some b :=
  mem_keys.trans Option.isSome_iff_exists

/-- A condition leaves a coordinate undecided exactly when the coordinate is not in its domain. -/
@[grind =]
theorem lookup_eq_none_iff : p.lookup i = none ↔ i ∉ p.keys := by
  rw [mem_keys]
  cases p.lookup i <;> simp

/-- The empty condition decides no coordinate. -/
@[simp, grind =]
theorem lookup_empty : (∅ : FinitePartialFunction β).lookup i = none := by
  rw [lookup, toFinmap_empty]
  exact Finmap.lookup_empty i

/-- The weakest condition decides no coordinate. -/
@[simp]
theorem lookup_top : (⊤ : FinitePartialFunction β).lookup i = none :=
  lookup_empty

/-- The forcing order by lookups: `q ≤ p` means that `q` decides every coordinate that `p`
decides, in the same way. -/
theorem le_def : q ≤ p ↔ ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → q.lookup i = some b := by
  rw [le_iff_entries, Multiset.le_iff_subset p.toFinmap.nodup_entries]
  refine ⟨fun h i b hb => lookup_eq_some_iff.2 (h (lookup_eq_some_iff.1 hb)), fun h x hx => ?_⟩
  exact lookup_eq_some_iff.1 (h (i := x.1) (lookup_eq_some_iff.2 hx))

/-! ### Insertion -/

/-- **Insert** a value at one coordinate, replacing any value already there. This strengthens the
condition only when the coordinate is fresh or the value agrees (`insert_le_self_iff`). -/
def insert (p : FinitePartialFunction β) (i : ι) (b : β i) : FinitePartialFunction β :=
  ⟨p.toFinmap.insert i b⟩

/-- Insertion into a condition is insertion into its finite map. -/
@[simp]
theorem toFinmap_insert : (p.insert i b).toFinmap = p.toFinmap.insert i b :=
  (rfl)

/-- Insertion assigns the given value to the coordinate. -/
@[simp, grind =]
theorem lookup_insert_self : (p.insert i b).lookup i = some b := by
  rw [lookup, toFinmap_insert]
  exact Finmap.lookup_insert _

/-- Insertion leaves the other coordinates unchanged. -/
@[simp, grind =]
theorem lookup_insert_of_ne (h : j ≠ i) : (p.insert i b).lookup j = p.lookup j := by
  rw [lookup, toFinmap_insert]
  exact Finmap.lookup_insert_of_ne _ h

/-- Insertion adds the coordinate to the domain. -/
@[simp, grind =]
theorem keys_insert : (p.insert i b).keys = Insert.insert i p.keys := by
  ext j
  simp only [keys, toFinmap_insert, Finmap.mem_keys, Finmap.mem_insert, Finset.mem_insert]

/-- **Insertion at a coordinate** strengthens a condition exactly when the coordinate is fresh or
the value agrees. -/
theorem insert_le_self_iff : p.insert i b ≤ p ↔ p.lookup i = none ∨ p.lookup i = some b := by
  rw [le_def]
  refine ⟨fun h => ?_, fun h j c hj => ?_⟩
  · cases hp : p.lookup i with
    | none => exact Or.inl rfl
    | some b' =>
      have h1 := h hp
      rw [lookup_insert_self] at h1
      exact Or.inr h1.symm
  · rcases eq_or_ne j i with rfl | hne
    · rcases h with h | h
      · simp [h] at hj
      · rw [lookup_insert_self]
        exact h.symm.trans hj
    · rwa [lookup_insert_of_ne hne]

/-- Inserting at a fresh coordinate strengthens a condition. -/
theorem insert_le_self_of_notMem (h : i ∉ p.keys) : p.insert i b ≤ p :=
  insert_le_self_iff.2 (Or.inl (lookup_eq_none_iff.2 h))

/-- A condition strengthens an insertion at a fresh coordinate exactly when it strengthens the
original condition and takes the inserted value there. -/
theorem le_insert_iff_of_notMem (h : i ∉ p.keys) :
    r ≤ p.insert i b ↔ r ≤ p ∧ r.lookup i = some b := by
  refine ⟨fun hr => ⟨hr.trans (insert_le_self_of_notMem h), le_def.1 hr lookup_insert_self⟩,
    fun ⟨hrp, hri⟩ => le_def.2 fun j c hj => ?_⟩
  rcases eq_or_ne j i with rfl | hne
  · rw [lookup_insert_self] at hj
    exact Option.some.inj hj ▸ hri
  · exact le_def.1 hrp (by rwa [lookup_insert_of_ne hne] at hj)

/-- **Finite domain.** Over an infinite index type, every condition leaves some coordinate
undecided. -/
theorem exists_lookup_eq_none [Infinite ι] (p : FinitePartialFunction β) :
    ∃ i, p.lookup i = none :=
  let ⟨i, hi⟩ := exists_notMem_keys p
  ⟨i, lookup_eq_none_iff.2 hi⟩

end Lookup

/-- A stronger condition decides every coordinate the weaker one decides. -/
theorem keys_anti (h : q ≤ p) : p.keys ⊆ q.keys := fun i hi => by
  classical
  obtain ⟨b, hb⟩ := mem_keys_iff_exists.1 hi
  exact mem_keys_iff_exists.2 ⟨b, le_def.1 h hb⟩

/-! ### Agreement and union -/

/-- Two conditions **agree** when they assign the same value at every coordinate both decide. -/
def Agree (p q : FinitePartialFunction β) : Prop :=
  ∀ ⦃i⦄ ⦃b b' : β i⦄, (⟨i, b⟩ : Σ i, β i) ∈ p.toFinmap.entries →
    (⟨i, b'⟩ : Σ i, β i) ∈ q.toFinmap.entries → b = b'

/-- Agreement is symmetric. -/
theorem Agree.symm (h : p.Agree q) : q.Agree p :=
  fun _ _ _ hq hp => (h hp hq).symm

/-- Agreement by lookups. -/
theorem agree_iff [DecidableEq ι] : p.Agree q ↔
    ∀ ⦃i⦄ ⦃b b' : β i⦄, p.lookup i = some b → q.lookup i = some b' → b = b' := by
  simp only [Agree, lookup_eq_some_iff]

/-- Agreement on the common domain: two conditions agree exactly when they have the same lookup at
every coordinate both decide. -/
theorem agree_iff_lookup_eq [DecidableEq ι] :
    p.Agree q ↔ ∀ ⦃i⦄, i ∈ p.keys → i ∈ q.keys → p.lookup i = q.lookup i := by
  refine agree_iff.trans ⟨fun h i hp hq => ?_, fun h i b b' hb hb' => ?_⟩
  · obtain ⟨b, hb⟩ := mem_keys_iff_exists.1 hp
    obtain ⟨b', hb'⟩ := mem_keys_iff_exists.1 hq
    rw [hb, hb', h hb hb']
  · have hi := h (mem_keys_iff_exists.2 ⟨b, hb⟩) (mem_keys_iff_exists.2 ⟨b', hb'⟩)
    exact Option.some.inj (hb.symm.trans (hi.trans hb'))

section Union

variable [DecidableEq ι]

/-- The **left-biased union** of two conditions: the values of `p`, then those of `q` at the
coordinates `p` leaves undecided. -/
def union (p q : FinitePartialFunction β) : FinitePartialFunction β :=
  ⟨p.toFinmap ∪ q.toFinmap⟩

/-- The union of conditions is the union of their finite maps. -/
@[simp]
theorem toFinmap_union : (p.union q).toFinmap = p.toFinmap ∪ q.toFinmap :=
  (rfl)

/-- The domain of the union is the union of the domains. -/
@[simp, grind =]
theorem keys_union : (p.union q).keys = p.keys ∪ q.keys := by
  rw [keys, toFinmap_union, Finmap.keys_union, ← keys, ← keys]

/-- The union takes the values of `p`, and those of `q` where `p` is undecided. -/
@[simp]
theorem lookup_union_eq_some_iff :
    (p.union q).lookup i = some b ↔ p.lookup i = some b ∨ (i ∉ p.keys ∧ q.lookup i = some b) := by
  simp only [lookup, toFinmap_union, keys, Finmap.mem_keys, ← Option.mem_def]
  exact Finmap.mem_lookup_union

/-- At a coordinate the left condition decides, the union takes its value. -/
@[simp, grind =]
theorem lookup_union_of_mem (h : i ∈ p.keys) : (p.union q).lookup i = p.lookup i := by
  rw [keys, Finmap.mem_keys] at h
  rw [lookup, toFinmap_union]
  exact Finmap.lookup_union_left h

/-- At a coordinate the left condition leaves undecided, the union takes the right value. -/
@[simp, grind =]
theorem lookup_union_of_notMem (h : i ∉ p.keys) : (p.union q).lookup i = q.lookup i := by
  rw [keys, Finmap.mem_keys] at h
  rw [lookup, toFinmap_union]
  exact Finmap.lookup_union_right h

/-- The union strengthens its left argument. -/
theorem union_le_left (p q : FinitePartialFunction β) : p.union q ≤ p :=
  le_def.2 fun _ _ h => lookup_union_eq_some_iff.2 (Or.inl h)

/-- The union strengthens its right argument when the two conditions agree. -/
theorem union_le_right_of_agree (h : p.Agree q) : p.union q ≤ q := by
  refine le_def.2 fun i b hb => ?_
  cases hp : p.lookup i with
  | none => exact lookup_union_eq_some_iff.2 (Or.inr ⟨lookup_eq_none_iff.1 hp, hb⟩)
  | some b' => exact lookup_union_eq_some_iff.2 (Or.inl (by rw [hp, agree_iff.1 h hp hb]))

/-- Every common strengthening of two conditions strengthens their union. -/
theorem le_union (hp : r ≤ p) (hq : r ≤ q) : r ≤ p.union q :=
  le_def.2 fun _ _ hb =>
    (lookup_union_eq_some_iff.1 hb).elim (fun h => le_def.1 hp h) fun h => le_def.1 hq h.2

/-- **Greatest lower bound.** The union of agreeing conditions is their greatest lower bound. -/
theorem le_union_iff (h : p.Agree q) : r ≤ p.union q ↔ r ≤ p ∧ r ≤ q :=
  ⟨fun hr => ⟨hr.trans (union_le_left p q), hr.trans (union_le_right_of_agree h)⟩,
    fun ⟨hp, hq⟩ => le_union hp hq⟩

end Union

/-- **Compatibility is agreement.** Two conditions have a common strengthening exactly when they
agree. When they agree, their union is one (`union_le_left` and `union_le_right_of_agree`). -/
theorem exists_le_le_iff_agree : (∃ r, r ≤ p ∧ r ≤ q) ↔ p.Agree q := by
  classical
  refine ⟨fun ⟨r, hrp, hrq⟩ => agree_iff.2 fun _ _ _ hp hq =>
    Option.some.inj ((le_def.1 hrp hp).symm.trans (le_def.1 hrq hq)),
    fun h => ⟨p.union q, union_le_left p q, union_le_right_of_agree h⟩⟩

end FinitePartialFunction

end TauCeti.Forcing
