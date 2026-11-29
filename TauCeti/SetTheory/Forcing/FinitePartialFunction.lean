/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finmap
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite partial functions as forcing conditions

A **finite partial function** with values in `β : ι → Type v` is a finite partial section of `β`:
a finite amount of information about a total section. Ordered by reverse extension, finite partial
functions are the conditions of the finite-condition forcing notions. Cohen forcing is the case
`β := fun _ : ℕ => Bool`.

Following the forcing convention, smaller conditions are stronger: `q ≤ p` means that `q` decides
every coordinate that `p` decides, in the same way. The empty condition decides nothing and is the
weakest condition `⊤`.

Conditions wrap Mathlib's `Finmap`, so the forcing order is an instance on the wrapper and not on
`Finmap` itself. Two conditions **agree** when they assign the same value at every coordinate both
decide. They have a common strengthening exactly when they agree, and the left-biased union is
then one. The union exists for any two conditions but strengthens the second only when they agree,
so it is not a lattice meet.

## Main definitions

* `TauCeti.Forcing.FinitePartialFunction β`: finite partial sections of `β`.
* `TauCeti.Forcing.FinitePartialFunction.lookup`, `keys`, `insert` and `union`: the value at a
  coordinate, the finite domain, extension at one coordinate, and the left-biased union.
* `TauCeti.Forcing.FinitePartialFunction.Agree`: agreement on the common domain.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.instPartialOrder` and `instOrderTop`: the forcing order,
  with the empty condition as `⊤`.
* `TauCeti.Forcing.FinitePartialFunction.insert_le_iff`: extension at a coordinate strengthens a
  condition exactly when the coordinate is fresh or the value agrees.
* `TauCeti.Forcing.FinitePartialFunction.exists_lookup_eq_none`: over an infinite index type, every
  condition leaves some coordinate undecided.
* `TauCeti.Forcing.FinitePartialFunction.exists_le_le_iff_agree`: two conditions have a common
  strengthening exactly when they agree.

## References

* Ported from `cameronfreer/forcing` at commit `5d77761d`, `Forcing/FinitePartialFunction.lean`.
* Divergences from that source: no membership instance, the domain being `keys`; the common
  strengthening is stated directly as `∃ r, r ≤ p ∧ r ≤ q`, without the source's compatibility
  predicate.
-/

public section

universe u v

namespace TauCeti.Forcing

/-- A **finite partial function**: a finite partial section of `β`, as a forcing condition. -/
@[ext]
structure FinitePartialFunction {ι : Type u} (β : ι → Type v) where
  /-- The underlying finite map. -/
  toFinmap : Finmap β

namespace FinitePartialFunction

variable {ι : Type u} {β : ι → Type v} [DecidableEq ι]
variable {p q : FinitePartialFunction β} {i j : ι} {b : β i}

/-- The value a condition assigns to a coordinate, if it decides it. -/
def lookup (p : FinitePartialFunction β) (i : ι) : Option (β i) :=
  p.toFinmap.lookup i

omit [DecidableEq ι] in
/-- The finite set of coordinates a condition decides. -/
def keys (p : FinitePartialFunction β) : Finset ι :=
  p.toFinmap.keys

/-- A condition decides a coordinate exactly when it assigns it a value. -/
theorem mem_keys : i ∈ p.keys ↔ (p.lookup i).isSome := by
  rw [keys, Finmap.mem_keys, lookup, Finmap.lookup_isSome]

/-- A condition leaves a coordinate undecided exactly when the coordinate is not in its domain. -/
theorem lookup_eq_none_iff : p.lookup i = none ↔ i ∉ p.keys := by
  rw [keys, Finmap.mem_keys, lookup, Finmap.lookup_eq_none]

/-- Conditions are determined by their values. -/
theorem ext_lookup (h : ∀ i, p.lookup i = q.lookup i) : p = q :=
  FinitePartialFunction.ext (Finmap.ext_lookup h)

/-- The empty condition, deciding nothing. -/
instance : EmptyCollection (FinitePartialFunction β) :=
  ⟨⟨∅⟩⟩

/-- The empty condition decides no coordinate. -/
@[simp]
theorem lookup_empty : (∅ : FinitePartialFunction β).lookup i = none :=
  Finmap.lookup_empty i

/-- Decide one coordinate. This strengthens the condition only when the coordinate is fresh or
the value agrees (`insert_le_iff`). -/
def insert (p : FinitePartialFunction β) (i : ι) (b : β i) : FinitePartialFunction β :=
  ⟨p.toFinmap.insert i b⟩

/-- Deciding a coordinate assigns it the given value. -/
@[simp]
theorem lookup_insert_self : (p.insert i b).lookup i = some b :=
  Finmap.lookup_insert _

/-- Deciding a coordinate leaves the other coordinates unchanged. -/
@[simp]
theorem lookup_insert_of_ne (h : j ≠ i) : (p.insert i b).lookup j = p.lookup j :=
  Finmap.lookup_insert_of_ne _ h

/-- The **forcing order**, reverse extension: `q ≤ p` means that `q` decides every coordinate that
`p` decides, in the same way. -/
instance instPartialOrder : PartialOrder (FinitePartialFunction β) where
  le q p := ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → q.lookup i = some b
  le_refl _ _ _ h := h
  le_trans _ _ _ hab hbc _ _ h := hab (hbc h)
  le_antisymm _ _ hpq hqp :=
    ext_lookup fun _ => Option.ext fun _ => ⟨fun h => hqp h, fun h => hpq h⟩

/-- Unfolding lemma for the forcing order. -/
theorem le_def : q ≤ p ↔ ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → q.lookup i = some b :=
  Iff.rfl

/-- The empty condition is the weakest condition `⊤`: every condition strengthens it. -/
instance instOrderTop : OrderTop (FinitePartialFunction β) where
  top := ∅
  le_top _ _ _ h := by simp at h

/-- The weakest condition is the empty one. -/
@[simp]
theorem top_eq_empty : (⊤ : FinitePartialFunction β) = ∅ :=
  rfl

/-- **Extension at a coordinate** strengthens a condition exactly when the coordinate is fresh or
the value agrees. -/
theorem insert_le_iff : p.insert i b ≤ p ↔ p.lookup i = none ∨ p.lookup i = some b := by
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

/-- Deciding a fresh coordinate strengthens a condition. -/
theorem insert_le_of_notMem (h : i ∉ p.keys) : p.insert i b ≤ p :=
  insert_le_iff.2 (Or.inl (lookup_eq_none_iff.2 h))

/-- **Finite domain.** Over an infinite index type, every condition leaves some coordinate
undecided. -/
theorem exists_lookup_eq_none [Infinite ι] (p : FinitePartialFunction β) :
    ∃ i, p.lookup i = none := by
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset p.keys
  exact ⟨i, lookup_eq_none_iff.2 hi⟩

/-- Two conditions **agree** when they assign the same value at every coordinate both decide. -/
def Agree (p q : FinitePartialFunction β) : Prop :=
  ∀ ⦃i⦄ ⦃b b' : β i⦄, p.lookup i = some b → q.lookup i = some b' → b = b'

/-- Unfolding lemma for `Agree`. -/
theorem agree_iff : p.Agree q ↔
    ∀ ⦃i⦄ ⦃b b' : β i⦄, p.lookup i = some b → q.lookup i = some b' → b = b' :=
  Iff.rfl

/-- Agreement is symmetric. -/
theorem Agree.symm (h : p.Agree q) : q.Agree p :=
  fun _ _ _ hq hp => (h hp hq).symm

/-- The **left-biased union** of two conditions: the values of `p`, then those of `q` at the
coordinates `p` leaves undecided. It strengthens `p` always and `q` when the two agree; it is not a
lattice meet. -/
def union (p q : FinitePartialFunction β) : FinitePartialFunction β :=
  ⟨p.toFinmap ∪ q.toFinmap⟩

/-- The union takes the values of `p`, and those of `q` where `p` is undecided. -/
theorem lookup_union_eq_some_iff :
    (p.union q).lookup i = some b ↔ p.lookup i = some b ∨ (i ∉ p.keys ∧ q.lookup i = some b) := by
  rw [keys, Finmap.mem_keys]
  exact Finmap.mem_lookup_union

/-- The union strengthens its left argument. -/
theorem union_le_left (p q : FinitePartialFunction β) : p.union q ≤ p :=
  fun _ _ h => lookup_union_eq_some_iff.2 (Or.inl h)

/-- The union strengthens its right argument when the two conditions agree. -/
theorem union_le_right (h : p.Agree q) : p.union q ≤ q := by
  intro i b hb
  cases hp : p.lookup i with
  | none => exact lookup_union_eq_some_iff.2 (Or.inr ⟨lookup_eq_none_iff.1 hp, hb⟩)
  | some b' => exact lookup_union_eq_some_iff.2 (Or.inl (by rw [hp, h hp hb]))

/-- **Compatibility is agreement.** Two conditions have a common strengthening exactly when they
agree, and their union is then one. -/
theorem exists_le_le_iff_agree : (∃ r, r ≤ p ∧ r ≤ q) ↔ p.Agree q :=
  ⟨fun ⟨_, hrp, hrq⟩ _ _ _ hp hq => Option.some.inj ((hrp hp).symm.trans (hrq hq)),
    fun h => ⟨p.union q, union_le_left p q, union_le_right h⟩⟩

end FinitePartialFunction

end TauCeti.Forcing
