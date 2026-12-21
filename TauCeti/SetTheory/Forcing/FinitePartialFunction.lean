/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer, The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finmap
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic
public import TauCeti.SetTheory.Forcing.Atomless
import TauCeti.Data.Finmap
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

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

Every condition has two incompatible strengthenings, so that the forcing notion is atomless,
exactly when infinitely many coordinates have at least two possible values. Conditions transport
along an injective map of coordinates and maps of values. Bijections of the values at each
coordinate, and equivalences of the coordinates when the values lie in a fixed type, act by order
isomorphisms: for Cohen forcing these are the flips of values at a set of coordinates and the
permutations of the coordinates.

## Main definitions

* `TauCeti.Forcing.FinitePartialFunction β`: finite partial functions with values in `β`.
* `TauCeti.Forcing.FinitePartialFunction.lookup`, `keys`, `insert` and `union`: the value at a
  coordinate, the finite domain, insertion at one coordinate, and the left-biased union.
* `TauCeti.Forcing.FinitePartialFunction.Agree`: agreement on the common domain.
* `TauCeti.Forcing.FinitePartialFunction.map`: transport along an injective map of coordinates
  and maps of values.
* `TauCeti.Forcing.FinitePartialFunction.congrRight` and `congrLeft`: the actions of bijections
  of the values and of equivalences of the coordinates, as order isomorphisms.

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
* `TauCeti.Forcing.FinitePartialFunction.exists_keys_eq_iff`: the finite sets of coordinates which
  are domains of conditions.
* `TauCeti.Forcing.FinitePartialFunction.isAtomless_iff`: the conditions form an atomless
  preorder, every condition having two incompatible strengthenings, exactly when infinitely many
  coordinates have two values.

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

/-- Over countably many coordinates, each with countably many values, there are countably many
finite partial functions. -/
instance [Countable ι] [∀ i, Countable (β i)] : Countable (FinitePartialFunction β) :=
  Function.Injective.countable (f := fun p : FinitePartialFunction β ↦ p.toFinmap.entries)
    fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ (Finmap.ext h)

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

/-- At a coordinate the right condition leaves undecided, the union takes the left value. -/
@[simp, grind =]
theorem lookup_union_of_notMem_right (h : i ∉ q.keys) : (p.union q).lookup i = p.lookup i := by
  rw [keys, Finmap.mem_keys] at h
  rw [lookup, toFinmap_union]
  exact Finmap.lookup_union_left_of_not_in h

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

section Union

variable [DecidableEq ι]

/-- The union of a condition with a weaker condition is the stronger condition itself. -/
theorem union_eq_left_of_le (h : p ≤ q) : p.union q = p :=
  le_antisymm (union_le_left p q) (le_union le_rfl h)

/-- The union of a condition with a stronger condition is the stronger condition itself. -/
theorem union_eq_right_of_le (h : q ≤ p) : p.union q = q :=
  le_antisymm (union_le_right_of_agree (exists_le_le_iff_agree.1 ⟨q, h, le_rfl⟩))
    (le_union h le_rfl)

end Union

/-! ### Domains -/

/-- **Prescribed domains.** A finite set of coordinates is the domain of some condition exactly
when every coordinate in it has a possible value. -/
theorem exists_keys_eq_iff (s : Finset ι) :
    (∃ p : FinitePartialFunction β, p.keys = s) ↔ ∀ i ∈ s, Nonempty (β i) := by
  classical
  refine ⟨fun ⟨p, hp⟩ i hi => ⟨(p.lookup i).get (mem_keys.1 (hp ▸ hi))⟩, fun h => ?_⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, keys_top⟩
  | insert i s _ ih =>
    obtain ⟨p, hp⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨b⟩ := h i (Finset.mem_insert_self i s)
    exact ⟨p.insert i b, by rw [keys_insert, hp]⟩

/-! ### Atomlessness -/

/-- **Atomlessness.** Every condition has two incompatible strengthenings exactly when infinitely
many coordinates have at least two possible values. In particular, finite partial functions from
an infinite set to `Bool` form an atomless forcing notion. -/
theorem isAtomless_iff :
    IsAtomless (FinitePartialFunction β) ↔ {i | Nontrivial (β i)}.Infinite := by
  classical
  rw [TauCeti.Forcing.isAtomless_iff]
  refine ⟨fun h hfin => ?_, fun h p => ?_⟩
  · -- A condition deciding the finitely many coordinates with two values has only compatible
    -- strengthenings: they agree there with it, and elsewhere there is only one value.
    obtain ⟨p, hp⟩ := (exists_keys_eq_iff hfin.toFinset).2 fun i hi =>
      (hfin.mem_toFinset.1 hi : Nontrivial (β i)).to_nonempty
    obtain ⟨q, hq, r, hr, hqr⟩ := h p
    refine hqr (exists_le_le_iff_agree.2 (agree_iff.2 fun i b b' hb hb' => ?_))
    by_cases hi : Nontrivial (β i)
    · have hc := Option.eq_some_of_isSome (mem_keys.1 (hp ▸ hfin.mem_toFinset.2 hi))
      rw [le_def.1 hq hc] at hb
      rw [le_def.1 hr hc] at hb'
      exact (Option.some.inj hb).symm.trans (Option.some.inj hb')
    · exact (not_nontrivial_iff_subsingleton.1 hi).elim b b'
  · -- Two different values at a fresh coordinate with two values give incompatible strengthenings.
    obtain ⟨i, hi, hip⟩ := (h.sdiff p.keys.finite_toSet).nonempty
    have : Nontrivial (β i) := hi
    obtain ⟨b, b', hbb'⟩ := exists_pair_ne (β i)
    refine ⟨p.insert i b, insert_le_self_of_notMem hip, p.insert i b',
      insert_le_self_of_notMem hip, fun hs => hbb' ?_⟩
    exact agree_iff.1 (exists_le_le_iff_agree.1 hs) lookup_insert_self lookup_insert_self

/-! ### Transport along coordinates and values -/

section Map

variable {ι' : Type*} {β' : ι' → Type*} {γ : ι → Type*}

/-- Transport a condition along an injective map `f` of coordinates, applying `g i` to the value
at each coordinate `i`: the image assigns `g i b` to `f i` when the condition assigns `b` to `i`,
and leaves the coordinates outside the range of `f` undecided. -/
def map (f : ι ↪ ι') (g : ∀ i, β i → β' (f i)) (p : FinitePartialFunction β) :
    FinitePartialFunction β' :=
  ⟨⟨p.toFinmap.entries.map (Sigma.map f g), p.toFinmap.nodupKeys.map_sigmaMap f.injective g⟩⟩

variable (f : ι ↪ ι') (g : ∀ i, β i → β' (f i))

/-- The entries of a transported condition are the transported entries. -/
@[simp]
theorem entries_toFinmap_map (p : FinitePartialFunction β) :
    (p.map f g).toFinmap.entries = p.toFinmap.entries.map (Sigma.map f g) :=
  (rfl)

/-- Transport decides the images of the coordinates the condition decides. -/
@[simp]
theorem keys_map (p : FinitePartialFunction β) : (p.map f g).keys = p.keys.map f :=
  Finset.val_injective (Multiset.keys_map_sigmaMap f g p.toFinmap.entries)

/-- Transport maps the value at each coordinate. -/
@[simp]
theorem lookup_map_apply [DecidableEq ι] [DecidableEq ι'] (p : FinitePartialFunction β) (i : ι) :
    (p.map f g).lookup (f i) = (p.lookup i).map (g i) := by
  refine Option.ext fun c => ?_
  simp only [Option.map_eq_some_iff, lookup_eq_some_iff, entries_toFinmap_map, Multiset.mem_map]
  refine ⟨fun ⟨⟨j, b⟩, hb, he⟩ => ?_, fun ⟨b, hb, he⟩ => ⟨⟨i, b⟩, hb, he ▸ rfl⟩⟩
  obtain ⟨hj, hc⟩ := Sigma.mk.inj he
  obtain rfl := f.injective hj
  exact ⟨b, hb, eq_of_heq hc⟩

/-- Transport leaves undecided every coordinate outside the range of the map of coordinates. -/
@[simp]
theorem lookup_map_eq_none_of_notMem_range [DecidableEq ι'] (p : FinitePartialFunction β) {j : ι'}
    (hj : j ∉ Set.range f) : (p.map f g).lookup j = none := by
  rw [lookup_eq_none_iff, keys_map]
  exact fun h => hj (Finset.coe_map_subset_range f p.keys h)

/-- Transport is monotone: it maps strengthenings to strengthenings. -/
theorem map_mono : Monotone (map f g) := fun _ _ h =>
  le_iff_entries.2 (Multiset.map_le_map (le_iff_entries.1 h))

/-- Transport maps the weakest condition to the weakest condition. -/
@[simp]
theorem map_top : (⊤ : FinitePartialFunction β).map f g = ⊤ :=
  (rfl)

/-- Transport along the identity of coordinates maps the value at each coordinate. -/
@[simp]
theorem lookup_map_refl [DecidableEq ι] (g : ∀ i, β i → γ i) (p : FinitePartialFunction β)
    (i : ι) : (p.map (.refl ι) g).lookup i = (p.lookup i).map (g i) :=
  lookup_map_apply (.refl ι) g p i

/-- Transport along an equivalence of coordinates, with values in a fixed type, reads the value at
a coordinate `j` from the coordinate `e.symm j`. -/
@[simp]
theorem lookup_map_toEmbedding [DecidableEq ι] [DecidableEq ι'] {α : Type*} (e : ι ≃ ι')
    (g : ∀ i, β i → α) (p : FinitePartialFunction β) (j : ι') :
    (p.map (β' := fun _ => α) e.toEmbedding g).lookup j = (p.lookup (e.symm j)).map (g _) := by
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  exact lookup_map_apply (β' := fun _ => α) e.toEmbedding g p i

/-- **The action on values.** Applying a bijection `σ i` to the value at each coordinate `i` is an
order isomorphism of conditions. For finite partial functions to `Bool`, flipping the values at a
set of coordinates is such an isomorphism. -/
def congrRight (σ : ∀ i, β i ≃ γ i) : FinitePartialFunction β ≃o FinitePartialFunction γ :=
  Equiv.toOrderIso
    { toFun := map (.refl ι) fun i => σ i
      invFun := map (.refl ι) fun i => (σ i).symm
      left_inv p := by classical exact ext fun i => by simp [Option.map_map]
      right_inv p := by classical exact ext fun i => by simp [Option.map_map] }
    (map_mono _ _) (map_mono _ _)

/-- The action on values applies the bijection at each coordinate. -/
@[simp]
theorem lookup_congrRight [DecidableEq ι] (σ : ∀ i, β i ≃ γ i) (p : FinitePartialFunction β)
    (i : ι) : (congrRight σ p).lookup i = (p.lookup i).map (σ i) :=
  lookup_map_refl _ p i

/-- The action on values does not change the domain. -/
@[simp]
theorem keys_congrRight (σ : ∀ i, β i ≃ γ i) (p : FinitePartialFunction β) :
    (congrRight σ p).keys = p.keys :=
  (keys_map _ _ p).trans Finset.map_refl

/-- The identity bijections act trivially. -/
@[simp]
theorem congrRight_refl : congrRight (fun i => Equiv.refl (β i)) = OrderIso.refl _ := by
  classical
  exact OrderIso.ext (funext fun p => ext fun i => by simp)

/-- The inverse of the action of `σ` is the action of the inverse bijections. -/
@[simp]
theorem congrRight_symm (σ : ∀ i, β i ≃ γ i) :
    (congrRight σ).symm = congrRight fun i => (σ i).symm :=
  (rfl)

/-- The action on values is compatible with composition of bijections. -/
@[simp]
theorem congrRight_trans {δ : ι → Type*} (σ : ∀ i, β i ≃ γ i) (τ : ∀ i, γ i ≃ δ i) :
    (congrRight σ).trans (congrRight τ) = congrRight fun i => (σ i).trans (τ i) := by
  classical
  exact OrderIso.ext (funext fun p => ext fun i => by simp [Option.map_map])

variable {α : Type*}

/-- **The action on coordinates.** Reindexing finite partial functions with values in a fixed type
`α` along an equivalence of coordinates is an order isomorphism of conditions. For finite partial
functions to `Bool`, permuting the coordinates is such an isomorphism. -/
def congrLeft (e : ι ≃ ι') :
    FinitePartialFunction (fun _ : ι => α) ≃o FinitePartialFunction (fun _ : ι' => α) :=
  Equiv.toOrderIso
    { toFun := map e.toEmbedding fun _ => id
      invFun := map e.symm.toEmbedding fun _ => id
      left_inv p := by
        classical exact ext fun i => by simpa using congrArg p.lookup (e.symm_apply_apply i)
      right_inv p := by
        classical exact ext fun i => by simpa using congrArg p.lookup (e.apply_symm_apply i) }
    (map_mono _ _) (map_mono _ _)

/-- Reindexing along `e` reads the value at a coordinate `j` from the coordinate `e.symm j`. -/
@[simp]
theorem lookup_congrLeft [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι')
    (p : FinitePartialFunction fun _ : ι => α) (j : ι') :
    (congrLeft e p).lookup j = p.lookup (e.symm j) :=
  (lookup_map_toEmbedding e _ p j).trans (congrFun Option.map_id _)

/-- Reindexing along `e` maps the domain along `e`. -/
@[simp]
theorem keys_congrLeft (e : ι ≃ ι') (p : FinitePartialFunction fun _ : ι => α) :
    (congrLeft e p).keys = p.keys.map e.toEmbedding :=
  keys_map _ _ p

/-- Reindexing along the identity is the identity. -/
@[simp]
theorem congrLeft_refl : congrLeft (α := α) (Equiv.refl ι) = OrderIso.refl _ := by
  classical
  exact OrderIso.ext (funext fun p => ext fun i => by simp)

/-- The inverse of reindexing along `e` is reindexing along `e.symm`. -/
@[simp]
theorem congrLeft_symm (e : ι ≃ ι') : (congrLeft (α := α) e).symm = congrLeft e.symm :=
  (rfl)

/-- Reindexing is compatible with composition of equivalences. -/
@[simp]
theorem congrLeft_trans {ι'' : Type*} (e : ι ≃ ι') (e' : ι' ≃ ι'') :
    (congrLeft (α := α) e).trans (congrLeft e') = congrLeft (e.trans e') := by
  classical
  exact OrderIso.ext (funext fun p => ext fun i => by simp)

end Map

end FinitePartialFunction

end TauCeti.Forcing
