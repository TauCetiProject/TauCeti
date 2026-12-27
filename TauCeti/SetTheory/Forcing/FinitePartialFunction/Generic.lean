/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.PFilter.Generic
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.FinitePartialFunction
public import TauCeti.SetTheory.Forcing.LtPartialFunction
import Mathlib.Data.Set.Finite.Lattice

/-!
# Generic unions of finite partial functions

A set `G` of finite partial functions, with values in `β : ι → Type v`, determines the partial
function `sUnion G : (i : ι) → Option (β i)` that takes at `i` the value some member of `G`
assigns to `i`, and is undefined at the coordinates no member of `G` decides. When the members of
`G` are pairwise compatible, as in a filter, they never assign two values to one coordinate, and
`sUnion G` is the union of their graphs. This is how a generic filter of finite conditions produces
a generic object: for Cohen forcing, a generic real. The union is that of the corresponding
partial functions of size less than `ℵ₀`, `TauCeti.Forcing.LtPartialFunction.sUnion`, and its
basic lemmas are transported from there.

Conversely, the finite restrictions of a partial function `f`, the conditions all of whose values
are values of `f`, form a filter `restrictionFilter f`. A filter contains exactly the finite
restrictions of its union: a condition all of whose values are assigned by members of `G` has a
single member of `G` below it, since `G` is downward directed and the condition has finitely many
values. So filters of finite partial functions correspond to partial functions
(`TauCeti.Forcing.FinitePartialFunction.filterEquiv`), the filter `G` corresponding to its union.

Genericity controls the shape of the union. When `β i` is nonempty, the conditions deciding `i`
are dense, and a filter meets all these coordinate requirements exactly when its union is total.
Totality only reflects these requirements: it says nothing about the other dense sets. For
constant values `A` over an infinite set of coordinates, two further families of requirements are
dense: taking a prescribed value somewhere, and disagreeing somewhere with a prescribed total
function, as soon as `A` has two elements. A filter meeting the range requirements has a union
taking every value, and a filter meeting the disagreement requirement of `f` has a union differing
from `f` at a coordinate where it is defined.

With the Rasiowa–Sikorski lemma these give total functions extending any condition: for a
countable nonempty `A`, a surjection onto `A`, and for an `A` with two elements and a countable
family `F` of total functions, a function outside `F`. The coordinate set may be uncountable, in
which case the coordinate requirements are too many for the Rasiowa–Sikorski lemma: only the
countably many range or disagreement requirements are met, and the union is completed by an
arbitrary value at the coordinates where it is undefined. Every value and disagreement witnessed by
the union survives the completion. These statements concern the given family `F` only, not reals of
a model.

On a product `I × J` of coordinate sets, the union of a filter has coordinate functions
`n ↦ sUnion G (α, n)`, one for each `α : I`: for Cohen forcing `Fn(κ × ℕ, 2)`, the coordinate reals.
With at least two values, the requirement to assign different values to `f n` and `g n` for some
`n` is dense for any two families of coordinates `f` and `g` indexed by an infinite type, with `g`
injective, that never meet at the same index; in particular for `(α, ·)` and `(β, ·)` with
`α ≠ β` and `J` infinite. A filter meeting these separation
requirements has pairwise distinct coordinate functions, and if it also meets the coordinate
requirements, its coordinate functions are total and form an injective family `I → J → A`.

## Main declarations

* `TauCeti.Forcing.FinitePartialFunction.sUnion`: the union of a set of conditions, characterized
  for a linked set by `TauCeti.Forcing.FinitePartialFunction.sUnion_eq_some_iff`.
* `TauCeti.Forcing.FinitePartialFunction.restrictionFilter`: the filter of finite restrictions of
  a partial function.
* `TauCeti.Forcing.FinitePartialFunction.exists_mem_le_of_forall_mem_entries`: a condition whose
  entries are entries of members of a nonempty downward directed set has a member of the set below
  it.
* `TauCeti.Forcing.FinitePartialFunction.mem_iff_forall_lookup_eq_some`: a filter contains exactly
  the finite restrictions of its union.
* `TauCeti.Forcing.FinitePartialFunction.filterEquiv`: filters of finite partial functions
  correspond to partial functions, and
  `TauCeti.Forcing.FinitePartialFunction.le_iff_forall_sUnion_eq_some` compares their orders.
* `TauCeti.Forcing.FinitePartialFunction.isCoinitial_setOf_mem_keys`,
  `TauCeti.Forcing.FinitePartialFunction.isGeneric_range_setOf_mem_keys_iff`: for nonempty `β i`,
  the coordinate requirements are dense, and a filter meets them all exactly when its union is
  total.
* `TauCeti.Forcing.FinitePartialFunction.isCoinitial_setOf_exists_lookup_eq_some`,
  `TauCeti.Forcing.FinitePartialFunction.exists_sUnion_eq_some_of_isGeneric`: over infinitely many
  coordinates the range requirements are dense, and a filter meeting them all has a union taking
  every value.
* `TauCeti.Forcing.FinitePartialFunction.exists_surjective_forall_lookup_eq_some`: over
  infinitely many coordinates, every condition extends to a surjection onto a countable nonempty set
  of values.
* `TauCeti.Forcing.FinitePartialFunction.isCoinitial_setOf_exists_lookup_eq_some_ne`,
  `TauCeti.Forcing.FinitePartialFunction.exists_forall_ne_forall_lookup_eq_some`: with at least two
  values and infinitely many coordinates, the disagreement requirements are dense, and every
  condition extends to a total function outside a given countable family.
* `TauCeti.Forcing.FinitePartialFunction.isCoinitial_setOf_exists_lookup_eq_some_lookup_eq_some_ne`,
  `TauCeti.Forcing.FinitePartialFunction.sUnion_comp_ne_sUnion_comp`: with at least
  two values, the separation requirements of two families `f` and `g` of coordinates indexed by an
  infinite type, with `g` injective and `f n ≠ g n` for every `n`, are dense, and a linked set
  meeting one has a union differing along the two families.
* `Order.PFilter.sUnion_comp_prodMk_injective_of_isGeneric`,
  `Order.PFilter.exists_injective_forall_sUnion_eq_some_of_isGeneric`: a
  filter on the coordinates `I × J` meeting the separation requirements has pairwise distinct
  coordinate functions, which are total when it also meets the coordinate requirements.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (forcing with finite partial functions: the union of a generic filter, the
  density arguments for totality, surjectivity and new functions, and the distinct coordinate
  functions of `Fn(κ × ω, 2)`).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (Cohen forcing
  and its generic function).
-/

public section

open Set Order

universe u v

namespace TauCeti.Forcing.FinitePartialFunction

variable {ι : Type u} {β : ι → Type v}

/-! ### Directed sets of conditions -/

/-- **Finite-directed closure.** If every entry of a condition `p` is an entry of some member of a
nonempty downward directed set `G` of conditions, then some member of `G` strengthens `p`. -/
theorem exists_mem_le_of_forall_mem_entries {G : Set (FinitePartialFunction β)}
    (hne : G.Nonempty) (hG : DirectedOn (· ≥ ·) G) {p : FinitePartialFunction β}
    (h : ∀ x ∈ p.toFinmap.entries, ∃ q ∈ G, x ∈ q.toFinmap.entries) : ∃ q ∈ G, q ≤ p := by
  -- The members of `G` are directed by inclusion of their entries, and the entries of `p` form a
  -- finite set covered by them.
  let entries (q : FinitePartialFunction β) : Set (Σ i, β i) := {x | x ∈ q.toFinmap.entries}
  have hdir : DirectedOn (fun q r => entries q ⊆ entries r) G :=
    hG.mono fun q r hqr x hx => Multiset.subset_of_le (le_iff_entries.1 hqr) hx
  obtain ⟨q, hq, hpq⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion hne hdir
    (s := ⟨p.toFinmap.entries, p.toFinmap.nodup_entries⟩) fun x hx => by
      obtain ⟨q, hq, hxq⟩ := h x hx
      exact mem_biUnion hq hxq
  exact ⟨q, hq, le_iff_entries.2 ((Multiset.le_iff_subset p.toFinmap.nodup_entries).2 hpq)⟩

/-- A filter of conditions contains every condition whose entries are entries of its members. -/
theorem mem_of_forall_mem_entries (G : PFilter (FinitePartialFunction β))
    {p : FinitePartialFunction β}
    (h : ∀ x ∈ p.toFinmap.entries, ∃ q ∈ G, x ∈ q.toFinmap.entries) : p ∈ G := by
  obtain ⟨q, hq, hqp⟩ := exists_mem_le_of_forall_mem_entries G.nonempty G.directed h
  exact G.mem_of_le hqp hq

variable [DecidableEq ι]

/-! ### The union of a set of conditions -/

/-- The **union** of a set `G` of conditions, as a partial function: its value at `i` is a value
that some member of `G` assigns to `i`, and it is undefined at `i` when no member of `G` decides
`i`. When the members of `G` are pairwise compatible, for instance when `G` is a filter, this
value is unique (`sUnion_eq_some_iff`). It is the union of the corresponding partial functions of
size less than `ℵ₀`. -/
noncomputable def sUnion (G : Set (FinitePartialFunction β)) (i : ι) : Option (β i) :=
  LtPartialFunction.sUnion (orderIsoLtPartialFunction '' G) i

variable {G : Set (FinitePartialFunction β)} {p q : FinitePartialFunction β} {i : ι} {b : β i}

/-- The union of a set of conditions is undefined exactly at the coordinates that no member
decides. -/
@[simp]
theorem sUnion_eq_none_iff : sUnion G i = none ↔ ∀ p ∈ G, i ∉ p.keys := by
  simp [sUnion, LtPartialFunction.sUnion_eq_none_iff, mem_keys]

/-- The union of a set of conditions is defined exactly at the coordinates that some member
decides. -/
theorem isSome_sUnion_iff : (sUnion G i).isSome ↔ ∃ p ∈ G, i ∈ p.keys := by
  rw [← not_iff_not, Option.not_isSome_iff_eq_none, sUnion_eq_none_iff]
  simp

/-- **The union of a linked set of conditions.** When the members of `G` are pairwise compatible,
the union of `G` assigns `b` to `i` exactly when some member of `G` does. -/
theorem sUnion_eq_some_iff (hG : G.IsLinked) :
    sUnion G i = some b ↔ ∃ p ∈ G, p.lookup i = some b := by
  rw [sUnion, LtPartialFunction.sUnion_eq_some_iff
    (LtPartialFunction.agree_of_isLinked ((OrderIso.isLinked_image _).2 hG))]
  simp

/-- The union of a linked set of conditions takes every value its members assign. -/
theorem sUnion_eq_some_of_mem (hG : G.IsLinked) (hp : p ∈ G) (h : p.lookup i = some b) :
    sUnion G i = some b :=
  (sUnion_eq_some_iff hG).2 ⟨p, hp, h⟩

/-! ### Filters of finite restrictions -/

/-- The finite restrictions of a partial function form a filter. -/
private theorem isPFilter_restrictions (f : (i : ι) → Option (β i)) :
    IsPFilter {p : FinitePartialFunction β |
      ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → f i = some b} := by
  refine .of_def ⟨⊤, fun i b h => by simp at h⟩ (fun p hp q hq => ?_) fun hpq hp i b h =>
    hp (le_def.1 hpq h)
  -- Two finite restrictions agree, so their union is a common strengthening, and a restriction.
  have hagree : p.Agree q := agree_iff.2 fun i b b' hb hb' =>
    Option.some.inj ((hp hb).symm.trans (hq hb'))
  refine ⟨p.union q, fun i b h => ?_, union_le_left p q, union_le_right_of_agree hagree⟩
  rcases lookup_union_eq_some_iff.1 h with h | ⟨-, h⟩
  exacts [hp h, hq h]

/-- The **filter of finite restrictions** of a partial function `f`: the conditions all of whose
values are values of `f`. -/
def restrictionFilter (f : (i : ι) → Option (β i)) : PFilter (FinitePartialFunction β) :=
  (isPFilter_restrictions f).toPFilter

/-- A condition is a finite restriction of `f` when all of its values are values of `f`. -/
@[simp]
theorem mem_restrictionFilter {f : (i : ι) → Option (β i)} :
    p ∈ restrictionFilter f ↔ ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → f i = some b :=
  Iff.rfl

/-- A single value of a partial function `f` is a finite restriction of `f`. -/
theorem empty_insert_mem_restrictionFilter {f : (i : ι) → Option (β i)} (h : f i = some b) :
    (∅ : FinitePartialFunction β).insert i b ∈ restrictionFilter f := by
  refine mem_restrictionFilter.2 fun j c hc => ?_
  rcases eq_or_ne j i with rfl | hji
  · rw [lookup_insert_self, Option.some_inj] at hc
    exact hc ▸ h
  · simp [lookup_insert_of_ne hji] at hc

/-- The union of the finite restrictions of a partial function is that partial function. -/
@[simp]
theorem sUnion_restrictionFilter (f : (i : ι) → Option (β i)) :
    sUnion (restrictionFilter f : Set (FinitePartialFunction β)) = f := by
  funext i
  cases hfi : f i with
  | none =>
    refine sUnion_eq_none_iff.2 fun p hp hi => ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_keys.1 hi)
    simp [mem_restrictionFilter.1 hp hb] at hfi
  | some b =>
    exact sUnion_eq_some_of_mem (restrictionFilter f).isCentered.isLinked
      (empty_insert_mem_restrictionFilter hfi) lookup_insert_self

/-- **A filter consists of the finite restrictions of its union.** A condition belongs to a filter
`G` exactly when each of its values is assigned by some member of `G`, that is, when it is a
finite restriction of the union of `G`. -/
theorem mem_iff_forall_lookup_eq_some (G : PFilter (FinitePartialFunction β)) :
    p ∈ G ↔ ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → sUnion (G : Set _) i = some b := by
  refine ⟨fun hp i b h => sUnion_eq_some_of_mem G.isCentered.isLinked hp h, fun h => ?_⟩
  refine mem_of_forall_mem_entries G fun x hx => ?_
  obtain ⟨q, hq, hqx⟩ := (sUnion_eq_some_iff G.isCentered.isLinked).1
    (h (lookup_eq_some_iff.2 hx))
  exact ⟨q, hq, lookup_eq_some_iff.1 hqx⟩

/-- The filter of finite restrictions of the union of a filter is that filter. -/
@[simp]
theorem restrictionFilter_sUnion (G : PFilter (FinitePartialFunction β)) :
    restrictionFilter (sUnion (G : Set (FinitePartialFunction β))) = G :=
  SetLike.ext fun _ => (mem_iff_forall_lookup_eq_some G).symm

/-- **Filters of finite partial functions are partial functions.** A filter corresponds to its
union, and a partial function to the filter of its finite restrictions. -/
noncomputable def filterEquiv :
    PFilter (FinitePartialFunction β) ≃ ((i : ι) → Option (β i)) where
  toFun G := sUnion G
  invFun := restrictionFilter
  left_inv := restrictionFilter_sUnion
  right_inv := sUnion_restrictionFilter

/-- The partial function corresponding to a filter is its union. -/
@[simp]
theorem filterEquiv_apply (G : PFilter (FinitePartialFunction β)) :
    filterEquiv G = sUnion (G : Set (FinitePartialFunction β)) :=
  (rfl)

/-- The filter corresponding to a partial function is the filter of its finite restrictions. -/
@[simp]
theorem filterEquiv_symm_apply (f : (i : ι) → Option (β i)) :
    filterEquiv.symm f = restrictionFilter f :=
  (rfl)

/-- The filters of finite restrictions are ordered by extension of partial functions. -/
@[simp]
theorem restrictionFilter_le_restrictionFilter_iff {f g : (i : ι) → Option (β i)} :
    restrictionFilter f ≤ restrictionFilter g ↔
      ∀ ⦃i⦄ ⦃b : β i⦄, f i = some b → g i = some b := by
  refine ⟨fun h i b hb => ?_, fun h p hp => mem_restrictionFilter.2 fun i b hpb =>
    h (mem_restrictionFilter.1 hp hpb)⟩
  exact mem_restrictionFilter.1 (h (empty_insert_mem_restrictionFilter hb)) lookup_insert_self

/-- One filter is contained in another exactly when its union is extended by the other's. -/
theorem le_iff_forall_sUnion_eq_some (G H : PFilter (FinitePartialFunction β)) :
    G ≤ H ↔ ∀ ⦃i⦄ ⦃b : β i⦄, sUnion (G : Set (FinitePartialFunction β)) i = some b →
      sUnion (H : Set (FinitePartialFunction β)) i = some b := by
  conv_lhs => rw [← restrictionFilter_sUnion G, ← restrictionFilter_sUnion H]
  exact restrictionFilter_le_restrictionFilter_iff

/-! ### Coordinate requirements and totality -/

omit [DecidableEq ι] in
/-- The conditions deciding a coordinate form a lower set. -/
theorem isLowerSet_setOf_mem_keys (i : ι) :
    IsLowerSet {p : FinitePartialFunction β | i ∈ p.keys} :=
  fun _ _ hqp hp => keys_anti hqp hp

omit [DecidableEq ι] in
/-- **Coordinate requirements are dense.** When `β i` is nonempty, every condition has a
strengthening deciding `i`. -/
theorem isCoinitial_setOf_mem_keys (i : ι) [Nonempty (β i)] :
    IsCoinitial {p : FinitePartialFunction β | i ∈ p.keys} := by
  classical
  intro p
  by_cases hi : i ∈ p.keys
  · exact ⟨p, hi, le_rfl⟩
  · refine ⟨p.insert i (Classical.arbitrary _), ?_, insert_le_self_of_notMem hi⟩
    simp

/-- **Generic unions are total.** A filter is generic for the coordinate requirements exactly when
its union is total. -/
theorem isGeneric_range_setOf_mem_keys_iff (G : PFilter (FinitePartialFunction β)) :
    G.IsGeneric (range fun i : ι => {p : FinitePartialFunction β | i ∈ p.keys}) ↔
      ∀ i, (sUnion (G : Set (FinitePartialFunction β)) i).isSome := by
  simp only [PFilter.isGeneric_range, isSome_sUnion_iff, mem_ofPred_eq, SetLike.mem_coe]

/-! ### Range requirements and surjectivity -/

section Range

variable {A : Type v}

/-- The conditions taking a value somewhere form a lower set. -/
theorem isLowerSet_setOf_exists_lookup_eq_some (a : A) :
    IsLowerSet {p : FinitePartialFunction (fun _ : ι => A) | ∃ i, p.lookup i = some a} :=
  fun _ _ hqp ⟨i, hi⟩ => ⟨i, le_def.1 hqp hi⟩

/-- **Range requirements are dense.** Over infinitely many coordinates, every condition has a
strengthening taking a prescribed value somewhere. -/
theorem isCoinitial_setOf_exists_lookup_eq_some [Infinite ι] (a : A) :
    IsCoinitial {p : FinitePartialFunction (fun _ : ι => A) | ∃ i, p.lookup i = some a} := by
  intro p
  obtain ⟨i, hi⟩ := p.exists_notMem_keys
  exact ⟨p.insert i a, ⟨i, lookup_insert_self⟩, insert_le_self_of_notMem hi⟩

/-- **Generic unions take every value.** A filter generic for the range requirements has a union
taking every value. -/
theorem exists_sUnion_eq_some_of_isGeneric (G : PFilter (FinitePartialFunction fun _ : ι => A))
    (hG : G.IsGeneric (range fun a : A =>
      {p : FinitePartialFunction (fun _ : ι => A) | ∃ i, p.lookup i = some a})) (a : A) :
    ∃ i, sUnion (G : Set (FinitePartialFunction fun _ : ι => A)) i = some a := by
  obtain ⟨p, hp, i, hi⟩ := PFilter.isGeneric_range.1 hG a
  exact ⟨i, sUnion_eq_some_of_mem G.isCentered.isLinked hp hi⟩

/-- **Generic surjections.** Over infinitely many coordinates, for a countable nonempty set of
values `A`, every condition is extended by a surjection onto `A`, even when the coordinate set `ι`
is uncountable. -/
theorem exists_surjective_forall_lookup_eq_some [Infinite ι] [Countable A] [Nonempty A]
    (p : FinitePartialFunction fun _ : ι => A) :
    ∃ g : ι → A, Function.Surjective g ∧
      ∀ ⦃i⦄ ⦃a : A⦄, p.lookup i = some a → g i = a := by
  -- Take the union of a filter through `p` meeting the countably many range requirements, and
  -- complete it by an arbitrary value at the coordinates that union leaves undefined.
  obtain ⟨G, hpG, hG⟩ := PFilter.exists_mem_isGeneric_range (p := p)
    (fun a : A => {q : FinitePartialFunction (fun _ : ι => A) | ∃ i, q.lookup i = some a})
    fun a q _ => isCoinitial_setOf_exists_lookup_eq_some a q
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨fun i => (sUnion (G : Set (FinitePartialFunction fun _ : ι => A)) i).getD a₀,
    fun a => ?_, fun i a h => by simp [sUnion_eq_some_of_mem G.isCentered.isLinked hpG h]⟩
  obtain ⟨i, hi⟩ := exists_sUnion_eq_some_of_isGeneric G hG a
  exact ⟨i, by simp [hi]⟩

/-! ### Disagreement requirements and diagonalization -/

/-- The conditions disagreeing with a total function `f` at some coordinate form a lower set. -/
theorem isLowerSet_setOf_exists_lookup_eq_some_ne (f : ι → A) :
    IsLowerSet {p : FinitePartialFunction (fun _ : ι => A) |
      ∃ i a, p.lookup i = some a ∧ a ≠ f i} :=
  fun _ _ hqp ⟨i, a, hi, ha⟩ => ⟨i, a, le_def.1 hqp hi, ha⟩

/-- **Disagreement requirements are dense.** Over infinitely many coordinates and with at least two
values, every condition has a strengthening disagreeing with a prescribed total function `f` at
some coordinate. -/
theorem isCoinitial_setOf_exists_lookup_eq_some_ne [Infinite ι] [Nontrivial A] (f : ι → A) :
    IsCoinitial {p : FinitePartialFunction (fun _ : ι => A) |
      ∃ i a, p.lookup i = some a ∧ a ≠ f i} := by
  intro p
  obtain ⟨i, hi⟩ := p.exists_notMem_keys
  obtain ⟨a, ha⟩ := exists_ne (f i)
  exact ⟨p.insert i a, ⟨i, a, lookup_insert_self, ha⟩, insert_le_self_of_notMem hi⟩

/-- **Diagonalization.** Over infinitely many coordinates and with at least two values, every
condition is extended by a total function differing from each member of a countable family `F`,
even when the coordinate set `ι` is uncountable. -/
theorem exists_forall_ne_forall_lookup_eq_some [Infinite ι] [Nontrivial A] {F : Set (ι → A)}
    (hF : F.Countable) (p : FinitePartialFunction fun _ : ι => A) :
    ∃ g : ι → A, (∀ f ∈ F, g ≠ f) ∧
      ∀ ⦃i⦄ ⦃a : A⦄, p.lookup i = some a → g i = a := by
  -- Take the union of a filter through `p` meeting the countably many disagreement requirements
  -- of the members of `F`, and complete it by an arbitrary value at the coordinates that union
  -- leaves undefined.
  have : Countable F := hF.to_subtype
  obtain ⟨G, hpG, hG⟩ := PFilter.exists_mem_isGeneric_range (p := p)
    (fun f : F => {q : FinitePartialFunction (fun _ : ι => A) |
      ∃ i a, q.lookup i = some a ∧ a ≠ (f : ι → A) i})
    fun f q _ => isCoinitial_setOf_exists_lookup_eq_some_ne (f : ι → A) q
  have hlinked := G.isCentered.isLinked
  -- Every witnessed disagreement is a value of the union, so it survives the completion.
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  refine ⟨fun i => (sUnion (G : Set (FinitePartialFunction fun _ : ι => A)) i).getD a₀,
    fun f hf hgf => ?_, fun i a h => by simp [sUnion_eq_some_of_mem hlinked hpG h]⟩
  obtain ⟨q, hq, i, a, hqi, ha⟩ := PFilter.isGeneric_range.1 hG ⟨f, hf⟩
  refine ha ?_
  simp [← hgf, sUnion_eq_some_of_mem hlinked hq hqi]

end Range

/-! ### Separation requirements and distinct coordinate functions -/

section Separation

variable {A : Type v} {J : Type*}

/-- The conditions separating two families of coordinates `f` and `g`, by assigning different
values to `f n` and `g n` for some index `n`, form a lower set. -/
theorem isLowerSet_setOf_exists_lookup_eq_some_lookup_eq_some_ne (f g : J → ι) :
    IsLowerSet {p : FinitePartialFunction (fun _ : ι => A) |
      ∃ n a b, p.lookup (f n) = some a ∧ p.lookup (g n) = some b ∧ a ≠ b} :=
  fun _ _ hqp ⟨n, a, b, ha, hb, hab⟩ => ⟨n, a, b, le_def.1 hqp ha, le_def.1 hqp hb, hab⟩

/-- **Separation requirements are dense.** For two families of coordinates `f` and `g` over an
infinite index type, with `g` injective and `f n ≠ g n` for every `n`, and with at least two
values, every condition has a strengthening assigning different values to `f n` and `g n` for some
`n`. -/
theorem isCoinitial_setOf_exists_lookup_eq_some_lookup_eq_some_ne [Infinite J] [Nontrivial A]
    {f g : J → ι} (hg : g.Injective) (hfg : ∀ n, f n ≠ g n) :
    IsCoinitial {p : FinitePartialFunction (fun _ : ι => A) |
      ∃ n a b, p.lookup (f n) = some a ∧ p.lookup (g n) = some b ∧ a ≠ b} := by
  intro p
  -- Only finitely many indices `n` have `g n` decided by `p`.
  obtain ⟨n, hn⟩ := (p.keys.finite_toSet.preimage hg.injOn).exists_notMem
  simp only [mem_preimage, Finset.mem_coe] at hn
  -- Decide `f n` while leaving `g n` undecided, then give `g n` a different value.
  obtain ⟨q, hqp, a, hqa, hq⟩ : ∃ q ≤ p, ∃ a, q.lookup (f n) = some a ∧ g n ∉ q.keys := by
    cases ha : p.lookup (f n) with
    | some a => exact ⟨p, le_rfl, a, ha, hn⟩
    | none =>
      obtain ⟨a⟩ : Nonempty A := inferInstance
      exact ⟨p.insert (f n) a, insert_le_self_of_notMem (lookup_eq_none_iff.1 ha), a,
        lookup_insert_self, by simp [hn, (hfg n).symm]⟩
  obtain ⟨b, hb⟩ := exists_ne a
  exact ⟨q.insert (g n) b, ⟨n, a, b, by rw [lookup_insert_of_ne (hfg n), hqa], lookup_insert_self,
    hb.symm⟩, (insert_le_self_of_notMem hq).trans hqp⟩

/-- **Separated unions.** If a linked set `G` of conditions, for instance a filter, contains a
condition assigning different values to `f n` and `g n` for some `n`, then the union of `G` differs
along `f` and along `g`. -/
theorem sUnion_comp_ne_sUnion_comp {G : Set (FinitePartialFunction fun _ : ι => A)}
    (hG : G.IsLinked) {f g : J → ι}
    (h : ∃ p ∈ G, ∃ n a b, p.lookup (f n) = some a ∧ p.lookup (g n) = some b ∧ a ≠ b) :
    sUnion G ∘ f ≠ sUnion G ∘ g := by
  obtain ⟨p, hp, n, a, b, ha, hb, hab⟩ := h
  refine fun hfg => hab (Option.some.inj ?_)
  rw [← sUnion_eq_some_of_mem hG hp ha, ← sUnion_eq_some_of_mem hG hp hb]
  exact congrFun hfg n

variable {I : Type*} [DecidableEq (I × J)]

/-- **Generic coordinate functions are distinct.** On the coordinates `I × J`, a filter generic for
the separation requirements of the families `(α, ·)` and `(β, ·)`, for all distinct `α` and `β`, has
pairwise distinct coordinate functions `n ↦ sUnion G (α, n)`. For Cohen forcing `Fn(κ × ℕ, 2)`,
these are the coordinate reals. -/
theorem _root_.Order.PFilter.sUnion_comp_prodMk_injective_of_isGeneric
    (G : PFilter (FinitePartialFunction fun _ : I × J => A))
    (hG : G.IsGeneric ((fun x : I × I => {p : FinitePartialFunction (fun _ : I × J => A) |
      ∃ n a b, p.lookup (x.1, n) = some a ∧ p.lookup (x.2, n) = some b ∧ a ≠ b}) '' univ.offDiag)) :
    Function.Injective fun α => sUnion (G : Set (FinitePartialFunction fun _ : I × J => A)) ∘
      Prod.mk α := by
  intro α β hαβ
  by_contra hne
  have hmem : (α, β) ∈ (univ : Set I).offDiag := mem_offDiag.2 ⟨mem_univ α, mem_univ β, hne⟩
  obtain ⟨p, hp, hpαβ⟩ := hG.exists_mem (mem_image_of_mem _ hmem)
  exact sUnion_comp_ne_sUnion_comp (f := Prod.mk α) (g := Prod.mk β) G.isCentered.isLinked
    ⟨p, hp, hpαβ⟩ hαβ

/-- **Generic coordinate functions are total and distinct.** On the coordinates `I × J`, a filter
generic for the coordinate requirements and for the separation requirements of all pairs of
distinct `α` and `β` has a union whose coordinate functions are total and pairwise distinct: they
form an injective family `r : I → J → A`. For Cohen forcing `Fn(κ × ℕ, 2)`, this gives `κ` distinct
total reals. -/
theorem _root_.Order.PFilter.exists_injective_forall_sUnion_eq_some_of_isGeneric
    (G : PFilter (FinitePartialFunction fun _ : I × J => A))
    (hkeys : G.IsGeneric (range fun i : I × J =>
      {p : FinitePartialFunction (fun _ : I × J => A) | i ∈ p.keys}))
    (hsep : G.IsGeneric ((fun x : I × I => {p : FinitePartialFunction (fun _ : I × J => A) |
      ∃ n a b, p.lookup (x.1, n) = some a ∧ p.lookup (x.2, n) = some b ∧ a ≠ b}) '' univ.offDiag)) :
    ∃ r : I → J → A, Function.Injective r ∧
      ∀ α n, sUnion (G : Set (FinitePartialFunction fun _ : I × J => A)) (α, n) = some (r α n) := by
  choose r hr using fun i : I × J =>
    Option.isSome_iff_exists.1 ((isGeneric_range_setOf_mem_keys_iff G).1 hkeys i)
  refine ⟨fun α n => r (α, n), fun α β hαβ => G.sUnion_comp_prodMk_injective_of_isGeneric hsep ?_,
    fun α n => hr (α, n)⟩
  funext n
  simp [hr, congrFun hαβ n]

end Separation

end TauCeti.Forcing.FinitePartialFunction
