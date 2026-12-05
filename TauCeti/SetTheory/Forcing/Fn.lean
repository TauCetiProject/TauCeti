/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finmap
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Finite partial functions as forcing conditions

For a type of coordinates `I` and a family of value types `A : I → Type*`, the forcing conditions
`Fn I A` are the finite partial functions assigning to finitely many coordinates `i` a value in
`A i`, ordered by reverse extension: `p ≤ q` when `p` extends `q`, so that stronger conditions
are larger functions. This is Kunen's `Fn(I, A)`; the nondependent family `fun _ ↦ B` gives the
finite partial functions from `I` to `B`, and `Fn ℕ (fun _ ↦ Bool)` is Cohen forcing for adding
one real. The empty function is the weakest condition `⊤`.

The conditions are represented by Mathlib's finite maps `Finmap A`, so they come with its lookup,
domain (key set), union and singleton API. Two conditions have a common extension exactly when
they agree on their common domain, and then their union is their greatest common extension
(`TauCeti.Forcing.Fn.exists_le_and_le_iff`, `TauCeti.Forcing.Fn.le_union_iff`). Extending a
condition by a value at a fresh coordinate is the union with a singleton. Restriction to a set of
coordinates weakens a condition, and finite partial functions pull back along injective maps of
coordinates.

These operations are what the generic objects of finite-condition forcing are built from: a
filter of conditions has a union that is a partial function, and requirements on its domain and
range are dense sets of conditions; this is developed in the module
`TauCeti.SetTheory.Forcing.Fn.Filter`.

## Main declarations

* `TauCeti.Forcing.Fn I A`: finite partial functions, with `TauCeti.Forcing.Fn.dom` and
  `TauCeti.Forcing.Fn.lookup`, ordered by reverse extension
  (`TauCeti.Forcing.Fn.le_iff_lookup`), with the empty function as `⊤`.
* `TauCeti.Forcing.Fn.ofLookup`: the condition given by a finitely supported partial function.
* `TauCeti.Forcing.Fn.single`: the condition with a single coordinate.
* `TauCeti.Forcing.Fn.exists_le_and_le_iff`: two conditions are compatible exactly when they agree
  on their common domain.
* `TauCeti.Forcing.Fn.le_union_iff`: the union of two compatible conditions is their greatest
  common extension; `TauCeti.Forcing.Fn.single_union_le` extends by a fresh coordinate.
* `TauCeti.Forcing.Fn.restrict`: restriction to a set of coordinates.
* `TauCeti.Forcing.Fn.comapDomain`: the pullback along an embedding of coordinate types, and
  `TauCeti.Forcing.Fn.domCongr`: reindexing along an equivalence, as an order isomorphism.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (the forcing `Fn(I, J)`).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

namespace TauCeti.Forcing

universe u v w

/-- The finite partial functions with coordinates in `I` and a value in `A i` at the coordinate
`i`, Kunen's forcing `Fn(I, A)`, ordered by reverse extension (`TauCeti.Forcing.Fn.le_iff_lookup`).
A finite partial function is represented by the finite map `toFinmap`. -/
structure Fn (I : Type u) (A : I → Type v) : Type (max u v) where
  /-- The finite partial function given by a finite map. -/
  ofFinmap ::
  /-- The finite map representing a finite partial function. -/
  toFinmap : Finmap A

namespace Fn

variable {I : Type u} {A : I → Type v} {p q r : Fn I A} {i j : I}

theorem toFinmap_injective : Function.Injective (toFinmap : Fn I A → Finmap A) := by
  rintro ⟨p⟩ ⟨q⟩ rfl
  rfl

@[simp]
theorem toFinmap_ofFinmap (m : Finmap A) : (ofFinmap m).toFinmap = m :=
  (rfl)

@[simp]
theorem ofFinmap_toFinmap (p : Fn I A) : ofFinmap p.toFinmap = p :=
  (rfl)

/-! ### Domain and lookup -/

/-- The domain of a finite partial function: the finite set of coordinates where it is defined. -/
def dom (p : Fn I A) : Finset I :=
  p.toFinmap.keys

/-- The value of a finite partial function at a coordinate, or `none` outside its domain. -/
def lookup [DecidableEq I] (i : I) (p : Fn I A) : Option (A i) :=
  p.toFinmap.lookup i

@[simp]
theorem dom_ofFinmap (m : Finmap A) : (ofFinmap m).dom = m.keys :=
  (rfl)

@[simp]
theorem lookup_ofFinmap [DecidableEq I] (m : Finmap A) (i : I) :
    (ofFinmap m).lookup i = m.lookup i :=
  (rfl)

section DecidableEq

variable [DecidableEq I]

@[simp]
theorem isSome_lookup_iff : (p.lookup i).isSome ↔ i ∈ p.dom :=
  Finmap.lookup_isSome.trans Finmap.mem_keys.symm

theorem mem_dom_iff : i ∈ p.dom ↔ ∃ a, p.lookup i = some a :=
  Finmap.mem_keys.trans Finmap.mem_iff

@[simp]
theorem lookup_eq_none : p.lookup i = none ↔ i ∉ p.dom :=
  Finmap.lookup_eq_none.trans (not_congr Finmap.mem_keys.symm)

theorem mem_dom_of_lookup_eq_some {a : A i} (h : p.lookup i = some a) : i ∈ p.dom :=
  mem_dom_iff.2 ⟨a, h⟩

theorem lookup_eq_some_iff {a : A i} :
    p.lookup i = some a ↔ (⟨i, a⟩ : Sigma A) ∈ p.toFinmap.entries :=
  Finmap.lookup_eq_some_iff

/-- The coordinates where a finite partial function is defined form its domain; in particular,
there are finitely many. -/
theorem setOf_isSome_lookup (p : Fn I A) : {i | (p.lookup i).isSome} = p.dom := by
  ext i
  simp [isSome_lookup_iff]

/-- Finite partial functions are determined by their values. -/
@[ext (iff := false)]
theorem ext (h : ∀ i, p.lookup i = q.lookup i) : p = q :=
  toFinmap_injective (Finmap.ext_lookup h)

theorem ext_iff : p = q ↔ ∀ i, p.lookup i = q.lookup i :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-! ### Finitely supported partial functions -/

/-- The finite partial function with the values of the partial function `f`, which has finitely
many coordinates where it is defined. -/
noncomputable def ofLookup (f : ∀ i, Option (A i)) (hf : {i | (f i).isSome}.Finite) : Fn I A :=
  ofFinmap (Finmap.keysLookupEquiv.symm ⟨(hf.toFinset, f), fun i ↦ by simp⟩)

@[simp]
theorem lookup_ofLookup (f : ∀ i, Option (A i)) (hf : {i | (f i).isSome}.Finite) (i : I) :
    (ofLookup f hf).lookup i = f i :=
  Finmap.keysLookupEquiv_symm_apply_lookup _ i

@[simp]
theorem dom_ofLookup (f : ∀ i, Option (A i)) (hf : {i | (f i).isSome}.Finite) :
    (ofLookup f hf).dom = hf.toFinset :=
  Finmap.keysLookupEquiv_symm_apply_keys _

end DecidableEq

/-! ### Reverse extension -/

/-- Finite partial functions are ordered by reverse extension: `p ≤ q` when every value of `q`
is a value of `p`. -/
instance : PartialOrder (Fn I A) where
  le p q := q.toFinmap.entries ⊆ p.toFinmap.entries
  le_refl _ := Multiset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := Multiset.Subset.trans h₂ h₁
  le_antisymm p q h₁ h₂ := toFinmap_injective <| Finmap.ext <|
    (Multiset.Nodup.ext p.toFinmap.nodup_entries q.toFinmap.nodup_entries).2 fun _ ↦
      ⟨(h₂ ·), (h₁ ·)⟩

theorem le_def : p ≤ q ↔ q.toFinmap.entries ⊆ p.toFinmap.entries :=
  Iff.rfl

/-- The weakest condition is the empty function. -/
instance : OrderTop (Fn I A) where
  top := ofFinmap ∅
  le_top _ := Multiset.zero_subset _

@[simp]
theorem toFinmap_top : (⊤ : Fn I A).toFinmap = ∅ :=
  (rfl)

@[simp]
theorem dom_top : (⊤ : Fn I A).dom = ∅ :=
  (rfl)

section DecidableEq

variable [DecidableEq I]

/-- `p` extends `q` exactly when every value of `q` is a value of `p`. -/
theorem le_iff_lookup : p ≤ q ↔ ∀ i a, q.lookup i = some a → p.lookup i = some a := by
  simp only [le_def, lookup_eq_some_iff]
  exact ⟨fun h i a ↦ @h ⟨i, a⟩, fun h s ↦ h s.1 s.2⟩

/-- `p` extends `q` exactly when `p` agrees with `q` on the domain of `q`. -/
theorem le_iff_forall_mem_dom : p ≤ q ↔ ∀ i ∈ q.dom, p.lookup i = q.lookup i := by
  refine le_iff_lookup.trans ⟨fun h i hi ↦ ?_, fun h i a ha ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_dom_iff.1 hi
    rw [ha, h i a ha]
  · rw [h i (mem_dom_of_lookup_eq_some ha), ha]

theorem lookup_eq_some_of_le {a : A i} (h : p ≤ q) (hq : q.lookup i = some a) :
    p.lookup i = some a :=
  le_iff_lookup.1 h i a hq

theorem lookup_eq_of_le (h : p ≤ q) (hi : i ∈ q.dom) : p.lookup i = q.lookup i :=
  le_iff_forall_mem_dom.1 h i hi

end DecidableEq

/-- Extending a condition enlarges its domain. -/
theorem dom_antitone : Antitone (dom : Fn I A → Finset I) := by
  classical
  intro p q h i hi
  obtain ⟨a, ha⟩ := mem_dom_iff.1 hi
  exact mem_dom_of_lookup_eq_some (lookup_eq_some_of_le h ha)

theorem dom_subset_of_le (h : p ≤ q) : q.dom ⊆ p.dom :=
  dom_antitone h

@[simp]
theorem lookup_top [DecidableEq I] (i : I) : (⊤ : Fn I A).lookup i = none :=
  (rfl)

@[simp]
theorem dom_eq_empty_iff : p.dom = ∅ ↔ p = ⊤ := by
  classical
  refine ⟨fun h ↦ ext fun i ↦ ?_, fun h ↦ h ▸ dom_top⟩
  rw [lookup_top, lookup_eq_none, h]
  exact Finset.notMem_empty i

/-! ### Single coordinates -/

/-- The condition defined only at the coordinate `i`, with value `a`. -/
def single (i : I) (a : A i) : Fn I A :=
  ofFinmap (Finmap.singleton i a)

@[simp]
theorem dom_single (i : I) (a : A i) : (single i a).dom = {i} :=
  (rfl)

section DecidableEq

variable [DecidableEq I]

@[simp]
theorem lookup_single_self (i : I) (a : A i) : (single i a).lookup i = some a :=
  Finmap.lookup_singleton_eq

theorem lookup_single_of_ne {a : A i} (h : j ≠ i) : (single i a).lookup j = none := by
  simpa using h

/-- A condition extends the single value `a` at `i` exactly when it takes the value `a` at `i`. -/
@[simp]
theorem le_single_iff {a : A i} : p ≤ single i a ↔ p.lookup i = some a := by
  rw [le_iff_forall_mem_dom]
  simp

/-! ### Compatible union -/

/-- The union of two finite partial functions: it takes the values of the first one on its domain
and the values of the second one elsewhere. For compatible conditions this is their greatest
common extension (`TauCeti.Forcing.Fn.le_union_iff`). -/
instance : Union (Fn I A) where
  union p q := ofFinmap (p.toFinmap ∪ q.toFinmap)

@[simp]
theorem toFinmap_union (p q : Fn I A) : (p ∪ q).toFinmap = p.toFinmap ∪ q.toFinmap :=
  (rfl)

@[simp]
theorem dom_union (p q : Fn I A) : (p ∪ q).dom = p.dom ∪ q.dom :=
  Finmap.keys_union

theorem lookup_union_of_mem (h : i ∈ p.dom) : (p ∪ q).lookup i = p.lookup i :=
  Finmap.lookup_union_left (Finmap.mem_keys.1 h)

theorem lookup_union_of_notMem (h : i ∉ p.dom) : (p ∪ q).lookup i = q.lookup i :=
  Finmap.lookup_union_right (mt Finmap.mem_keys.2 h)

theorem lookup_union : (p ∪ q).lookup i = if i ∈ p.dom then p.lookup i else q.lookup i := by
  split_ifs with h
  · exact lookup_union_of_mem h
  · exact lookup_union_of_notMem h

@[simp]
theorem top_union (p : Fn I A) : ⊤ ∪ p = p :=
  toFinmap_injective Finmap.empty_union

@[simp]
theorem union_top (p : Fn I A) : p ∪ ⊤ = p :=
  toFinmap_injective Finmap.union_empty

/-- The union extends its left argument. -/
theorem union_le_left (p q : Fn I A) : p ∪ q ≤ p :=
  le_iff_forall_mem_dom.2 fun _ hi ↦ lookup_union_of_mem hi

/-- The union extends its right argument exactly when the two functions agree on their common
domain. -/
theorem union_le_right_iff :
    p ∪ q ≤ q ↔ ∀ i ∈ p.dom, i ∈ q.dom → p.lookup i = q.lookup i := by
  rw [le_iff_forall_mem_dom]
  refine ⟨fun h i hp hq ↦ ?_, fun h i hq ↦ ?_⟩
  · rw [← h i hq, lookup_union_of_mem hp]
  · by_cases hp : i ∈ p.dom
    · rw [lookup_union_of_mem hp, h i hp hq]
    · rw [lookup_union_of_notMem hp]

/-- Two conditions are compatible, that is, have a common extension, exactly when they agree on
their common domain. -/
theorem exists_le_and_le_iff :
    (∃ r, r ≤ p ∧ r ≤ q) ↔ ∀ i ∈ p.dom, i ∈ q.dom → p.lookup i = q.lookup i := by
  refine ⟨fun ⟨r, hrp, hrq⟩ i hp hq ↦ ?_, fun h ↦ ⟨p ∪ q, union_le_left p q,
    union_le_right_iff.2 h⟩⟩
  rw [← lookup_eq_of_le hrp hp, lookup_eq_of_le hrq hq]

/-- The union of two conditions that agree on their common domain is their greatest common
extension. -/
theorem le_union_iff (h : ∀ i ∈ p.dom, i ∈ q.dom → p.lookup i = q.lookup i) :
    r ≤ p ∪ q ↔ r ≤ p ∧ r ≤ q := by
  refine ⟨fun hr ↦ ⟨hr.trans (union_le_left p q), hr.trans (union_le_right_iff.2 h)⟩,
    fun ⟨hp, hq⟩ ↦ le_iff_forall_mem_dom.2 fun i hi ↦ ?_⟩
  by_cases hip : i ∈ p.dom
  · rw [lookup_union_of_mem hip, lookup_eq_of_le hp hip]
  · rw [lookup_union_of_notMem hip, lookup_eq_of_le hq (by simpa [hip] using hi)]

/-- Extension by a value at a fresh coordinate: if `i` is outside the domain of `p`, adjoining
the value `a` at `i` extends `p`. -/
theorem single_union_le {a : A i} (h : i ∉ p.dom) : single i a ∪ p ≤ p :=
  union_le_right_iff.2 fun j hj hjp ↦ by
    rw [dom_single, Finset.mem_singleton] at hj
    exact absurd (hj ▸ hjp) h

/-- Two conditions defined at the same coordinate with different values are incompatible. -/
theorem not_exists_le_and_le_of_lookup_ne {a b : A i} (ha : p.lookup i = some a)
    (hb : q.lookup i = some b) (hab : a ≠ b) : ¬∃ r, r ≤ p ∧ r ≤ q := by
  rw [exists_le_and_le_iff]
  intro h
  have := h i (mem_dom_of_lookup_eq_some ha) (mem_dom_of_lookup_eq_some hb)
  rw [ha, hb, Option.some_inj] at this
  exact hab this

/-! ### Restriction -/

/-- The restriction of a finite partial function to a set `s` of coordinates. -/
noncomputable def restrict (s : Set I) [DecidablePred (· ∈ s)] (p : Fn I A) : Fn I A :=
  ofLookup (fun i ↦ if i ∈ s then p.lookup i else none) <| p.dom.finite_toSet.subset fun i hi ↦ by
    by_cases his : i ∈ s
    · simpa [his, isSome_lookup_iff] using hi
    · simp [his] at hi

variable (s : Set I) [DecidablePred (· ∈ s)]

@[simp]
theorem lookup_restrict (p : Fn I A) (i : I) :
    (p.restrict s).lookup i = if i ∈ s then p.lookup i else none :=
  lookup_ofLookup _ _ i

@[simp]
theorem dom_restrict (p : Fn I A) : (p.restrict s).dom = {i ∈ p.dom | i ∈ s} := by
  ext i
  by_cases his : i ∈ s <;> simp [← isSome_lookup_iff, his]

/-- A condition extends each of its restrictions. -/
theorem le_restrict (p : Fn I A) : p ≤ p.restrict s :=
  le_iff_forall_mem_dom.2 fun i hi ↦ by
    rw [dom_restrict, Finset.mem_filter] at hi
    simp [hi.2]

theorem restrict_mono : Monotone (restrict (A := A) s) :=
  fun p q h ↦ le_iff_forall_mem_dom.2 fun i hi ↦ by
    rw [dom_restrict, Finset.mem_filter] at hi
    simp [hi.2, lookup_eq_of_le h hi.1]

/-- Restricting to a set containing the domain does not change a condition. -/
theorem restrict_eq_self (h : ∀ i ∈ p.dom, i ∈ s) : p.restrict s = p :=
  ext fun i ↦ by
    by_cases his : i ∈ s
    · simp [his]
    · simp only [lookup_restrict, his, ↓reduceIte]
      rw [eq_comm, lookup_eq_none]
      exact fun hi ↦ his (h i hi)

/-! ### Reindexing -/

variable {J : Type w} [DecidableEq J]

/-- The pullback of a finite partial function along an embedding `f` of coordinate types: its
value at `j` is the value at `f j`. -/
noncomputable def comapDomain (f : J ↪ I) (p : Fn I A) : Fn J (fun j ↦ A (f j)) :=
  ofLookup (fun j ↦ p.lookup (f j)) <|
    (p.dom.finite_toSet.preimage f.injective.injOn).subset fun j hj ↦ by
      simpa [isSome_lookup_iff] using hj

@[simp]
theorem lookup_comapDomain (f : J ↪ I) (p : Fn I A) (j : J) :
    (p.comapDomain f).lookup j = p.lookup (f j) :=
  lookup_ofLookup _ _ j

theorem mem_dom_comapDomain (f : J ↪ I) (p : Fn I A) (j : J) :
    j ∈ (p.comapDomain f).dom ↔ f j ∈ p.dom := by
  rw [← isSome_lookup_iff, lookup_comapDomain, isSome_lookup_iff]

theorem comapDomain_mono (f : J ↪ I) : Monotone (comapDomain (A := A) f) :=
  fun _ _ h ↦ le_iff_lookup.2 fun j a ha ↦ by
    rw [lookup_comapDomain] at ha ⊢
    exact lookup_eq_some_of_le h ha

@[simp]
theorem comapDomain_top (f : J ↪ I) : (⊤ : Fn I A).comapDomain f = ⊤ :=
  ext fun j ↦ by simp

@[simp]
theorem comapDomain_union (f : J ↪ I) (p q : Fn I A) :
    (p ∪ q).comapDomain f = p.comapDomain f ∪ q.comapDomain f :=
  ext fun j ↦ by simp [lookup_union, mem_dom_comapDomain]

/-- Reindexing finite partial functions with values in `B` along an equivalence `e` of coordinate
types, as an order isomorphism: the value at `e i` of the reindexed function is the value at `i`. -/
noncomputable def domCongr {B : Type*} (e : I ≃ J) : Fn I (fun _ ↦ B) ≃o Fn J (fun _ ↦ B) where
  toFun p := p.comapDomain e.symm.toEmbedding
  invFun q := q.comapDomain e.toEmbedding
  left_inv p := ext fun i ↦ by
    rw [lookup_comapDomain, lookup_comapDomain, Equiv.toEmbedding_apply,
      Equiv.toEmbedding_apply, e.symm_apply_apply]
  right_inv q := ext fun j ↦ by
    rw [lookup_comapDomain, lookup_comapDomain, Equiv.toEmbedding_apply,
      Equiv.toEmbedding_apply, e.apply_symm_apply]
  map_rel_iff' {p q} := by
    refine ⟨fun h ↦ le_iff_lookup.2 fun i a ha ↦ ?_, fun h ↦ comapDomain_mono _ h⟩
    have := le_iff_lookup.1 h (e i) a
    dsimp only [Equiv.coe_fn_mk] at this
    rw [lookup_comapDomain, lookup_comapDomain, Equiv.toEmbedding_apply, e.symm_apply_apply]
      at this
    exact this ha

@[simp]
theorem lookup_domCongr {B : Type*} (e : I ≃ J) (p : Fn I (fun _ ↦ B)) (j : J) :
    (domCongr e p).lookup j = p.lookup (e.symm j) :=
  lookup_comapDomain _ _ j

@[simp]
theorem domCongr_symm {B : Type*} (e : I ≃ J) :
    (domCongr e).symm = (domCongr e.symm : Fn J (fun _ ↦ B) ≃o _) :=
  (rfl)

end DecidableEq

end Fn

end TauCeti.Forcing
