/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Rank
public import TauCeti.SetTheory.Forcing.CodedPreorder
public import TauCeti.SetTheory.Forcing.CodedPreorder.Definable
public import TauCeti.SetTheory.Forcing.PName
public import TauCeti.SetTheory.ZFC.Basic
public import TauCeti.SetTheory.ZFC.Rank

/-!
# Names coded in a ground model

Let `P` be a preorder of forcing conditions coded in a set `M` (a
`TauCeti.Forcing.CodedPreorder M`), in practice a transitive model of set theory. A *name code*
for `P` is a set all of whose elements are ordered pairs `⟨σ, p⟩` of a name code `σ` and a
condition `p` (`TauCeti.Forcing.CodedPreorder.IsNameCode`). These are the `P`-names of the
literature, written as sets: the pair `⟨σ, p⟩` asserts that the name coded by `σ` belongs to the
name coded by the whole set under the condition `p`.

Every set decodes to a poset name over the external condition type
(`TauCeti.Forcing.CodedPreorder.decodeName`): its children are the decodings of the first entries
of its elements that are pairs with a condition as second entry, each carrying that condition.
The children of a decoded name are exactly the decodings of these first entries
(`TauCeti.Forcing.CodedPreorder.exists_child_decodeName_iff`); the elements that are not of this
form are ignored. Child indices live in the universe of the sets of `M`, so valuations are pre-sets
in that universe and can be compared with the sets of `M`.

The *canonical ground-name domain* `TauCeti.Forcing.CodedPreorder.groundNames` consists of the
decodings of the name codes that are elements of `M`. For a transitive `M` these are the names
coded hereditarily in the ground: the domain is then closed under subnames
(`TauCeti.Forcing.CodedPreorder.subnameClosed_groundNames`), so the valuations of ground names at
any set of conditions form a transitive family
(`TauCeti.Forcing.PName.SubnameClosed.exists_mem_eq_mk_val_of_mem_mk_val`). This is the family
of names over which the forcing relation of a ground model quantifies, and whose valuations at a
generic filter form the generic extension. An arbitrary family of poset names, or the family of
all of them, would not do: the ground model sees only the names it codes.

The valuation of a decoded name is computed on codes
(`TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_iff`): a set belongs to the valuation of the
name coded by `x` at `G` exactly when it is the valuation of the name coded by `σ` for some pair
`⟨σ, q⟩ ∈ x` with `q ∈ G`. Two families of codes are given explicitly, relative to a set `o`, in
practice the code of a weakest condition:

* the *check code* `TauCeti.Forcing.checkCode o y`, the set of pairs `⟨checkCode o z, o⟩` for
  `z ∈ y`, defined by recursion on `y`, whose name has valuation `y` at every set of conditions
  containing `o` (`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_checkCode`);
* the *generic code* `TauCeti.Forcing.CodedPreorder.genericCode o`, the set of pairs
  `⟨checkCode o p, p⟩` for the conditions `p`, whose name has as valuation at a set `G` of
  conditions containing `o` the set of codes of the members of `G`
  (`TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_genericCode_iff`).

Both are name codes as soon as `o` is a condition. When `M` is a transitive model of ZF and `o`
belongs to `M`, both are elements of `M` (`TauCeti.Forcing.checkCode_mem`,
`TauCeti.Forcing.CodedPreorder.genericCode_mem`): the check code is defined by `∈`-recursion with a
step definable over `M`, so `M` is closed under it by the recursion theorem
`ZFSet.IsTransitive.apply_mem_of_recursion`. Their names are therefore ground names, and every
element of `M`, as well as the set of codes of a nonempty set of conditions such as a filter, is
the valuation of a ground name (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq`,
`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val_iff`): the generic
extension contains the ground model and the generic filter.

Decoding does not increase rank (`TauCeti.Forcing.CodedPreorder.rank_decodeName_le`), and neither
does valuation, so the valuation at any set of conditions of the name coded by `x` has rank at most
the rank of `x`. Hence the valuations of the ground names, the sets of the generic extension, all
have rank smaller than the rank of `M` (`TauCeti.Forcing.CodedPreorder.rank_mk_val_lt_rank`). In
particular the ordinals of the extension are smaller than the rank of `M`
(`TauCeti.Forcing.CodedPreorder.mk_val_mem_toZFSet_rank`). For a transitive model of ZF these are
exactly the ordinals of `M` (`ZFSet.IsTransitive.mem_iff_mem_toZFSet_rank`), and every element of
`M` is the valuation of a ground name, so the extension and the ground have the same ordinals
(`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_iff`).

Over a transitive model `M` of ZF, being a name code is definable over `M`
(`TauCeti.Forcing.CodedPreorder.definable_isNameCode`): whether an element of `M` is a name code is
decided by the name codes of smaller rank, so the internal recursion on rank
`ZFSet.IsTransitive.definable_of_rank_recursion` applies. Quantifiers over the ground names are
quantifiers over the name codes in `M` (`TauCeti.Forcing.CodedPreorder.forall_groundNames_iff`,
`TauCeti.Forcing.CodedPreorder.exists_groundNames_iff`), and therefore quantifiers over a definable
set of elements of `M`, as the definability of forcing over the ground requires.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsNameCode`: name codes, characterized by
  `TauCeti.Forcing.CodedPreorder.isNameCode_iff`; over a transitive model of ZF they are definable
  (`TauCeti.Forcing.CodedPreorder.definable_isNameCode`).
* `TauCeti.Forcing.CodedPreorder.decodeName`: the poset name coded by a set, characterized by
  `TauCeti.Forcing.CodedPreorder.exists_child_decodeName_iff`; quantifiers over its children are
  quantifiers over the pairs of the code
  (`TauCeti.Forcing.CodedPreorder.forall_index_decodeName_iff`,
  `TauCeti.Forcing.CodedPreorder.exists_index_decodeName_iff`).
* `TauCeti.Forcing.CodedPreorder.groundNames`: the canonical ground-name domain, and
  `TauCeti.Forcing.CodedPreorder.subnameClosed_groundNames`: over a transitive set it is closed
  under subnames.
* `TauCeti.Forcing.CodedPreorder.mem_val_decodeName_iff`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_iff`: valuations of decoded names.
* `TauCeti.Forcing.CodedPreorder.rank_mk_val_decodeName_le`,
  `TauCeti.Forcing.CodedPreorder.rank_mk_val_lt_rank`,
  `TauCeti.Forcing.CodedPreorder.mk_val_mem_toZFSet_rank`: rank bounds for valuations of decoded
  names and of ground names, and the ordinals of the extension.
* `TauCeti.Forcing.checkCode`, `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_checkCode`: check
  codes and their valuations.
* `TauCeti.Forcing.CodedPreorder.genericCode`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_genericCode_iff`: the code of the
  canonical name of the generic filter and its valuation.
* `TauCeti.Forcing.checkCode_mem`, `TauCeti.Forcing.definable_eq_checkCode`,
  `TauCeti.Forcing.CodedPreorder.genericCode_mem`: in a transitive model of ZF, check codes and the
  generic code are elements of the model, and the graph of the check code is definable over it.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val_iff`: the elements of a
  transitive model of ZF, and the set of codes of the generic filter, are valuations of ground
  names.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val_iff_exists_pair_mem`:
  over a transitive model of ZF, the section `{z | ∃ p ∈ G, ⟨p, z⟩ ∈ X}` of an element `X` of the
  model over a set `G` of conditions is the valuation at `G` of a ground name.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val`: over a transitive
  model of ZF, the valuations of the names coded in an element of the model lie in the valuation
  of a single ground name.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_iff`: over a transitive model of
  ZF, the extension has the same ordinals as the ground.
* `TauCeti.Forcing.CodedPreorder.definable_decodeName_checkCode`: over a transitive model of ZF, a
  relation definable in the codes of names, such as atomic forcing, between the canonical name of
  an element of the model, a fixed ground name and a condition is definable over the model.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (`P`-names as sets of pairs, the names `M^P` in a ground model, their
  valuations, the check names of ground sets, built from the weakest condition, and the name of the
  generic filter).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe u

namespace TauCeti.Forcing

open ZFSet

/-! ### Check codes -/

/-- The *check code* of a set `y` relative to a set `o`, in practice the code of a weakest
condition: the set of ordered pairs `⟨checkCode o z, o⟩` of the check codes of the elements `z` of
`y` with `o`. Its decoded name, the canonical name of `y`, has valuation `y` at every set of
conditions containing `o` (`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_checkCode`). -/
noncomputable def checkCode (o : ZFSet.{u}) (y : ZFSet.{u}) : ZFSet.{u} :=
  range fun z : y ↦ pair (checkCode o z.val) o
termination_by y
decreasing_by exact z.property

/-- The elements of the check code of `y` are the pairs `⟨checkCode o z, o⟩` for `z ∈ y`. -/
@[simp]
theorem mem_checkCode {o y w : ZFSet.{u}} :
    w ∈ checkCode o y ↔ ∃ z ∈ y, pair (checkCode o z) o = w := by
  rw [checkCode, mem_range]
  simp only [Subtype.exists, exists_prop]

/-- The check code of `y` is the set of pairs `⟨c, o⟩` for `c` in the set of check codes of the
elements of `y`: the recursion step defining check codes. -/
theorem checkCode_eq_range (o y : ZFSet.{u}) :
    checkCode o y = range fun c : (range fun z : y ↦ checkCode o z) ↦ pair c.val o := by
  ext w
  simp only [mem_checkCode, mem_range, Subtype.exists, exists_prop, exists_exists_and_eq_and]

section Ground

open FirstOrder Language

variable {M o : ZFSet.{u}} (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Check codes in a transitive model of ZF.** Relative to an element `o` of a transitive model
`M` of ZF, the check code of each element of `M` is an element of `M`. -/
theorem checkCode_mem (ho : o ∈ M) {y : ZFSet.{u}} (hy : y ∈ M) : checkCode o y ∈ M :=
  hM.apply_mem_of_recursion (checkCode_eq_range o) (hM.definable_eq_range_pair_const ho)
    (fun _ _ _ hC ↦ hM.range_pair_const_mem ho hC) hy

/-- In a transitive model of ZF, the graph of the check code relative to an element `o` of the
model is definable over the model. -/
theorem definable_eq_checkCode (ho : o ∈ M) :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = checkCode o (v 0)} :=
  hM.definable_eq_apply_of_recursion (checkCode_eq_range o) (hM.definable_eq_range_pair_const ho)
    (fun _ _ _ hC ↦ hM.range_pair_const_mem ho hC)

end Ground

namespace CodedPreorder

variable {M : ZFSet.{u}} (P : CodedPreorder M)

/-! ### Name codes -/

/-- A set `x` is a *name code* for the coded preorder `P` when every element of `x` is an ordered
pair `⟨σ, p⟩` of a name code `σ` and a condition `p`: these are the `P`-names of the literature,
written as sets. The name codes that are elements of the ground model code the ground names
(`TauCeti.Forcing.CodedPreorder.groundNames`). The constructor states separately that the elements
are pairs with a condition as second entry and that the first entries are name codes;
`TauCeti.Forcing.CodedPreorder.isNameCode_iff` combines the two. -/
-- The recursive requirement cannot sit under the existential quantifier of the first premise:
-- the kernel rejects such a nested occurrence when the inductive has the parameter `P`.
inductive IsNameCode : ZFSet.{u} → Prop
  | intro (x : ZFSet.{u}) :
    (∀ z ∈ x, ∃ σ, ∃ p ∈ (P.carrier : ZFSet.{u}), z = pair σ p) →
    (∀ σ p, pair σ p ∈ x → IsNameCode σ) → IsNameCode x

variable {P} {x y σ p o : ZFSet.{u}}

/-- A set is a name code exactly when its elements are ordered pairs of a name code and a
condition. -/
theorem isNameCode_iff :
    P.IsNameCode x ↔ ∀ z ∈ x, ∃ σ, ∃ p ∈ (P.carrier : ZFSet.{u}), z = pair σ p ∧ P.IsNameCode σ :=
  ⟨fun ⟨_, h, hc⟩ ↦ fun z hz ↦ (h z hz).imp fun σ ⟨p, hp, he⟩ ↦ ⟨p, hp, he, hc σ p (he ▸ hz)⟩,
    fun h ↦ .intro x (fun z hz ↦ (h z hz).imp fun _ ⟨p, hp, he, _⟩ ↦ ⟨p, hp, he⟩)
      fun σ p hσ ↦ by
        obtain ⟨σ', p', -, he, hσ'⟩ := h _ hσ
        exact (pair_inj.1 he).1 ▸ hσ'⟩

/-- In a name code `x`, a pair `⟨σ, p⟩ ∈ x` consists of a name code `σ` and a condition `p`. -/
theorem IsNameCode.of_pair_mem (hx : P.IsNameCode x) (h : pair σ p ∈ x) :
    P.IsNameCode σ ∧ p ∈ (P.carrier : ZFSet.{u}) := by
  obtain ⟨σ', p', hp', he, hσ'⟩ := isNameCode_iff.1 hx _ h
  obtain ⟨rfl, rfl⟩ := pair_inj.1 he
  exact ⟨hσ', hp'⟩

/-- A subset of a name code is a name code. -/
theorem IsNameCode.mono (hy : P.IsNameCode y) (h : x ⊆ y) : P.IsNameCode x :=
  isNameCode_iff.2 fun z hz ↦ isNameCode_iff.1 hy z (h hz)

/-- The empty set is a name code. -/
@[simp]
theorem isNameCode_empty : P.IsNameCode ∅ :=
  isNameCode_iff.2 fun _ h ↦ absurd h (notMem_empty _)

/-! ### Decoding -/

variable (P) in
/-- The poset name coded by a set `x`: its children are the decodings of the sets `σ` such that
`x` contains an ordered pair `⟨σ, p⟩` with `p` a condition, the child decoded from `σ` carrying the
condition `p`. Elements of `x` of any other form are ignored, so every set decodes to a name, but
only the name codes (`TauCeti.Forcing.CodedPreorder.IsNameCode`) are intended. The children are
characterized by `TauCeti.Forcing.CodedPreorder.exists_child_decodeName_iff`; they are indexed by
children of the pre-set `x.out` representing `x`, so that valuations are pre-sets in the universe
of the sets of `M`. -/
noncomputable def decodeName (x : ZFSet.{u}) : PName.{u + 1, u} P.Cond :=
  PName.mk
    {i : x.out.Type // ∃ σ, ∃ p ∈ (P.carrier : ZFSet.{u}), ZFSet.mk (x.out.Func i) = pair σ p}
    (fun i ↦ decodeName i.property.choose)
    (fun i ↦ ⟨i.property.choose_spec.choose, i.property.choose_spec.choose_spec.1⟩)
termination_by x.rank
decreasing_by
  -- The first entry `σ` of the pair `⟨σ, p⟩ ∈ x` has rank smaller than the pair.
  have hmem := mk_func_out_mem x i.val
  rw [i.property.choose_spec.choose_spec.2] at hmem
  exact (rank_lt_rank_pair_left _ _).trans (rank_lt_of_mem hmem)

/-- **The children of a decoded name.** The name coded by `x` has a child `τ` carrying the
condition `q` exactly when `x` contains the pair `⟨σ, q⟩` for some `σ` coding `τ`. -/
theorem exists_child_decodeName_iff {τ : PName.{u + 1, u} P.Cond} {q : P.Cond} :
    (∃ i, (P.decodeName x).child i = τ ∧ (P.decodeName x).cond i = q) ↔
      ∃ σ, pair σ q.val ∈ x ∧ P.decodeName σ = τ := by
  rw [decodeName]
  simp only [PName.child_mk, PName.cond_mk]
  constructor
  · rintro ⟨⟨i, hi⟩, hτ, rfl⟩
    have hmem := mk_func_out_mem x i
    rw [hi.choose_spec.choose_spec.2] at hmem
    exact ⟨_, hmem, hτ⟩
  · rintro ⟨σ, hσ, rfl⟩
    -- The pair `⟨σ, q⟩ ∈ x` is represented by a child of the pre-set `x.out`.
    rw [← mk_out x, ← mk_out (pair σ q.val), mk_mem_iff, PSet.mem_def] at hσ
    obtain ⟨i, hi'⟩ := hσ
    have hi : ZFSet.mk (x.out.Func i) = pair σ q.val := (sound hi').symm.trans (mk_out _)
    have hex : ∃ σ, ∃ p ∈ (P.carrier : ZFSet.{u}), ZFSet.mk (x.out.Func i) = pair σ p :=
      ⟨σ, q.val, q.mem_carrier, hi⟩
    obtain ⟨h₁, h₂⟩ := pair_inj.1 (hi.symm.trans hex.choose_spec.choose_spec.2)
    exact ⟨⟨i, hex⟩, by rw [← h₁], Cond.ext h₂.symm⟩

/-- Each child of the name coded by `x` is decoded from the first entry of a pair in `x`, whose
second entry is the condition the child carries. -/
theorem exists_pair_mem_of_decodeName (i : (P.decodeName x).Index) :
    ∃ σ, pair σ ((P.decodeName x).cond i).val ∈ x ∧ P.decodeName σ = (P.decodeName x).child i :=
  exists_child_decodeName_iff.1 ⟨i, rfl, rfl⟩

/-- A pair `⟨σ, q⟩ ∈ x` with `q` a condition gives a child of the name coded by `x`: the name
coded by `σ`, carrying `q`. -/
theorem exists_child_decodeName_of_pair_mem {q : P.Cond} (h : pair σ q.val ∈ x) :
    ∃ i, (P.decodeName x).child i = P.decodeName σ ∧ (P.decodeName x).cond i = q :=
  exists_child_decodeName_iff.2 ⟨σ, h, rfl⟩

/-- A property holds of every child of the name coded by `x`, together with its condition, exactly
when it holds of the name coded by `σ` and the condition `a` for every pair `⟨σ, a⟩ ∈ x` with `a` a
condition. -/
theorem forall_index_decodeName_iff {φ : P.Cond → PName.{u + 1, u} P.Cond → Prop} :
    (∀ i, φ ((P.decodeName x).cond i) ((P.decodeName x).child i)) ↔
      ∀ σ (a : P.Cond), pair σ a.val ∈ x → φ a (P.decodeName σ) := by
  refine ⟨fun h σ a hσ ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, hc, ha⟩ := exists_child_decodeName_of_pair_mem hσ
    exact hc ▸ ha ▸ h i
  · obtain ⟨σ, hσ, he⟩ := exists_pair_mem_of_decodeName i
    exact he ▸ h σ _ hσ

/-- A property holds of some child of the name coded by `x`, together with its condition, exactly
when it holds of the name coded by `σ` and the condition `a` for some pair `⟨σ, a⟩ ∈ x` with `a` a
condition. -/
theorem exists_index_decodeName_iff {φ : P.Cond → PName.{u + 1, u} P.Cond → Prop} :
    (∃ i, φ ((P.decodeName x).cond i) ((P.decodeName x).child i)) ↔
      ∃ σ, ∃ a : P.Cond, pair σ a.val ∈ x ∧ φ a (P.decodeName σ) := by
  refine ⟨fun ⟨i, h⟩ ↦ ?_, fun ⟨σ, a, hσ, h⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, he⟩ := exists_pair_mem_of_decodeName i
    exact ⟨σ, _, hσ, he ▸ h⟩
  · obtain ⟨i, hc, ha⟩ := exists_child_decodeName_of_pair_mem hσ
    exact ⟨i, hc ▸ ha ▸ h⟩

/-! ### Valuations of decoded names -/

/-- A pre-set belongs to the valuation of the name coded by `x` at `G` exactly when it is
equivalent to the valuation of the name coded by `σ`, for some pair `⟨σ, q⟩ ∈ x` with `q ∈ G`. -/
theorem mem_val_decodeName_iff {G : Set P.Cond} {z : PSet.{u}} :
    z ∈ (P.decodeName x).val G ↔
      ∃ σ, ∃ q ∈ G, pair σ q.val ∈ x ∧ z.Equiv ((P.decodeName σ).val G) := by
  rw [PName.mem_val_iff]
  constructor
  · rintro ⟨i, hi, hz⟩
    obtain ⟨σ, hσ, he⟩ := exists_pair_mem_of_decodeName i
    exact ⟨σ, _, hi, hσ, he ▸ hz⟩
  · rintro ⟨σ, q, hq, hσ, hz⟩
    obtain ⟨i, hc, hp⟩ := exists_child_decodeName_of_pair_mem hσ
    exact ⟨i, hp ▸ hq, hc ▸ hz⟩

/-- **Valuations computed on codes.** A set belongs to the valuation of the name coded by `x` at
`G` exactly when it is the valuation of the name coded by `σ`, for some pair `⟨σ, q⟩ ∈ x` with
`q ∈ G`. -/
theorem mem_mk_val_decodeName_iff {G : Set P.Cond} {z : ZFSet.{u}} :
    z ∈ ZFSet.mk ((P.decodeName x).val G) ↔
      ∃ σ, ∃ q ∈ G, pair σ q.val ∈ x ∧ z = ZFSet.mk ((P.decodeName σ).val G) := by
  rw [← mk_out z, mk_mem_iff, mem_val_decodeName_iff]
  simp only [ZFSet.eq]

/-! ### The canonical ground-name domain -/

variable (P) in
/-- The **canonical ground-name domain** of a preorder coded in `M`: the poset names decoded from
the name codes that are elements of `M`. For a transitive `M` these are the names coded
hereditarily in the ground (`TauCeti.Forcing.CodedPreorder.subnameClosed_groundNames`). Formula
forcing over the ground quantifies over this family, and the generic extension consists of the
valuations of its members. -/
noncomputable def groundNames : Set (PName.{u + 1, u} P.Cond) :=
  P.decodeName '' {x | x ∈ M ∧ P.IsNameCode x}

theorem mem_groundNames_iff {τ : PName.{u + 1, u} P.Cond} :
    τ ∈ P.groundNames ↔ ∃ x ∈ M, P.IsNameCode x ∧ P.decodeName x = τ := by
  rw [groundNames]
  exact ⟨fun ⟨x, ⟨h₁, h₂⟩, h₃⟩ ↦ ⟨x, h₁, h₂, h₃⟩, fun ⟨x, h₁, h₂, h₃⟩ ↦ ⟨x, ⟨h₁, h₂⟩, h₃⟩⟩

/-- The name coded by a name code in `M` is a ground name. -/
theorem decodeName_mem_groundNames (hxM : x ∈ M) (hx : P.IsNameCode x) :
    P.decodeName x ∈ P.groundNames :=
  ⟨x, ⟨hxM, hx⟩, rfl⟩

/-- A universal quantifier over the ground names is a universal quantifier over the name codes in
`M`. -/
theorem forall_groundNames_iff {Φ : P.groundNames → Prop} :
    (∀ τ, Φ τ) ↔ ∀ x : M, ∀ hx : P.IsNameCode x,
      Φ ⟨P.decodeName x, decodeName_mem_groundNames x.prop hx⟩ := by
  refine ⟨fun h x hx ↦ h _, fun h ⟨τ, hτ⟩ ↦ ?_⟩
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  exact h ⟨x, hxM⟩ hx

/-- An existential quantifier over the ground names is an existential quantifier over the name
codes in `M`. -/
theorem exists_groundNames_iff {Φ : P.groundNames → Prop} :
    (∃ τ, Φ τ) ↔ ∃ x : M, ∃ hx : P.IsNameCode x,
      Φ ⟨P.decodeName x, decodeName_mem_groundNames x.prop hx⟩ := by
  refine ⟨fun ⟨⟨τ, hτ⟩, h⟩ ↦ ?_, fun ⟨x, hx, h⟩ ↦ ⟨_, h⟩⟩
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  exact ⟨⟨x, hxM⟩, hx, h⟩

/-- Every family of ground names has a family of codes in `M`. -/
theorem exists_isNameCode_decodeName_eq {β : Type*} (τ : β → P.groundNames) :
    ∃ c : β → M, ∀ i, P.IsNameCode (c i) ∧ P.decodeName (c i) = τ i := by
  have h (i : β) : ∃ x : M, P.IsNameCode x ∧ P.decodeName x = τ i := by
    obtain ⟨x, hxM, hx, he⟩ := mem_groundNames_iff.1 (τ i).prop
    exact ⟨⟨x, hxM⟩, hx, he⟩
  choose c hc using h
  exact ⟨c, hc⟩

/-- **The ground names are closed under subnames.** Over a transitive set, every child of a ground
name is a ground name. -/
theorem subnameClosed_groundNames (hM : M.IsTransitive) : PName.SubnameClosed P.groundNames := by
  rw [PName.subnameClosed_iff]
  rintro _ ⟨x, ⟨hxM, hx⟩, rfl⟩ i
  obtain ⟨σ, hσ, he⟩ := exists_pair_mem_of_decodeName i
  exact he ▸ decodeName_mem_groundNames (hM.mem_of_pair_mem_left (hM.mem_trans hσ hxM))
    (hx.of_pair_mem hσ).1

/-! ### Rank bounds -/

variable (P) in
/-- The name coded by a set `x` has rank at most the rank of `x`: its children are coded by the
first entries of pairs in `x`. -/
theorem rank_decodeName_le (x : ZFSet.{u}) : (P.decodeName x).rank ≤ rank x := by
  refine PName.rank_le_iff.2 fun i ↦ ?_
  obtain ⟨σ, hσ, he⟩ := exists_pair_mem_of_decodeName i
  have hlt : rank σ < rank x := (rank_lt_rank_pair_left _ _).trans (rank_lt_of_mem hσ)
  rw [← he]
  exact (rank_decodeName_le σ).trans_lt hlt
termination_by rank x

variable (P) in
/-- **Rank bound for valuations of decoded names.** At any set of conditions, the valuation of the
name coded by `x` has rank at most the rank of `x`. -/
theorem rank_mk_val_decodeName_le (x : ZFSet.{u}) (G : Set P.Cond) :
    rank (ZFSet.mk ((P.decodeName x).val G)) ≤ rank x := by
  rw [rank_mk]
  exact ((P.decodeName x).rank_val_le G).trans (P.rank_decodeName_le x)

/-- **Ranks of the sets of the extension.** At any set of conditions, in particular at a generic
filter, the valuation of a ground name has rank strictly smaller than the rank of `M`. -/
theorem rank_mk_val_lt_rank {τ : PName.{u + 1, u} P.Cond} (hτ : τ ∈ P.groundNames)
    (G : Set P.Cond) : rank (ZFSet.mk (τ.val G)) < rank M := by
  obtain ⟨x, hxM, -, rfl⟩ := mem_groundNames_iff.1 hτ
  exact (P.rank_mk_val_decodeName_le x G).trans_lt (rank_lt_of_mem hxM)

/-- **The ordinals of the extension lie below the rank of the ground.** An ordinal that is the
valuation of a ground name, at any set of conditions, is smaller than the rank of `M`. -/
theorem mk_val_mem_toZFSet_rank {τ : PName.{u + 1, u} P.Cond} (hτ : τ ∈ P.groundNames)
    {G : Set P.Cond} (ho : (ZFSet.mk (τ.val G)).IsOrdinal) :
    ZFSet.mk (τ.val G) ∈ (rank M).toZFSet := by
  rw [← ho.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 (rank_mk_val_lt_rank hτ G)

/-! ### Canonical names -/

/-- A check code relative to a condition is a name code. -/
theorem isNameCode_checkCode (ho : o ∈ (P.carrier : ZFSet.{u})) (y : ZFSet.{u}) :
    P.IsNameCode (checkCode o y) := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    refine isNameCode_iff.2 fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_checkCode.1 hw
    exact ⟨_, o, ho, rfl, ih z hz⟩

/-- **The valuation of a canonical name.** At a set of conditions containing the condition `q`,
in practice a filter of a preorder in which `q` is a weakest condition, the name coded by the check
code of `y` relative to `q` has valuation `y`. -/
@[simp]
theorem mk_val_decodeName_checkCode {q : P.Cond} {G : Set P.Cond} (hq : q ∈ G) (y : ZFSet.{u}) :
    ZFSet.mk ((P.decodeName (checkCode q.val y)).val G) = y := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    ext w
    rw [mem_mk_val_decodeName_iff]
    constructor
    · rintro ⟨σ, q, -, hσ, rfl⟩
      obtain ⟨z, hz, he⟩ := mem_checkCode.1 hσ
      obtain ⟨rfl, -⟩ := pair_inj.1 he
      rwa [ih z hz]
    · intro hw
      exact ⟨checkCode q.val w, q, hq, mem_checkCode.2 ⟨w, hw, rfl⟩, (ih w hw).symm⟩

variable (P) in
/-- The code of the canonical name of the generic filter, relative to a set `o`, in practice the
code of a weakest condition: the set of ordered pairs `⟨checkCode o p, p⟩` of the check code of each
condition with that condition. -/
noncomputable def genericCode (o : ZFSet.{u}) : ZFSet.{u} :=
  range fun p : (P.carrier : ZFSet.{u}) ↦ pair (checkCode o p.val) p.val

/-- The elements of the generic code are the pairs `⟨checkCode o p, p⟩` for the conditions `p`. -/
@[simp]
theorem mem_genericCode {w : ZFSet.{u}} :
    w ∈ P.genericCode o ↔ ∃ p : P.Cond, pair (checkCode o p.val) p.val = w := by
  rw [genericCode, mem_range]
  exact ⟨fun ⟨p, h⟩ ↦ ⟨⟨p.val, p.property⟩, h⟩, fun ⟨p, h⟩ ↦ ⟨⟨p.val, p.mem_carrier⟩, h⟩⟩

/-- The generic code relative to a condition is a name code. -/
theorem isNameCode_genericCode (ho : o ∈ (P.carrier : ZFSet.{u})) :
    P.IsNameCode (P.genericCode o) := by
  refine isNameCode_iff.2 fun w hw ↦ ?_
  obtain ⟨p, rfl⟩ := mem_genericCode.1 hw
  exact ⟨_, p.val, p.mem_carrier, rfl, isNameCode_checkCode ho _⟩

/-- **The valuation of the generic name.** At a set `G` of conditions containing the condition
`o`, the name coded by the generic code relative to `o` has as elements exactly the codes of the
members of `G`. -/
theorem mem_mk_val_decodeName_genericCode_iff {o : P.Cond} {G : Set P.Cond} (ho : o ∈ G)
    {z : ZFSet.{u}} :
    z ∈ ZFSet.mk ((P.decodeName (P.genericCode o.val)).val G) ↔ ∃ q ∈ G, q.val = z := by
  rw [mem_mk_val_decodeName_iff]
  constructor
  · rintro ⟨σ, q, hq, hσ, rfl⟩
    obtain ⟨p, he⟩ := mem_genericCode.1 hσ
    obtain ⟨rfl, hp⟩ := pair_inj.1 he
    exact ⟨q, hq, by rw [mk_val_decodeName_checkCode ho, hp]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨checkCode o.val q.val, q, hq, mem_genericCode.2 ⟨q, rfl⟩,
      (mk_val_decodeName_checkCode ho _).symm⟩

/-! ### Canonical names in a ground model -/

section Ground

open FirstOrder Language

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Name codes are definable over the ground.** Over a transitive model `M` of ZF, being a name
code, for an element of `M`, is definable over `M`, with the set of conditions as a parameter. -/
theorem definable_isNameCode :
    (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | P.IsNameCode (v 0)} := by
  -- Being a name code is determined by the name codes of smaller rank.
  refine hM.definable_of_rank_recursion (R := fun x S ↦
    ∀ z ∈ x, ∃ σ, ∃ p ∈ (P.carrier : ZFSet.{u}), z = pair σ p ∧ σ ∈ S) (fun x hx ↦ ?_) ?_
  · rw [isNameCode_iff]
    refine forall₂_congr fun z hz ↦ exists_congr fun σ ↦ exists_congr fun p ↦
      and_congr_right fun _ ↦ and_congr_right fun he ↦ ?_
    subst he
    rw [mem_sep, mem_inter, mem_vonNeumann]
    exact ⟨fun h ↦ ⟨⟨hM.mem_of_pair_mem_left (hM.mem_trans hz hx),
      (rank_lt_rank_pair_left _ _).trans (rank_lt_of_mem hz)⟩, h⟩, fun h ↦ h.2⟩
  · have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ z : M,
        (z : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) → ∃ σ p : M, (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧
          (z : ZFSet.{u}) = pair (σ : ZFSet.{u}) p ∧ (σ : ZFSet.{u}) ∈ (v 1 : ZFSet.{u})} :=
      Set.Definable.ofPred_forall (L := Language.set) <| (definable_mem _ _ _).ofPred_imp <|
        Set.Definable.ofPred_exists (L := Language.set) <|
        Set.Definable.ofPred_exists (L := Language.set) <| (P.definable_mem_carrier _).inter <|
        (hM.definable_eq_pair _ _ _ _).inter (definable_mem _ _ _)
    convert hdef using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h z hz
      obtain ⟨σ, p, hp, he, hσ⟩ := h z hz
      have hpM := hM.mem_trans hz (v 0).prop
      rw [he] at hpM
      exact ⟨⟨σ, hM.mem_of_pair_mem_left hpM⟩, ⟨p, hM.mem_of_pair_mem_right hpM⟩, hp, he, hσ⟩
    · intro h z hz
      obtain ⟨σ, p, hp, he, hσ⟩ := h ⟨z, hM.mem_trans hz (v 0).prop⟩ hz
      exact ⟨σ, p, hp, he, hσ⟩

/-- **The generic code in a transitive model of ZF.** Relative to an element `o` of a transitive
model `M` of ZF, the code of the canonical name of the generic filter is an element of `M`. -/
theorem genericCode_mem (ho : o ∈ M) : P.genericCode o ∈ M := by
  -- The generic code is the range of `p ↦ ⟨checkCode o p, p⟩` on the conditions, whose graph is
  -- definable through that of the check code.
  have hdef : (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = pair (checkCode o (v 0)) (v 0)} := by
    have hcheck : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
        (w (Sum.inr ()) : ZFSet.{u}) = checkCode o (w (Sum.inl 0))} := by
      simpa using (definable_eq_checkCode hM ho).preimage_comp ![Sum.inl 0, Sum.inr ()]
    have h : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∃ c : M,
        (c : ZFSet.{u}) = checkCode o (v 0) ∧ (v 1 : ZFSet.{u}) = pair c (v 0)} :=
      Set.Definable.ofPred_exists (L := Language.set)
        (hcheck.inter (hM.definable_eq_pair Set.univ _ _ _))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨_, checkCode_mem hM ho (v 0).prop⟩, rfl, h⟩, fun ⟨_, hc, h⟩ ↦ hc ▸ h⟩
  have hp {p : ZFSet.{u}} (hp : p ∈ (P.carrier : ZFSet.{u})) : p ∈ M :=
    hM.mem_trans hp P.carrier.prop
  unfold genericCode
  exact hM.range_mem_of_definable hdef P.carrier.prop fun p hpC ↦
    hM.pair_mem (checkCode_mem hM ho (hp hpC)) (hp hpC)

/-- Over a transitive model of ZF, the canonical name of an element of the model, built from a
condition, is a ground name. -/
theorem decodeName_checkCode_mem_groundNames (ho : o ∈ (P.carrier : ZFSet.{u})) {y : ZFSet.{u}}
    (hy : y ∈ M) : P.decodeName (checkCode o y) ∈ P.groundNames :=
  decodeName_mem_groundNames (checkCode_mem hM (hM.mem_trans ho P.carrier.prop) hy)
    (isNameCode_checkCode ho y)

/-- Over a transitive model of ZF, the canonical name of the generic filter, built from a
condition, is a ground name. -/
theorem decodeName_genericCode_mem_groundNames (ho : o ∈ (P.carrier : ZFSet.{u})) :
    P.decodeName (P.genericCode o) ∈ P.groundNames :=
  decodeName_mem_groundNames (genericCode_mem hM (hM.mem_trans ho P.carrier.prop))
    (isNameCode_genericCode ho)

/-- **The ground model lies in the extension.** Over a transitive model `M` of ZF, every element of
`M` is the valuation of a ground name at each nonempty set of conditions, such as a filter: the
canonical name built from one of its members. -/
theorem exists_mem_groundNames_mk_val_eq {G : Set P.Cond} (hG : G.Nonempty) {y : ZFSet.{u}}
    (hy : y ∈ M) : ∃ τ ∈ P.groundNames, ZFSet.mk (τ.val G) = y := by
  obtain ⟨q, hq⟩ := hG
  exact ⟨_, decodeName_checkCode_mem_groundNames hM q.mem_carrier hy,
    mk_val_decodeName_checkCode hq y⟩

/-- **The generic filter lies in the extension.** Over a transitive model `M` of ZF, the set of
codes of the members of a nonempty set `G` of conditions, such as a filter, is the valuation at
`G` of a ground name: the canonical name of the generic filter built from a member of `G`. -/
theorem exists_mem_groundNames_forall_mem_mk_val_iff {G : Set P.Cond} (hG : G.Nonempty) :
    ∃ τ ∈ P.groundNames, ∀ z, z ∈ ZFSet.mk (τ.val G) ↔ ∃ q ∈ G, q.val = z := by
  obtain ⟨o, ho⟩ := hG
  exact ⟨_, decodeName_genericCode_mem_groundNames hM o.mem_carrier,
    fun _ ↦ mem_mk_val_decodeName_genericCode_iff ho⟩

/-- In a transitive model of ZF, for elements `o` and `X` of the model, the condition that
`w = ⟨checkCode o z, p⟩` for some pair `⟨p, z⟩ ∈ X` is definable over the model. -/
private theorem definable_exists_eq_pair_checkCode_and_pair_mem (hoM : o ∈ M) {X : ZFSet.{u}}
    (hX : X ∈ M) : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M |
      ∃ p z : ZFSet.{u}, (v 0 : ZFSet.{u}) = pair (checkCode o z) p ∧ pair p z ∈ X} := by
  have hcheck : (Set.univ : Set M).Definable Language.set
      {w : ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit → M |
        (w (Sum.inr ()) : ZFSet.{u}) = checkCode o (w (Sum.inl (Sum.inr ())))} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp
      ![Sum.inl (Sum.inr ()), Sum.inr ()]
  have hXdef : (Set.univ : Set M).Definable Language.set
      {w : ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit → M |
        pair (w (Sum.inl (Sum.inl (Sum.inr ()))) : ZFSet.{u}) (w (Sum.inl (Sum.inr ()))) ∈ X} :=
    Set.Definable.ofPred_const (L := Language.set)
      (p := fun (w : ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit → M) (Y : M) ↦
        pair (w (Sum.inl (Sum.inl (Sum.inr ()))) : ZFSet.{u}) (w (Sum.inl (Sum.inr ()))) ∈
          (Y : ZFSet.{u}))
      (hM.definable_pair_mem _ _ _ _) (Set.mem_univ ⟨X, hX⟩)
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ p z c : M,
      (c : ZFSet.{u}) = checkCode o z ∧ (v 0 : ZFSet.{u}) = pair (c : ZFSet.{u}) p ∧
        pair (p : ZFSet.{u}) z ∈ X} :=
    .ofPred_exists <| .ofPred_exists <| .ofPred_exists <|
      hcheck.inter ((hM.definable_eq_pair _ _ _ _).inter hXdef)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, z, hv, hpz⟩ ↦ ?_, fun ⟨p, z, _, hc, hv, hpz⟩ ↦ ⟨p, z, hc ▸ hv, hpz⟩⟩
  have hpzM := hM.mem_trans hpz hX
  exact ⟨⟨p, hM.mem_of_pair_mem_left hpzM⟩, ⟨z, hM.mem_of_pair_mem_right hpzM⟩,
    ⟨_, checkCode_mem hM hoM (hM.mem_of_pair_mem_right hpzM)⟩, rfl, hv, hpz⟩

/-- In a transitive model `M` of ZF, the **section** `{z | ⟨p, z⟩ ∈ X for some p ∈ G}` of an
element `X` of `M` over a set `G` of conditions, such as a filter, is the valuation at `G` of a
ground name. For nonempty `G` this is the name with a child, the canonical name of `z` built from a
member of `G`, carrying the condition `p` for each `⟨p, z⟩ ∈ X`; for empty `G` both sides are
empty. Hence it belongs to the generic extension. -/
theorem exists_mem_groundNames_forall_mem_mk_val_iff_exists_pair_mem {G : Set P.Cond}
    {X : ZFSet.{u}} (hX : X ∈ M) :
    ∃ τ ∈ P.groundNames, ∀ z, z ∈ ZFSet.mk (τ.val G) ↔ ∃ p ∈ G, pair p.val z ∈ X := by
  obtain rfl | ⟨o, ho⟩ := G.eq_empty_or_nonempty
  · -- At the empty set of conditions, every name has empty valuation.
    exact ⟨_, decodeName_mem_groundNames hM.empty_mem isNameCode_empty, fun z ↦ by
      simp [mem_mk_val_decodeName_iff]⟩
  have hoM := o.val_mem hM
  -- The check codes of the second entries of the pairs in `X`.
  set Ch := range fun z : ⋃₀ ⋃₀ X ↦ checkCode o.val z.val
  have hChM : Ch ∈ M :=
    hM.range_mem_of_definable (definable_eq_checkCode hM hoM) (hM.sUnion_mem (hM.sUnion_mem hX))
      fun z hz ↦ checkCode_mem hM hoM (hM.mem_trans hz (hM.sUnion_mem (hM.sUnion_mem hX)))
  have hsnd {p z : ZFSet.{u}} (h : pair p z ∈ X) : checkCode o.val z ∈ Ch :=
    mem_range.2 ⟨⟨z, mem_sUnion_of_mem (mem_pair.2 (.inr rfl))
      (mem_sUnion_of_mem (pair_mem_pair p z) h)⟩, rfl⟩
  -- The code of the name: the pairs `⟨checkCode o z, p⟩` for `⟨p, z⟩ ∈ X`.
  set y := (ZFSet.prod Ch P.carrier).sep fun w ↦ ∃ p z, w = pair (checkCode o.val z) p ∧
    pair p z ∈ X
  have hyM : y ∈ M := hM.sep_mem_of_definable
    (definable_exists_eq_pair_checkCode_and_pair_mem hM hoM hX) (hM.prod_mem hChM P.carrier.prop)
  have hy : P.IsNameCode y := isNameCode_iff.2 fun w hw ↦ by
    obtain ⟨hw, p, z, rfl, -⟩ := mem_sep.1 hw
    exact ⟨_, p, (pair_mem_prod.1 hw).2, rfl, isNameCode_checkCode o.mem_carrier z⟩
  refine ⟨_, decodeName_mem_groundNames hyM hy, fun z ↦ ?_⟩
  rw [mem_mk_val_decodeName_iff]
  constructor
  · rintro ⟨σ, q, hq, hσ, rfl⟩
    obtain ⟨-, p, z, he, hpz⟩ := mem_sep.1 hσ
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨q, hq, by rwa [mk_val_decodeName_checkCode ho]⟩
  · rintro ⟨p, hp, hpz⟩
    exact ⟨checkCode o.val z, p, hp,
      mem_sep.2 ⟨pair_mem_prod.2 ⟨hsnd hpz, p.mem_carrier⟩, p.val, z, rfl, hpz⟩,
      (mk_val_decodeName_checkCode ho z).symm⟩

/-- In a transitive model `M` of ZF, for an element `b` of `M`, the pairs `⟨μ, p⟩` of a name code
`μ ∈ b` and a condition `p` code a ground name, whose valuation at a nonempty set of conditions
contains the valuations of the names coded in `b`. -/
theorem exists_mem_groundNames_forall_mem_mk_val {b : ZFSet.{u}} (hbM : b ∈ M) :
    ∃ ρ ∈ P.groundNames, ∀ G : Set P.Cond, G.Nonempty → ∀ μ ∈ b, P.IsNameCode μ →
      ZFSet.mk ((P.decodeName μ).val G) ∈ ZFSet.mk (ρ.val G) := by
  have hyM : prod (b.sep P.IsNameCode) P.carrier ∈ M :=
    hM.prod_mem (hM.sep_mem_of_definable (definable_isNameCode hM) hbM) P.carrier.prop
  have hy : P.IsNameCode (prod (b.sep P.IsNameCode) P.carrier) := by
    refine isNameCode_iff.2 fun z hz ↦ ?_
    obtain ⟨μ, hμ, p, hp, rfl⟩ := mem_prod.1 hz
    exact ⟨μ, p, hp, rfl, (mem_sep.1 hμ).2⟩
  refine ⟨_, decodeName_mem_groundNames hyM hy, fun G ⟨p, hp⟩ μ hμb hμ ↦ ?_⟩
  exact mem_mk_val_decodeName_iff.2
    ⟨μ, p, hp, pair_mem_prod.2 ⟨mem_sep.2 ⟨hμb, hμ⟩, p.mem_carrier⟩, rfl⟩

/-- **The extension has the same ordinals as the ground.** Over a transitive model `M` of ZF, at a
nonempty set `G` of conditions, such as a filter, a von Neumann ordinal is the valuation of a
ground name exactly when it belongs to `M`. -/
theorem exists_mem_groundNames_mk_val_eq_iff {G : Set P.Cond} (hG : G.Nonempty) {x : ZFSet.{u}}
    (hx : x.IsOrdinal) : (∃ τ ∈ P.groundNames, ZFSet.mk (τ.val G) = x) ↔ x ∈ M := by
  refine ⟨?_, P.exists_mem_groundNames_mk_val_eq hM hG⟩
  rintro ⟨τ, hτ, rfl⟩
  exact (hM.mem_iff_mem_toZFSet_rank hx).2 (P.mk_val_mem_toZFSet_rank hτ hx)

/-- Over a transitive model `M` of ZF, let `R` be a relation between two names and a condition,
definable over `M` in the codes of the names, as atomic forcing is, and let `τ` be a ground name.
For a condition `o`, the relation between elements `y` and `q` of `M` saying that `q` is a
condition and `R` relates the canonical name of `y` built from `o`, the name `τ` and `q`, is
definable over `M`. -/
theorem definable_decodeName_checkCode {o : P.Cond} {τ : PName.{u + 1, u} P.Cond}
    {R : PName.{u + 1, u} P.Cond → PName.{u + 1, u} P.Cond → P.Cond → Prop}
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      ∃ h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        R (P.decodeName (v 1)) (P.decodeName (v 2)) ⟨v 0, h⟩})
    (hτ : τ ∈ P.groundNames) {β : Type} (i j : β) :
    (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        R (P.decodeName (checkCode o.val (v i))) τ ⟨v j, h⟩} := by
  obtain ⟨t, ht, -, rfl⟩ := mem_groundNames_iff.1 hτ
  have hoM := o.val_mem hM
  have hcheck {γ : Type} (a b : γ) : (Set.univ : Set M).Definable Language.set
      {w : γ → M | (w b : ZFSet.{u}) = checkCode o.val (w a)} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp ![a, b]
  have hR' {γ : Type} (a b c : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        R (P.decodeName (w b)) (P.decodeName (w c)) ⟨w a, h⟩} := by
    simpa using hR.preimage_comp ![a, b, c]
  -- The canonical name of `y` is coded by an element `c` of `M`; the code `t` of `τ` is a
  -- parameter.
  have hdef {γ : Type} (a b k : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (w a) ∧
        ∃ h : (w b : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          R (P.decodeName c) (P.decodeName (w k)) ⟨w b, h⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) <| (hcheck _ _).inter (hR' _ _ _)
  -- The parameter `t` fills the last variable of `hdef`.
  have hpar : (Set.univ : Set M).DefinableMap Language.set
      fun (v : β → M) ↦ Sum.elim (v ∘ ![i, j]) ![⟨t, ht⟩] := fun
    | .inl _ => Set.DefinableFun.proj Language.set
    | .inr _ => Language.set.definableFun_const _ (Set.mem_univ _)
  convert (hdef (.inl 0) (.inl 1) (.inr 0)).preimage_map hpar using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hR⟩
    exact ⟨⟨_, checkCode_mem hM hoM (v i).prop⟩, rfl, h, hR⟩
  · rintro ⟨c, hc, h, hR⟩
    rw [hc] at hR
    exact ⟨h, hR⟩

end Ground

end CodedPreorder

end TauCeti.Forcing
