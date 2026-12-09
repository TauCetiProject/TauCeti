/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.Forcing.CodedPreorder
public import TauCeti.SetTheory.Forcing.PName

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
decodings of the name codes that are elements of `M`: the names coded hereditarily in the ground.
For a transitive `M` it is closed under subnames
(`TauCeti.Forcing.CodedPreorder.subnameClosed_groundNames`), so the valuations of ground names at
any set of conditions form a transitive family. This is the family of names over which the forcing
relation of a ground model quantifies, and whose valuations at a generic filter form the generic
extension. An arbitrary family of poset names, or the family of all of them, would not do: the
ground model sees only the names it codes.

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

Both are name codes as soon as `o` is a condition. Whether they are elements of `M`, and hence
codes of ground names, is a closure property of `M` under these recursions, which this file does
not address.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsNameCode`: name codes, characterized by
  `TauCeti.Forcing.CodedPreorder.isNameCode_iff`.
* `TauCeti.Forcing.CodedPreorder.decodeName`: the poset name coded by a set, characterized by
  `TauCeti.Forcing.CodedPreorder.exists_child_decodeName_iff`.
* `TauCeti.Forcing.CodedPreorder.groundNames`: the canonical ground-name domain, and
  `TauCeti.Forcing.CodedPreorder.subnameClosed_groundNames`: it is closed under subnames, and
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_eq_of_mem`: the valuations of its members
  form a transitive family.
* `TauCeti.Forcing.CodedPreorder.mem_val_decodeName_iff`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_iff`: valuations of decoded names.
* `TauCeti.Forcing.checkCode`, `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_checkCode`: check
  codes and their valuations.
* `TauCeti.Forcing.CodedPreorder.genericCode`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_genericCode_iff`: the code of the
  canonical name of the generic filter and its valuation.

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
  -- The first entry `σ` of the pair `⟨σ, p⟩ ∈ x` lies in `{σ} ∈ ⟨σ, p⟩ ∈ x`.
  have hmem : ZFSet.mk (x.out.Func i.val) ∈ x := by
    have h := mk_mem_iff.2 (PSet.func_mem x.out i.val)
    rwa [mk_out] at h
  rw [i.property.choose_spec.choose_spec.2] at hmem
  exact (rank_lt_of_mem (mem_singleton.2 rfl)).trans <|
    (rank_lt_of_mem (by simp [pair])).trans (rank_lt_of_mem hmem)

/-- **The children of a decoded name.** The name coded by `x` has a child `τ` carrying the
condition `q` exactly when `x` contains the pair `⟨σ, q⟩` for some `σ` coding `τ`. -/
theorem exists_child_decodeName_iff {τ : PName.{u + 1, u} P.Cond} {q : P.Cond} :
    (∃ i, (P.decodeName x).child i = τ ∧ (P.decodeName x).cond i = q) ↔
      ∃ σ, pair σ q.val ∈ x ∧ P.decodeName σ = τ := by
  rw [decodeName]
  simp only [PName.child_mk, PName.cond_mk]
  constructor
  · rintro ⟨⟨i, hi⟩, hτ, rfl⟩
    have hmem : ZFSet.mk (x.out.Func i) ∈ x := by
      have h := mk_mem_iff.2 (PSet.func_mem x.out i)
      rwa [mk_out] at h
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
the name codes that are elements of `M`, the names coded hereditarily in the ground. Formula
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

/-- **The ground names are closed under subnames.** Over a transitive set, every child of a ground
name is a ground name. -/
theorem subnameClosed_groundNames (hM : M.IsTransitive) : PName.SubnameClosed P.groundNames := by
  rw [PName.subnameClosed_iff]
  rintro _ ⟨x, ⟨hxM, hx⟩, rfl⟩ i
  obtain ⟨σ, hσ, he⟩ := exists_pair_mem_of_decodeName i
  -- By transitivity, `σ ∈ {σ} ∈ ⟨σ, q⟩ ∈ x ∈ M` gives `σ ∈ M`.
  have hσM : σ ∈ M := hM.mem_trans (mem_singleton.2 rfl) <|
    hM.mem_trans (by simp [pair] : ({σ} : ZFSet.{u}) ∈ pair σ _) (hM.mem_trans hσ hxM)
  exact he ▸ decodeName_mem_groundNames hσM (hx.of_pair_mem hσ).1

/-- Over a transitive set, the valuations of ground names at any set of conditions form a
transitive family: each element of the valuation of a ground name is the valuation of a ground
name. -/
theorem exists_mem_groundNames_eq_of_mem (hM : M.IsTransitive) {τ : PName.{u + 1, u} P.Cond}
    (hτ : τ ∈ P.groundNames) {G : Set P.Cond} {z : ZFSet.{u}} (hz : z ∈ ZFSet.mk (τ.val G)) :
    ∃ σ ∈ P.groundNames, z = ZFSet.mk (σ.val G) := by
  rw [← mk_out z, mk_mem_iff] at hz
  obtain ⟨σ, hσ, he⟩ := (subnameClosed_groundNames hM).exists_mem_equiv_val_of_mem_val hτ hz
  exact ⟨σ, hσ, (mk_out z).symm.trans (sound he)⟩

/-! ### Canonical names -/

/-- A check code relative to a condition is a name code. -/
theorem isNameCode_checkCode (ho : o ∈ (P.carrier : ZFSet.{u})) (y : ZFSet.{u}) :
    P.IsNameCode (checkCode o y) := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    refine isNameCode_iff.2 fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_checkCode.1 hw
    exact ⟨_, o, ho, rfl, ih z hz⟩

/-- **The valuation of a canonical name.** At a set of conditions containing the condition `o`,
in practice a filter of a preorder in which `o` is a weakest condition, the name coded by the check
code of `y` has valuation `y`. -/
theorem mk_val_decodeName_checkCode {ho : o ∈ (P.carrier : ZFSet.{u})} {G : Set P.Cond}
    (hG : ⟨o, ho⟩ ∈ G) (y : ZFSet.{u}) : ZFSet.mk ((P.decodeName (checkCode o y)).val G) = y := by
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
      exact ⟨checkCode o w, _, hG, mem_checkCode.2 ⟨w, hw, rfl⟩, (ih w hw).symm⟩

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
`o`, the name coded by the generic code has as elements exactly the codes of the members of `G`. -/
theorem mem_mk_val_decodeName_genericCode_iff {ho : o ∈ (P.carrier : ZFSet.{u})}
    {G : Set P.Cond} (hG : ⟨o, ho⟩ ∈ G) {z : ZFSet.{u}} :
    z ∈ ZFSet.mk ((P.decodeName (P.genericCode o)).val G) ↔ ∃ q ∈ G, q.val = z := by
  rw [mem_mk_val_decodeName_iff]
  constructor
  · rintro ⟨σ, q, hq, hσ, rfl⟩
    obtain ⟨p, he⟩ := mem_genericCode.1 hσ
    obtain ⟨rfl, hp⟩ := pair_inj.1 he
    exact ⟨q, hq, by rw [mk_val_decodeName_checkCode hG, hp]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨checkCode o q.val, q, hq, mem_genericCode.2 ⟨q, rfl⟩,
      (mk_val_decodeName_checkCode hG _).symm⟩

end CodedPreorder

end TauCeti.Forcing
