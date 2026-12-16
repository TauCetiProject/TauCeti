/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Name
public import TauCeti.SetTheory.Forcing.PName.Extension

/-!
# Axioms of set theory in a generic extension

Let `M` be a transitive set, in practice a model of ZF, let `P` be a preorder of forcing
conditions coded in `M`, and let `G` be a set of conditions, in practice a generic filter. The
generic extension `M[G]` is the extension `TauCeti.Forcing.PName.extension P.groundNames G`, the
substructure of the universe of sets consisting of the valuations at `G` of the ground names. This
file proves that `M[G]` satisfies the axioms of ZF that follow from the closure of `M` under the
elementary operations of set theory, by exhibiting ground names for the sets these axioms ask for:

* **Empty Set** (`TauCeti.Forcing.CodedPreorder.realize_emptySet_extension`): the empty set is the
  valuation of the name coded by `∅`;
* **Pairing** (`TauCeti.Forcing.CodedPreorder.realize_pairing_extension`): for names coded by `a`
  and `b` in `M` and a condition `o ∈ G`, the code `{⟨a, o⟩, ⟨b, o⟩} ∈ M` names the unordered pair
  of their valuations;
* **Union** (`TauCeti.Forcing.CodedPreorder.realize_union_extension`): for a name coded by
  `x ∈ M`, the code `⋃ {σ | ∃ q, ⟨σ, q⟩ ∈ x}`, the union of the domain of `x`, is an element of `M`
  whose valuation contains the elements of the elements of the valuation of `x`;
* **Infinity** (`TauCeti.Forcing.CodedPreorder.realize_infinity_extension`): an inductive set `I`
  of `M` belongs to `M[G]`, as the valuation of the name coded by the check code of `I` built from
  a condition of `G`, and its elements belong to `M[G]`, since `M[G]` is transitive.

Pairing and Infinity need `G` to be nonempty: at the empty set of conditions every name has empty
valuation, so `M[G]` is `{∅}`. The other two axioms hold at every set of conditions, and so do
Extensionality, by the transitivity of `M[G]`
(`TauCeti.Forcing.PName.SubnameClosed.realize_extensionality_extension` with
`TauCeti.Forcing.CodedPreorder.subnameClosed_groundNames`), and Foundation, which holds in every
structure embedded into the universe of sets (`ZFSet.realize_foundation_of_embedding`). No
genericity of `G` is used. The remaining axioms of ZF, Separation, Replacement and Power Set, need
the forcing theorem over `M`.

The ground axioms used are recorded in each statement:

* Empty Set needs of `M` only transitivity: `M` contains the code of the set of conditions, and a
  nonempty transitive set contains `∅`;
* Pairing needs of `M` only transitivity and closure under unordered pairs, which a transitive
  model of ZF has by `ZFSet.IsTransitive.insert_singleton_mem`;
* Union needs of `M` only closure under unions and under domains, the sets of first entries of the
  ordered pairs belonging to a set, which a transitive model of ZF has by
  `ZFSet.IsTransitive.sUnion_mem` and
  `ZFSet.IsTransitive.exists_mem_forall_mem_iff_exists_pair_mem`;
* Infinity needs of `M` only transitivity, the Axiom of Infinity and closure under check codes
  `TauCeti.Forcing.checkCode`, which a transitive model of ZF has by
  `TauCeti.Forcing.checkCode_mem`.

In particular the Pairing, Union and Empty Set statements apply to a transitive ground that need
not satisfy Infinity or Power Set, such as the hereditarily finite sets, and the Infinity statement
to a transitive ground that need not satisfy Power Set.

The pair witness is the coded counterpart of the pair name `{σ, τ}` built with
`TauCeti.Forcing.PName.insert`, with a condition of `G` in place of a weakest condition. The union
witness is coarser than the union name `TauCeti.Forcing.PName.sUnion`: its valuation contains the
union of the valuation of `x`, which is all the Union Axiom asks for, and its computation needs no
closure property of `G`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_empty`,
  `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_pair`: the exact valuations of the codes `∅`
  and `{⟨a, o⟩, ⟨b, o⟩}`.
* `TauCeti.Forcing.CodedPreorder.empty_mem_extension`,
  `TauCeti.Forcing.CodedPreorder.insert_singleton_mem_extension`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_extension_sUnion_subset`: the empty set, unordered
  pairs, and supersets of unions in the generic extension.
* `TauCeti.Forcing.CodedPreorder.realize_emptySet_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_pairing_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_union_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_infinity_extension`: the generic extension satisfies
  Empty Set, Pairing, Union and Infinity.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (the names `up(σ, τ)` of unordered pairs, the union of the domain of a name as a
  name for a superset of a union, and the verification of Extensionality, Foundation, Pairing,
  Union and Infinity in `M[G]`).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the Generic
  Model Theorem, Theorem 14.5, and its proof).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet

variable {M : ZFSet.{u}} {P : CodedPreorder M} {G : Set P.Cond}

/-- **The valuation of the empty code.** At every set of conditions, the name coded by `∅` has
empty valuation. -/
@[simp]
theorem mk_val_decodeName_empty : ZFSet.mk ((P.decodeName ∅).val G) = ∅ := by
  refine (eq_empty _).2 fun z hz ↦ ?_
  obtain ⟨σ, q, -, hσq, -⟩ := mem_mk_val_decodeName_iff.1 hz
  exact notMem_empty _ hσq

/-- **The valuation of a pair code.** At a set of conditions containing the condition `o`, the name
coded by `{⟨a, o⟩, ⟨b, o⟩}` has as valuation the unordered pair of the valuations of the names
coded by `a` and `b`. -/
@[simp]
theorem mk_val_decodeName_pair {o : P.Cond} (ho : o ∈ G) (a b : ZFSet.{u}) :
    ZFSet.mk ((P.decodeName {pair a o.val, pair b o.val}).val G) =
      {ZFSet.mk ((P.decodeName a).val G), ZFSet.mk ((P.decodeName b).val G)} := by
  ext z
  rw [mem_mk_val_decodeName_iff, mem_pair]
  constructor
  · rintro ⟨σ, q, -, hσq, rfl⟩
    obtain he | he := mem_pair.1 hσq
    · exact Or.inl (by rw [(pair_inj.1 he).1])
    · exact Or.inr (by rw [(pair_inj.1 he).1])
  · rintro (rfl | rfl)
    exacts [⟨a, o, ho, mem_pair.2 (Or.inl rfl), rfl⟩, ⟨b, o, ho, mem_pair.2 (Or.inr rfl), rfl⟩]

/-- **The empty set in the generic extension.** If the empty set belongs to `M`, then it is the
valuation, at every set of conditions, of the ground name coded by `∅`. -/
theorem empty_mem_extension (h : ∅ ∈ M) : ∅ ∈ PName.extension P.groundNames G :=
  PName.mem_extension_iff.2
    ⟨_, decodeName_mem_groundNames h isNameCode_empty, mk_val_decodeName_empty⟩

/-- **Empty Set in the generic extension.** Over a transitive set `M`, the extension by every set
of conditions satisfies the Empty Set Axiom. No ground axiom is needed: `M` contains the code of
the set of conditions, so it is nonempty, and a nonempty transitive set contains `∅`. -/
theorem realize_emptySet_extension (hM : M.IsTransitive) :
    PName.extension P.groundNames G ⊨ set.emptySet := by
  -- An `∈`-descending search from an element of `M` stays in `M` and ends at `∅`.
  have h (x : ZFSet.{u}) (hx : x ∈ M) : ∅ ∈ M := by
    induction x using ZFSet.inductionOn with
    | h x ih =>
      obtain rfl | ⟨y, hy⟩ := x.eq_empty_or_nonempty
      exacts [hx, ih y hy (hM.mem_trans hy hx)]
  exact (realize_emptySet_iff_of_embedding _
    (P.subnameClosed_groundNames hM).mem_range_subtype_extension).2
      ⟨⟨∅, empty_mem_extension (h _ P.carrier.prop)⟩, rfl⟩

/-- **Unordered pairs in the generic extension.** Over a transitive set `M` closed under unordered
pairs, such as a transitive model of ZF, at a nonempty set `G` of conditions, the unordered pair of
two elements of the extension belongs to the extension. For names coded by `a` and `b` and a
condition `o ∈ G`, it is the valuation of the name coded by `{⟨a, o⟩, ⟨b, o⟩}`. -/
theorem insert_singleton_mem_extension (hM : M.IsTransitive)
    (hpair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) (hG : G.Nonempty)
    {x y : ZFSet.{u}}
    (hx : x ∈ PName.extension P.groundNames G) (hy : y ∈ PName.extension P.groundNames G) :
    ({x, y} : ZFSet.{u}) ∈ PName.extension P.groundNames G := by
  obtain ⟨_, hσ, rfl⟩ := PName.mem_extension_iff.1 hx
  obtain ⟨_, hτ, rfl⟩ := PName.mem_extension_iff.1 hy
  obtain ⟨a, haM, ha, rfl⟩ := mem_groundNames_iff.1 hσ
  obtain ⟨b, hbM, hb, rfl⟩ := mem_groundNames_iff.1 hτ
  obtain ⟨o, ho⟩ := hG
  have hoM : o.val ∈ M := Cond.val_mem hM o
  -- Kuratowski pairs `{{x}, {x, y}}` of elements of `M` belong to `M`.
  have hkp {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : pair x y ∈ M :=
    hpair (pair_eq_singleton x ▸ hpair hx hx) (hpair hx hy)
  have hc : P.IsNameCode {pair a o.val, pair b o.val} := isNameCode_iff.2 fun z hz ↦ by
    obtain rfl | rfl := mem_pair.1 hz
    exacts [⟨a, o.val, o.mem_carrier, rfl, ha⟩, ⟨b, o.val, o.mem_carrier, rfl, hb⟩]
  exact PName.mem_extension_iff.2 ⟨_, decodeName_mem_groundNames
    (hpair (hkp haM hoM) (hkp hbM hoM)) hc, mk_val_decodeName_pair ho a b⟩

/-- **Unions in the generic extension.** Over a set `M` closed under unions and under domains, such
as a transitive model of ZF, at every set `G` of conditions, the elements of the elements of an
element of the extension all belong to one element of the extension. For a name coded by `x`, it
is the valuation of the name coded by the union of the domain `{σ | ∃ q, ⟨σ, q⟩ ∈ x}` of `x`. -/
theorem exists_mem_extension_sUnion_subset (hU : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ⋃₀ x ∈ M)
    (hdom : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∃ D ∈ M, ∀ σ, σ ∈ D ↔ ∃ q, pair σ q ∈ x) {x : ZFSet.{u}}
    (hx : x ∈ PName.extension P.groundNames G) :
    ∃ A ∈ PName.extension P.groundNames G, ⋃₀ x ⊆ A := by
  obtain ⟨_, hτ, rfl⟩ := PName.mem_extension_iff.1 hx
  obtain ⟨x, hxM, hxc, rfl⟩ := mem_groundNames_iff.1 hτ
  obtain ⟨D, hDM, hD⟩ := hdom hxM
  -- The union of the domain of `x` is a name code: its elements are those of name codes.
  have hW : P.IsNameCode (⋃₀ D) := isNameCode_iff.2 fun z hz ↦ by
    obtain ⟨σ, hσD, hzσ⟩ := mem_sUnion.1 hz
    obtain ⟨q, hσq⟩ := (hD σ).1 hσD
    exact isNameCode_iff.1 (hxc.of_pair_mem hσq).1 z hzσ
  refine ⟨_, PName.mem_extension_iff.2 ⟨_, decodeName_mem_groundNames (hU hDM) hW,
    rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨Y, hY, hzY⟩ := mem_sUnion.1 hz
  obtain ⟨σ, q, -, hσq, rfl⟩ := mem_mk_val_decodeName_iff.1 hY
  obtain ⟨ρ, r, hr, hρr, rfl⟩ := mem_mk_val_decodeName_iff.1 hzY
  exact mem_mk_val_decodeName_iff.2 ⟨ρ, r, hr, mem_sUnion_of_mem hρr ((hD σ).2 ⟨_, hσq⟩), rfl⟩

/-- **Pairing in the generic extension.** Over a transitive set closed under unordered pairs, such
as a transitive model of ZF, the extension by a nonempty set of conditions satisfies the Axiom of
Pairing. -/
theorem realize_pairing_extension (hM : M.IsTransitive)
    (hpair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) (hG : G.Nonempty) :
    PName.extension P.groundNames G ⊨ set.pairing := by
  rw [set.realize_pairing]
  intro x y
  refine ⟨⟨_, insert_singleton_mem_extension hM hpair hG x.prop y.prop⟩, ?_, ?_⟩ <;>
    simp

/-- **Union in the generic extension.** Over a set closed under unions and under domains, such as a
transitive model of ZF, the extension by every set of conditions satisfies the Axiom of Union. -/
theorem realize_union_extension (hU : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ⋃₀ x ∈ M)
    (hdom : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∃ D ∈ M, ∀ σ, σ ∈ D ↔ ∃ q, pair σ q ∈ x) :
    PName.extension P.groundNames G ⊨ set.union := by
  rw [set.realize_union]
  intro F
  obtain ⟨A, hA, hsub⟩ := exists_mem_extension_sUnion_subset hU hdom F.prop
  refine ⟨⟨A, hA⟩, fun Y z hzY hYF ↦ ?_⟩
  simp only [relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one] at hzY hYF ⊢
  exact hsub (mem_sUnion_of_mem hzY hYF)

/-- **Infinity in the generic extension.** Over a transitive set `M` satisfying the Axiom of
Infinity and closed under check codes, such as a transitive model of ZF
(`TauCeti.Forcing.checkCode_mem`), the extension by a nonempty set of conditions satisfies the
Axiom of Infinity: an inductive set `I` of `M` is the valuation of the ground name coded by the
check code of `I` built from a condition of `G`. -/
theorem realize_infinity_extension (hM : M.IsTransitive) (hinf : M ⊨ set.infinity)
    (hcheck : ∀ ⦃o y : ZFSet.{u}⦄, o ∈ M → y ∈ M → checkCode o y ∈ M) (hG : G.Nonempty) :
    PName.extension P.groundNames G ⊨ set.infinity := by
  obtain ⟨I, hIM, h0, hI⟩ := hM.realize_infinity_iff.1 hinf
  obtain ⟨q, hq⟩ := hG
  have hτ : P.decodeName (checkCode q.val I) ∈ P.groundNames := decodeName_mem_groundNames
    (hcheck (hM.mem_trans q.mem_carrier P.carrier.prop) hIM) (isNameCode_checkCode q.mem_carrier I)
  exact (realize_infinity_iff_of_embedding _
    (P.subnameClosed_groundNames hM).mem_range_subtype_extension).2
      ⟨I, ⟨⟨I, PName.mem_extension_iff.2 ⟨_, hτ, mk_val_decodeName_checkCode hq I⟩⟩, rfl⟩, h0, hI⟩

end TauCeti.Forcing.CodedPreorder
