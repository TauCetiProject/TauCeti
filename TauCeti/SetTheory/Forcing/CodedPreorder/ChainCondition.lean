/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.CodedPreorder

/-!
# Chain conditions of a coded preorder, computed in the ground

For a preorder `P` coded in a transitive set `M` and a set `κ`, typically a cardinal of `M`, the
preorder has the *`κ`-chain condition in `M`* when `M` sees no antichain of size `κ`: no antichain
of pairwise incompatible conditions coded by an element `A ∈ M` admits an injection of `κ` into `A`
whose graph belongs to `M`. When `M` satisfies ZFC and `κ` is one of its cardinals, comparability
of cardinalities in `M` makes this the usual statement, interpreted in `M`, that every antichain
of `P` has cardinality less than `κ`; the countable chain condition of `P` in `M` is the case of
`M`'s `ℵ₁`. This file defines the property
(`TauCeti.Forcing.CodedPreorder.IsChainCondition`), writes it as a formula of set theory in the
codes of `P` and `κ`, and proves that the formula holds in `M` exactly when the property does
(`TauCeti.Forcing.CodedPreorder.realize_chainConditionFormula`).

The chain condition in `M` quantifies over the antichains and the injections that belong to `M`,
so it is not the external chain condition of the decoded preorder `P.Cond`. One direction survives:
if every antichain coded in `M` is externally smaller than `κ`, then `M` contains no injection of
`κ` into it, since such an injection would be an injection
(`TauCeti.Forcing.CodedPreorder.isChainCondition_of_card_lt`). In particular an externally ccc
coded preorder has the `κ`-chain condition in `M` for every `κ` of external cardinality at least
`ℵ₁` (`TauCeti.Forcing.IsCCC.isChainCondition`). This does not give the countable chain condition
in `M` when `M` is externally countable, because `M`'s `ℵ₁` is then externally countable: the
preservation of cardinals by a ccc forcing over such a ground uses the chain condition in `M`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsChainCondition`: the `κ`-chain condition in the ground.
* `TauCeti.Forcing.CodedPreorder.chainConditionFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_chainConditionFormula`: the formula expressing it, and
  its correctness in a transitive set.
* `TauCeti.Forcing.CodedPreorder.IsChainCondition.not_isInjFunc_of_isInjFunc`: in a model of ZF,
  the chain condition passes to the sets that the ground maps injectively into an antichain.
* `TauCeti.Forcing.CodedPreorder.mk_decode`: the external cardinality of a coded set of conditions.
* `TauCeti.Forcing.CodedPreorder.isChainCondition_of_card_lt`,
  `TauCeti.Forcing.CodedPreorder.isChainCondition_of_forall_isAntichain_mk_lt`,
  `TauCeti.Forcing.IsCCC.isChainCondition`: external smallness of antichains gives the chain
  condition in the ground.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (the `κ`-chain condition of a forcing notion in a countable transitive model,
  and the preservation of cardinals).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe u

namespace TauCeti.Forcing

open Cardinal FirstOrder Language Structure BoundedFormula ZFSet

namespace CodedPreorder

variable {M : ZFSet.{u}} {P : CodedPreorder M}

/-- A set of conditions coded by a subset `A` of the set of conditions has the external
cardinality of `A`. -/
theorem mk_decode {A : ZFSet.{u}} (hA : A ⊆ (P.carrier : ZFSet.{u})) :
    #(P.decode A) = lift.{u + 1} (card A) := by
  rw [← cardinalMk_coe_sort]
  exact mk_congr
    { toFun p := ⟨p.val.val, mem_decode.1 p.property⟩
      invFun a := ⟨⟨a.val, hA a.property⟩, mem_decode.2 a.property⟩ }

variable (P) in
/-- A preorder `P` coded in `M` has the *`κ`-chain condition in `M`* when `M` sees no antichain
of `P` of size `κ`: for every antichain of pairwise incompatible conditions coded by a subset
`A ∈ M` of the conditions, no injection of `κ` into `A` has its graph in `M`. -/
def IsChainCondition (κ : ZFSet.{u}) : Prop :=
  ∀ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) →
    IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) → ∀ f ∈ M, ¬IsInjFunc κ A f

/-- The `κ`-chain condition in the ground, restated. The body of
`TauCeti.Forcing.CodedPreorder.IsChainCondition` is not exposed outside this module. -/
theorem isChainCondition_iff {κ : ZFSet.{u}} : P.IsChainCondition κ ↔
    ∀ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) →
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) → ∀ f ∈ M, ¬IsInjFunc κ A f :=
  Iff.rfl

/-- The `κ`-chain condition fails in the ground exactly when the ground contains an antichain
together with an injection of `κ` into it. -/
theorem not_isChainCondition_iff {κ : ZFSet.{u}} : ¬P.IsChainCondition κ ↔
    ∃ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) ∧
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) ∧ ∃ f ∈ M, IsInjFunc κ A f := by
  simp only [isChainCondition_iff, not_forall, not_not, exists_prop]

/-- Under the `κ`-chain condition in a transitive model `M` of ZF, `M` contains no injection of
`κ` into a set `Y` that `M` maps injectively into an antichain of conditions coded in `M`: the
composite would be an injection of `κ` into the antichain. -/
theorem IsChainCondition.not_isInjFunc_of_isInjFunc [M ⊨ Theory.zf] {κ : ZFSet.{u}}
    (hκ : P.IsChainCondition κ) (hM : M.IsTransitive) {A Y f : ZFSet.{u}} (hAM : A ∈ M)
    (hAC : A ⊆ (P.carrier : ZFSet.{u}))
    (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A)) (hfM : f ∈ M)
    (hf : IsInjFunc Y A f) : ∀ g ∈ M, ¬IsInjFunc κ Y g := fun _ hgM hg ↦
  let ⟨k, hkM, hk⟩ := hM.exists_mem_isInjFunc_of_isInjFunc hgM hfM hg hf
  isChainCondition_iff.1 hκ A hAM hAC hA k hkM hk

/-- If every antichain coded in the ground is externally smaller than `κ`, then the preorder has
the `κ`-chain condition in the ground: an injection of `κ` into an antichain, belonging to the
ground or not, is an injection. -/
theorem isChainCondition_of_card_lt {κ : ZFSet.{u}}
    (h : ∀ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) →
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) → card A < card κ) :
    P.IsChainCondition κ := fun A hAM hA hanti _ _ hf ↦
  (hf.card_le.trans_lt (h A hAM hA hanti)).false

/-- If every antichain of the decoded preorder has external cardinality less than that of `κ`,
then the preorder has the `κ`-chain condition in the ground. -/
theorem isChainCondition_of_forall_isAntichain_mk_lt {κ : ZFSet.{u}}
    (h : ∀ S : Set P.Cond, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) S →
      #S < lift.{u + 1} (card κ)) :
    P.IsChainCondition κ :=
  isChainCondition_of_card_lt fun A _ hA hanti ↦ by
    simpa only [mk_decode hA, lift_lt] using h _ hanti

/-! ### The chain condition as a formula -/

/-- The formula saying that the preorder with set of conditions `C` (variable `0`) and order `R`
(variable `1`) has the `κ`-chain condition, for `κ` the variable `2`: for every subset `A` of `C`
whose conditions form an antichain, no `f` is the graph of an injection of `κ` into `A`. -/
def chainConditionFormula : Language.set.Formula (Fin 3) :=
  ∀' (∀' (mem.boundedFormula₂ &1 &0 ⟹ mem.boundedFormula₂ &1 (var (Sum.inl 0))) ⟹
    BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] antichainFormula ⟹
    ∀' ∼(BoundedFormula.relabel (k := 0) ![Sum.inl 2, Sum.inr 0, Sum.inr 1]
      set.isInjFuncFormula))

/-- **Realization of the chain condition**: in a transitive set `M`, the formula saying that `P`
has the `κ`-chain condition holds of the codes of `P` and of `κ` exactly when `P` has the
`κ`-chain condition in `M`. This interprets the formula in the fixed ground `M`; it is not an
absoluteness statement between transitive sets, since a larger ground may contain a new antichain
or a new injection of `κ` into one. -/
theorem realize_chainConditionFormula (hM : M.IsTransitive) (κ : M) :
    chainConditionFormula.Realize ![P.carrier, P.rel, κ] ↔ P.IsChainCondition κ := by
  rw [isChainCondition_iff, chainConditionFormula, Formula.Realize, BoundedFormula.realize_all,
    Matrix.empty_eq (default : Fin 0 → M)]
  simp only [Matrix.Fin.snoc_vecEmpty, Subtype.forall]
  refine forall₂_congr fun A hA ↦ ?_
  -- The relabelled antichain formula is evaluated at the codes of `P` and at `A`.
  have hv : (Sum.elim ![P.carrier, P.rel, κ] ![⟨A, hA⟩] ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0]) =
      ![P.carrier, P.rel, ⟨A, hA⟩] :=
    (FinVec.map_eq _ _).symm
  simp [Formula.boundedFormula_realize_relabel, hv, P.realize_antichainFormula hM,
    hM.realize_isInjFuncFormula, hM.forall_mem_imp_iff_forall_mem hA, ← subset_def]

end CodedPreorder

/-- An externally ccc coded preorder has the `κ`-chain condition in the ground for every `κ` of
external cardinality at least `ℵ₁`. For an externally countable ground this does not give the
countable chain condition in the ground, whose `ℵ₁` is externally countable. -/
theorem IsCCC.isChainCondition {M : ZFSet.{u}} {P : CodedPreorder M} (h : IsCCC P.Cond)
    {κ : ZFSet.{u}} (hκ : ℵ₁ ≤ card κ) : P.IsChainCondition κ :=
  CodedPreorder.isChainCondition_of_forall_isAntichain_mk_lt fun S hS ↦
    (isCCC_iff.1 h S hS).le_aleph0.trans_lt <| by
      rw [← lift_aleph0.{u + 1, u}, lift_lt]
      exact aleph0_lt_aleph_one.trans_le hκ

end TauCeti.Forcing
