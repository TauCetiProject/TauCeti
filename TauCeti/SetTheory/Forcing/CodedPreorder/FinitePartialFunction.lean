/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Finite
public import TauCeti.SetTheory.Forcing.CodedPreorder.ChainCondition
public import TauCeti.SetTheory.Forcing.FinitePartialFunction
public import TauCeti.SetTheory.Forcing.FinitePartialFunction.ChainCondition
import TauCeti.ModelTheory.SetTheory.Cofinality

/-!
# Finite partial functions as a preorder coded in a ground model

Let `M` be a transitive model of ZF and let `I` and `J` be elements of `M`. The forcing notion
`Fn(I, J)` of finite partial functions from `I` to `J`, ordered by reverse inclusion, specializes
to the forcing `Fn(ω, 2)` adding one Cohen real, and to the forcing `Fn(ω, λ)` for an infinite
ordinal `λ` of the ground, which makes `λ` countable and so collapses a cardinal when `λ` is
uncountable in the ground. This file presents `Fn(I, J)` as a preorder coded in `M`, as a forcing
notion of the ground must be.

* **The codes.** The set of conditions is the set `TauCeti.Forcing.finitePartialFunctions I J` of
  finite subsets `f` of `I × J` with at most one pair `⟨a, b⟩ ∈ f` for each `a`, and the order is
  the set `TauCeti.Forcing.finitePartialFunctionsRel I J` of pairs `⟨p, q⟩` of conditions with
  `q ⊆ p`: stronger conditions decide more coordinates. These are sets of the universe, defined
  without reference to `M`.
* **The codes lie in the ground.** Both sets belong to `M`
  (`TauCeti.Forcing.finitePartialFunctions_mem`, `TauCeti.Forcing.finitePartialFunctionsRel_mem`).
  The set of conditions is separated, by the definable condition of being functional, from the set
  of finite subsets of `I × J`, which lies in `M` because `M` computes finiteness correctly
  (`ZFSet.IsTransitive.sep_finite_mem`). Hence the coded preorder
  `TauCeti.Forcing.CodedPreorder.finitePartialFunction`.
* **The external condition type.** Its conditions are exactly the finite partial functions from
  the elements of `I` to the elements of `J`, with the same order: the coded preorder is order
  isomorphic to `TauCeti.Forcing.FinitePartialFunction (fun _ : I ↦ J)`
  (`TauCeti.Forcing.CodedPreorder.finitePartialFunctionOrderIso`), a condition `p` sending `a` to
  `b` exactly when `⟨a, b⟩ ∈ p`. In particular every finite partial function, in the universe of
  sets, is coded in `M`: finite conditions are absolute. The weakest condition is coded by `∅`.

The order isomorphism transports the external theory of finite partial functions, such as their
compatibility and genericity, to the coded preorder. It does not transport the chain conditions
computed in `M` (`TauCeti.Forcing.CodedPreorder.IsChainCondition`): the antichains and injections
seen by `M` are only those that belong to `M`, and if `M` is externally countable, then the
external chain condition says nothing about them. The chain condition in `M` is proved separately:

* **The chain condition in the ground.** For `J` finite and `κ ∈ M` a nonzero ordinal of
  uncountable cofinality in `M`, every function in `M` from `ω` to `κ` being bounded below `κ`,
  the coded finite partial functions have the `κ`-chain condition in `M`
  (`TauCeti.Forcing.CodedPreorder.isChainCondition_finitePartialFunction`). Given an antichain of
  `M` indexed injectively by `κ` in `M`, the pigeonhole principle computed in `M`
  (`ZFSet.IsTransitive.exists_forall_mem_exists_mem_of_forall_mem_exists_mem`) gives a natural
  number `n` such that the conditions with at most `n` elements have unboundedly many indices,
  and two of these are compatible
  (`TauCeti.Forcing.FinitePartialFunction.exists_ne_agree_of_frequently`). Applied to the `ℵ₁` of
  a model `M` of ZFC, a regular cardinal of `M`, it gives the countable chain condition of Cohen
  forcing `Fn(I, 2)` computed in `M`, the form of the chain condition by which a forcing preserves
  the cardinals of `M`.

## Main declarations

* `TauCeti.Forcing.finitePartialFunctions`, `TauCeti.Forcing.finitePartialFunctionsRel`: the
  codes of the conditions and of the order.
* `TauCeti.Forcing.finitePartialFunctions_mem`, `TauCeti.Forcing.finitePartialFunctionsRel_mem`:
  they belong to a transitive model of ZF containing `I` and `J`.
* `TauCeti.Forcing.CodedPreorder.finitePartialFunction`: finite partial functions as a coded
  preorder, with `TauCeti.Forcing.CodedPreorder.finitePartialFunction_le_iff`.
* `TauCeti.Forcing.CodedPreorder.finitePartialFunctionOrderIso`: its conditions are the finite
  partial functions, characterized by
  `TauCeti.Forcing.CodedPreorder.lookup_finitePartialFunctionOrderIso_eq_some_iff`.
* `TauCeti.Forcing.CodedPreorder.mk_keys_finitePartialFunctionOrderIso`: a condition decides as
  many coordinates as it has elements.
* `TauCeti.Forcing.CodedPreorder.exists_ne_exists_le_le_of_frequently`: conditions of bounded size
  along a filter containing the cofinite sets include two compatible ones.
* `TauCeti.Forcing.CodedPreorder.isChainCondition_finitePartialFunction`: the `κ`-chain condition
  in the ground, for `κ` of uncountable cofinality in the ground.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (the forcing `Fn(I, J)` of finite partial functions over a countable transitive
  model, and its absoluteness for transitive models of ZF; Lemma 5.4, the countable chain
  condition of `Fn(I, J)` for countable `J`, applied in the ground).
-/

public section

universe u

namespace TauCeti.Forcing

open ZFSet FirstOrder Language Cardinal

open scoped Ordinal

variable {I J f p q : ZFSet.{u}}

/-! ### The codes -/

/-- The set of **finite partial functions** from `I` to `J`: the finite subsets `f` of `I × J`
such that `f` contains at most one pair `⟨a, b⟩` for each `a`. -/
noncomputable def finitePartialFunctions (I J : ZFSet.{u}) : ZFSet.{u} :=
  (powerset (prod I J)).sep fun f ↦
    (f : Set ZFSet.{u}).Finite ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b'

@[simp]
theorem mem_finitePartialFunctions :
    f ∈ finitePartialFunctions I J ↔ f ⊆ prod I J ∧ (f : Set ZFSet.{u}).Finite ∧
      ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b' := by
  rw [finitePartialFunctions, mem_sep, mem_powerset]

/-- The code of the order of the finite partial functions from `I` to `J`: the set of ordered
pairs `⟨p, q⟩` of finite partial functions with `q ⊆ p`, the stronger condition `p` extending the
weaker condition `q`. -/
noncomputable def finitePartialFunctionsRel (I J : ZFSet.{u}) : ZFSet.{u} :=
  (prod (finitePartialFunctions I J) (finitePartialFunctions I J)).sep fun z ↦
    ∃ p ∈ finitePartialFunctions I J, ∃ q ∈ finitePartialFunctions I J, z = pair p q ∧ q ⊆ p

/-- The code of the order of the finite partial functions is a relation on the finite partial
functions. -/
theorem finitePartialFunctionsRel_subset :
    finitePartialFunctionsRel I J ⊆
      prod (finitePartialFunctions I J) (finitePartialFunctions I J) :=
  sep_subset

@[simp]
theorem pair_mem_finitePartialFunctionsRel :
    pair p q ∈ finitePartialFunctionsRel I J ↔
      p ∈ finitePartialFunctions I J ∧ q ∈ finitePartialFunctions I J ∧ q ⊆ p := by
  simp only [finitePartialFunctionsRel, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨⟨hp, hq⟩, p', -, q', -, h, hqp⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 h
    exact ⟨hp, hq, hqp⟩
  · rintro ⟨hp, hq, hqp⟩
    exact ⟨⟨hp, hq⟩, p, hp, q, hq, rfl, hqp⟩

/-! ### The codes in a transitive model of ZF -/

section Ground

variable {M : ZFSet.{u}} (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **The finite partial functions in a transitive model of ZF.** For elements `I` and `J` of a
transitive model `M` of ZF, the set of finite partial functions from `I` to `J` is an element of
`M`. -/
theorem finitePartialFunctions_mem (hI : I ∈ M) (hJ : J ∈ M) : finitePartialFunctions I J ∈ M := by
  have hsep : finitePartialFunctions I J =
      ((powerset (prod I J)).sep fun f ↦ (f : Set ZFSet.{u}).Finite).sep fun f ↦
        ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b' := by
    ext f
    simp only [finitePartialFunctions, mem_sep, and_assoc]
  rw [hsep]
  refine hM.sep_mem_of_definable ?_ (hM.sep_finite_mem (hM.prod_mem hI hJ))
  -- Being functional is definable: the entries of a pair in `f ∈ M` belong to `M`.
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∀ a b b' : M,
      pair (a : ZFSet.{u}) b ∈ (v 0 : ZFSet.{u}) → pair (a : ZFSet.{u}) b' ∈ (v 0 : ZFSet.{u}) →
        b = b'} :=
    Set.Definable.ofPred_forall (L := Language.set) <|
      Set.Definable.ofPred_forall (L := Language.set) <|
      Set.Definable.ofPred_forall (L := Language.set) <|
      (hM.definable_pair_mem _ _ _ _).ofPred_imp <| (hM.definable_pair_mem _ _ _ _).ofPred_imp <|
        (Set.DefinableFun.proj Language.set).ofPred_eq (Set.DefinableFun.proj Language.set)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h a b b' hb hb' ↦ Subtype.ext (h a b b' hb hb'), fun h a b b' hb hb' ↦ ?_⟩
  have hab := hM.mem_trans hb (v 0).prop
  have hab' := hM.mem_trans hb' (v 0).prop
  exact congrArg Subtype.val (h ⟨a, hM.mem_of_pair_mem_left hab⟩
    ⟨b, hM.mem_of_pair_mem_right hab⟩ ⟨b', hM.mem_of_pair_mem_right hab'⟩ hb hb')

/-- **The order of the finite partial functions in a transitive model of ZF.** For elements `I`
and `J` of a transitive model `M` of ZF, the code of the order of the finite partial functions
from `I` to `J` is an element of `M`. -/
theorem finitePartialFunctionsRel_mem (hI : I ∈ M) (hJ : J ∈ M) :
    finitePartialFunctionsRel I J ∈ M := by
  have hC := finitePartialFunctions_mem hM hI hJ
  rw [finitePartialFunctionsRel]
  exact hM.sep_mem_of_definable (hM.definable_exists_mem hC (hM.definable_exists_mem hC
    ((hM.definable_eq_pair _ _ _ _).inter (hM.definable_subset _ _ _)))) (hM.prod_mem hC hC)

end Ground

/-! ### The coded preorder -/

namespace CodedPreorder

variable {M : ZFSet.{u}}

/-- **Finite partial functions as a preorder coded in a ground.** For elements `I` and `J` of a
transitive model `M` of ZF, the finite partial functions from `I` to `J`, ordered by reverse
inclusion, as a preorder coded in `M`. -/
noncomputable def finitePartialFunction (hM : M.IsTransitive) [M ⊨ Theory.zf] (hI : I ∈ M)
    (hJ : J ∈ M) : CodedPreorder M where
  carrier := ⟨finitePartialFunctions I J, finitePartialFunctions_mem hM hI hJ⟩
  rel := ⟨finitePartialFunctionsRel I J, finitePartialFunctionsRel_mem hM hI hJ⟩
  rel_subset := finitePartialFunctionsRel_subset
  pair_mem_rel_refl _ hp := pair_mem_finitePartialFunctionsRel.2 ⟨hp, hp, fun _ h ↦ h⟩
  pair_mem_rel_trans _ _ _ hpq hqr := by
    obtain ⟨hp, -, hqp⟩ := pair_mem_finitePartialFunctionsRel.1 hpq
    obtain ⟨-, hr, hrq⟩ := pair_mem_finitePartialFunctionsRel.1 hqr
    exact pair_mem_finitePartialFunctionsRel.2 ⟨hp, hr, fun _ h ↦ hqp (hrq h)⟩

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] (hI : I ∈ M) (hJ : J ∈ M)

@[simp]
theorem finitePartialFunction_carrier :
    ((finitePartialFunction hM hI hJ).carrier : ZFSet.{u}) = finitePartialFunctions I J :=
  (rfl)

@[simp]
theorem finitePartialFunction_rel :
    ((finitePartialFunction hM hI hJ).rel : ZFSet.{u}) = finitePartialFunctionsRel I J :=
  (rfl)

variable {hM hI hJ}

/-- A condition of the coded finite partial functions is stronger than another when it extends
it. -/
theorem finitePartialFunction_le_iff {p q : (finitePartialFunction hM hI hJ).Cond} :
    p ≤ q ↔ q.val ⊆ p.val := by
  rw [Cond.le_def, finitePartialFunction_rel, pair_mem_finitePartialFunctionsRel]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨p.mem_carrier, q.mem_carrier, h⟩⟩

/-! ### The external condition type -/

/-- An entry `⟨a, b⟩` of a finite partial function from the elements of `I` to the elements of
`J` is determined by the ordered pair `⟨a, b⟩` of sets. -/
private theorem pair_injective :
    Function.Injective fun x : (_ : I) × J ↦ pair x.1.val x.2.val :=
  fun _ _ h ↦ Sigma.ext (Subtype.ext (pair_inj.1 h).1) (heq_of_eq (Subtype.ext (pair_inj.1 h).2))

/-- The finite partial function, from the elements of `I` to the elements of `J`, coded by a
finite partial function `f` from `I` to `J`: its entries are the pairs `⟨a, b⟩ ∈ f`. -/
private noncomputable def toFun (hf : f ∈ finitePartialFunctions I J) :
    FinitePartialFunction fun _ : I ↦ J :=
  have hfin := (mem_finitePartialFunctions.1 hf).2.1.preimage pair_injective.injOn
  ⟨⟨hfin.toFinset.val, Multiset.nodup_keys.1 <| hfin.toFinset.nodup.map_on fun x hx y hy hxy ↦ by
    simp only [Finset.mem_val, Set.Finite.mem_toFinset, Set.mem_preimage, SetLike.mem_coe]
      at hx hy
    have hxy' : x.1.val = y.1.val := congrArg Subtype.val hxy
    rw [hxy'] at hx
    exact Sigma.ext hxy (heq_of_eq (Subtype.ext
      ((mem_finitePartialFunctions.1 hf).2.2 _ _ _ hx hy)))⟩⟩

private theorem mem_entries_toFun_iff (hf : f ∈ finitePartialFunctions I J) {i : I} {b : J} :
    (⟨i, b⟩ : (_ : I) × J) ∈ (toFun hf).toFinmap.entries ↔ pair i.val b.val ∈ f := by
  simp [toFun]

/-- The finite partial function from `I` to `J` coding a finite partial function `g` from the
elements of `I` to the elements of `J`: the set of pairs `⟨a, b⟩` for the entries of `g`. -/
private noncomputable def ofFun (g : FinitePartialFunction fun _ : I ↦ J) : ZFSet.{u} :=
  (prod I J).sep fun z ↦ ∃ x ∈ g.toFinmap.entries, z = pair x.1.val x.2.val

private theorem mem_ofFun {g : FinitePartialFunction fun _ : I ↦ J} {z : ZFSet.{u}} :
    z ∈ ofFun g ↔ ∃ x ∈ g.toFinmap.entries, z = pair x.1.val x.2.val := by
  rw [ofFun, mem_sep, and_iff_right_iff_imp]
  rintro ⟨x, -, rfl⟩
  exact pair_mem_prod.2 ⟨x.1.prop, x.2.prop⟩

private theorem pair_mem_ofFun {g : FinitePartialFunction fun _ : I ↦ J} {i : I} {b : J} :
    pair i.val b.val ∈ ofFun g ↔ (⟨i, b⟩ : (_ : I) × J) ∈ g.toFinmap.entries := by
  rw [mem_ofFun]
  exact ⟨fun ⟨x, hx, h⟩ ↦ (pair_injective (a₁ := ⟨i, b⟩) (a₂ := x) h).symm ▸ hx,
    fun h ↦ ⟨_, h, rfl⟩⟩

private theorem ofFun_mem (g : FinitePartialFunction fun _ : I ↦ J) :
    ofFun g ∈ finitePartialFunctions I J := by
  classical
  refine mem_finitePartialFunctions.2 ⟨sep_subset, ?_, fun a b b' hb hb' ↦ ?_⟩
  · refine ((Multiset.finite_toSet g.toFinmap.entries).image
      fun x : (_ : I) × J ↦ pair x.1.val x.2.val).subset fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_ofFun.1 hz
    exact ⟨x, hx, rfl⟩
  · obtain ⟨x, hx, h⟩ := mem_ofFun.1 hb
    obtain ⟨y, hy, h'⟩ := mem_ofFun.1 hb'
    obtain ⟨hax, hbx⟩ := pair_inj.1 h
    obtain ⟨hay, hby⟩ := pair_inj.1 h'
    have hx' := FinitePartialFunction.lookup_eq_some_iff.2 hx
    have hy' := FinitePartialFunction.lookup_eq_some_iff.2 hy
    have hxy : x.1 = y.1 := Subtype.ext (hax.symm.trans hay)
    rw [hxy, hy'] at hx'
    rw [hbx, hby, Option.some_injective _ hx']

variable (hM hI hJ) in
/-- **The conditions of the coded finite partial functions are the finite partial functions.**
For elements `I` and `J` of a transitive model `M` of ZF, the preorder of finite partial
functions from `I` to `J` coded in `M` is order isomorphic to the finite partial functions from
the elements of `I` to the elements of `J`, a condition `p` sending `a` to `b` exactly when
`⟨a, b⟩ ∈ p`. -/
noncomputable def finitePartialFunctionOrderIso :
    (finitePartialFunction hM hI hJ).Cond ≃o FinitePartialFunction fun _ : I ↦ J where
  toFun p := toFun p.mem_carrier
  invFun g := ⟨ofFun g, ofFun_mem g⟩
  left_inv p := by
    refine Cond.ext (ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
    · obtain ⟨⟨i, b⟩, hx, rfl⟩ := mem_ofFun.1 hz
      exact (mem_entries_toFun_iff _).1 hx
    · obtain ⟨a, ha, b, hb, rfl⟩ :=
        mem_prod.1 ((mem_finitePartialFunctions.1 p.mem_carrier).1 hz)
      exact (pair_mem_ofFun (i := ⟨a, ha⟩) (b := ⟨b, hb⟩)).2 ((mem_entries_toFun_iff _).2 hz)
  right_inv g := by
    classical
    refine FinitePartialFunction.ext fun i ↦ Option.ext fun b ↦ ?_
    simp only [FinitePartialFunction.lookup_eq_some_iff]
    exact (mem_entries_toFun_iff _).trans pair_mem_ofFun
  map_rel_iff' {p q} := by
    classical
    rw [finitePartialFunction_le_iff, FinitePartialFunction.le_def]
    simp only [Equiv.coe_fn_mk, FinitePartialFunction.lookup_eq_some_iff,
      mem_entries_toFun_iff p.mem_carrier, mem_entries_toFun_iff q.mem_carrier]
    refine ⟨fun h z hz ↦ ?_, fun h i b hb ↦ h hb⟩
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      mem_prod.1 ((mem_finitePartialFunctions.1 q.mem_carrier).1 hz)
    exact h (i := ⟨a, ha⟩) (b := ⟨b, hb⟩) hz

variable [DecidableEq I]

/-- The finite partial function corresponding to a coded condition `p` sends `a` to `b` exactly
when `⟨a, b⟩ ∈ p`. -/
@[simp]
theorem lookup_finitePartialFunctionOrderIso_eq_some_iff
    {p : (finitePartialFunction hM hI hJ).Cond} {i : I} {b : J} :
    (finitePartialFunctionOrderIso hM hI hJ p).lookup i = some b ↔ pair i.val b.val ∈ p.val :=
  FinitePartialFunction.lookup_eq_some_iff.trans (mem_entries_toFun_iff p.mem_carrier)

/-- The coded condition corresponding to a finite partial function `g` contains the pair
`⟨a, b⟩` exactly when `g` sends `a` to `b`. -/
@[simp]
theorem pair_mem_val_finitePartialFunctionOrderIso_symm_iff
    {g : FinitePartialFunction fun _ : I ↦ J} {i : I} {b : J} :
    pair i.val b.val ∈ ((finitePartialFunctionOrderIso hM hI hJ).symm g).val ↔
      g.lookup i = some b :=
  pair_mem_ofFun.trans FinitePartialFunction.lookup_eq_some_iff.symm

/-- The coded condition corresponding to a finite partial function `g` consists of the pairs
`⟨a, b⟩` with `g` sending `a` to `b`. -/
theorem mem_val_finitePartialFunctionOrderIso_symm_iff
    {g : FinitePartialFunction fun _ : I ↦ J} {z : ZFSet.{u}} :
    z ∈ ((finitePartialFunctionOrderIso hM hI hJ).symm g).val ↔
      ∃ (i : I) (b : J), z = pair i.val b.val ∧ g.lookup i = some b := by
  refine ⟨fun hz ↦ ?_, fun ⟨i, b, h, hb⟩ ↦
    h ▸ pair_mem_val_finitePartialFunctionOrderIso_symm_iff.2 hb⟩
  obtain ⟨⟨i, b⟩, hx, rfl⟩ := mem_ofFun.1 hz
  exact ⟨i, b, rfl, FinitePartialFunction.lookup_eq_some_iff.2 hx⟩

omit [DecidableEq I] in
/-- The weakest finite partial function is coded by the empty set. -/
@[simp]
theorem val_finitePartialFunctionOrderIso_symm_top :
    ((finitePartialFunctionOrderIso hM hI hJ).symm ⊤).val = ∅ :=
  (eq_empty _).2 fun z hz ↦ by
    obtain ⟨x, hx, -⟩ := mem_ofFun.1 hz
    exact Multiset.notMem_zero x hx

omit [DecidableEq I] in
/-- The finite partial function corresponding to a coded condition `p` decides as many
coordinates as `p` has elements. -/
theorem mk_keys_finitePartialFunctionOrderIso (p : (finitePartialFunction hM hI hJ).Cond) :
    #(finitePartialFunctionOrderIso hM hI hJ p).keys = lift.{u + 1} (card p.val) := by
  classical
  rw [← cardinalMk_coe_sort]
  -- A decided coordinate `a`, with value `b`, corresponds to the pair `⟨a, b⟩ ∈ p`.
  have hval (i : (finitePartialFunctionOrderIso hM hI hJ p).keys) :
      ∃ b : J, pair i.val.val b.val ∈ p.val :=
    (FinitePartialFunction.mem_keys_iff_exists.1 i.property).imp fun _ hb ↦
      lookup_finitePartialFunctionOrderIso_eq_some_iff.1 hb
  choose b hb using hval
  refine mk_congr (Equiv.ofBijective (fun i ↦ ⟨_, hb i⟩) ⟨fun i i' h ↦ ?_, fun z ↦ ?_⟩)
  · exact Subtype.ext (Subtype.ext (pair_inj.1 (congrArg Subtype.val h)).1)
  · obtain ⟨a, ha, c, hc, hz⟩ :=
      mem_prod.1 ((mem_finitePartialFunctions.1 p.mem_carrier).1 z.property)
    have hac : pair a c ∈ p.val := hz ▸ z.property
    have hi : (⟨a, ha⟩ : I) ∈ (finitePartialFunctionOrderIso hM hI hJ p).keys :=
      FinitePartialFunction.mem_keys_iff_exists.2
        ⟨⟨c, hc⟩, lookup_finitePartialFunctionOrderIso_eq_some_iff.2 hac⟩
    refine ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    dsimp only
    rw [hz, (mem_finitePartialFunctions.1 p.mem_carrier).2.2 _ _ _ (hb ⟨_, hi⟩) hac]

/-! ### The chain condition in the ground -/

omit [DecidableEq I] in
/-- **Two compatible coded conditions along a filter.** Let `J` be finite, `F` a filter
containing the cofinite sets, and `c` a family of conditions of the coded finite partial functions
from `I` to `J`. If `c a` frequently has at most `n` elements along `F`, then two of the conditions
with distinct indices are compatible. -/
theorem exists_ne_exists_le_le_of_frequently (hJfin : (J : Set ZFSet.{u}).Finite) {α : Type*}
    {F : Filter α} (hF : F ≤ Filter.cofinite) (c : α → (finitePartialFunction hM hI hJ).Cond)
    {n : ℕ} (hc : ∃ᶠ a in F, card (c a).val ≤ n) :
    ∃ a b, a ≠ b ∧ ∃ r, r ≤ c a ∧ r ≤ c b := by
  have : Finite J := hJfin.to_subtype
  obtain ⟨a, b, -, -, hne, hag⟩ := FinitePartialFunction.exists_ne_agree_of_frequently hF
    (fun a ↦ finitePartialFunctionOrderIso hM hI hJ (c a)) hc fun a ha ↦ by
      have hkeys : (((finitePartialFunctionOrderIso hM hI hJ (c a)).keys.card : ℕ) :
          Cardinal.{u + 1}) ≤ n := by
        rw [← mk_coe_finset, mk_keys_finitePartialFunctionOrderIso]
        simpa using lift_le.{u + 1}.2 ha
      exact_mod_cast hkeys
  obtain ⟨r, hra, hrb⟩ := FinitePartialFunction.exists_le_le_iff_agree.2 hag
  exact ⟨a, b, hne, _, (OrderIso.symm_apply_le _).2 hra, (OrderIso.symm_apply_le _).2 hrb⟩

omit [DecidableEq I] in
/-- **The chain condition of finite partial functions in the ground.** Let `M` be a transitive
model of ZF, `I` and `J` elements of `M` with `J` finite, and `κ ∈ M` a nonzero ordinal such that
every function in `M` from `ω` to `κ` has its values bounded below `κ`: an ordinal of uncountable
cofinality in `M`, such as a regular uncountable cardinal of `M`. Then the finite partial functions
from `I` to `J` have the `κ`-chain condition in `M`: no antichain coded in `M` admits an injection
of `κ` whose graph belongs to `M`. -/
theorem isChainCondition_finitePartialFunction (hJfin : (J : Set ZFSet.{u}).Finite)
    {κ : ZFSet.{u}} (hκ : κ.IsOrdinal) (hκM : κ ∈ M) (hκ0 : κ ≠ ∅)
    (hcf : ∀ g ∈ M, IsFunc (ω : Ordinal.{u}).toZFSet κ g →
      ∃ γ ∈ κ, ∀ ξ η, pair ξ η ∈ g → η ∈ γ) :
    (finitePartialFunction hM hI hJ).IsChainCondition κ := by
  rw [isChainCondition_iff]
  intro A hAM hA hanti f hfM hf
  obtain ⟨o, rfl⟩ : ∃ o : Ordinal.{u}, o.toZFSet = κ := ⟨_, hκ.toZFSet_rank_eq⟩
  -- The condition `y a` indexed by `a < o`.
  have hex (a : Set.Iio o) : ∃ y, pair a.val.toZFSet y ∈ f :=
    (hf.isFunc.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 a.property)).exists
  choose y hy using hex
  have hyA (a : Set.Iio o) : y a ∈ A := (pair_mem_prod.1 (hf.isFunc.1 (hy a))).2
  -- By the pigeonhole principle in `M`, for some `m ∈ ω` the indices of conditions with at most
  -- `m` elements, as counted by `M`, are unbounded.
  obtain ⟨m, hm, hmκ⟩ := hM.exists_forall_mem_exists_mem_of_forall_mem_exists_mem hκ hκM hcf
    (p := fun m ξ ↦ ∃ x ∈ A, pair ξ x ∈ f ∧ ∃ h : M, IsInjFunc x m h)
    (hM.definable_exists_mem hAM <|
      (hM.definable_pair_mem_const hfM (Sum.inl 1) (Sum.inr ())).inter <|
      Set.Definable.ofPred_exists (L := Language.set) (p := fun v (h : M) ↦
        IsInjFunc (v (Sum.inr ()) : ZFSet.{u}) (v (Sum.inl 0)) h)
        (hM.definable_isInjFunc _ (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (0 : Fin 2)))
          (Sum.inr ())))
    fun ξ hξ ↦ by
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hξ
      obtain ⟨m, hm, h, hhM, hh⟩ := (hM.finite_coe_iff_exists_mem_isInjFunc
        (hM.mem_trans (hyA ⟨a, ha⟩) hAM)).1
        (mem_finitePartialFunctions.1 (hA (hyA ⟨a, ha⟩))).2.1
      exact ⟨m, hm, _, hyA ⟨a, ha⟩, hy ⟨a, ha⟩, ⟨h, hhM⟩, hh⟩
  obtain ⟨n', hn', rfl⟩ := Ordinal.mem_toZFSet_iff.1 hm
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hn'
  -- Unboundedness is frequency along the final segments of `o`.
  have hmκ' (b : Set.Iio o) : ∃ a : Set.Iio o, b < a ∧ card (y a) ≤ n := by
    obtain ⟨ξ, hξ, hbξ, x, -, hx, h, hinj⟩ :=
      hmκ _ (Ordinal.toZFSet_mem_toZFSet_iff.2 b.property)
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hξ
    refine ⟨⟨a, ha⟩, Ordinal.toZFSet_mem_toZFSet_iff.1 hbξ, ?_⟩
    rw [← (hf.isFunc.2 _ hξ).unique hx (hy ⟨a, ha⟩)]
    simpa using hinj.card_le
  have : NoMaxOrder (Set.Iio o) := ⟨fun b ↦ (hmκ' b).imp fun _ ↦ And.left⟩
  have : Nonempty (Set.Iio o) :=
    ⟨⟨0, pos_iff_ne_zero.2 fun h : o = 0 ↦ hκ0 (by rw [h, Ordinal.toZFSet_zero])⟩⟩
  -- Two of these conditions are compatible, while they are distinct elements of the antichain.
  obtain ⟨a, b, hne, hab⟩ := exists_ne_exists_le_le_of_frequently hJfin Filter.atTop_le_cofinite
    (fun a ↦ (⟨y a, hA (hyA a)⟩ : (finitePartialFunction hM hI hJ).Cond)) (n := n)
    (Filter.frequently_atTop'.2 fun b ↦ (hmκ' b).imp fun _ ⟨h, h'⟩ ↦ ⟨h, h'⟩)
  refine hanti (mem_decode.2 (hyA a)) (mem_decode.2 (hyA b)) (fun he ↦ hne ?_) hab
  have hyab : y a = y b := congrArg Cond.val he
  exact Subtype.ext (Ordinal.toZFSet_injective (hf.eq_of_pair_mem (hy a) (hyab ▸ hy b)))

end CodedPreorder

end TauCeti.Forcing
