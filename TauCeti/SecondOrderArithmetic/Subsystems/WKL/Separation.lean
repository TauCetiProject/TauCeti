/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.WKL.Basic
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec
import TauCeti.SecondOrderArithmetic.Coding.Sequence.Bound
import TauCeti.SecondOrderArithmetic.Subsystems.BinarySeparation
import TauCeti.SecondOrderArithmetic.Subsystems.Induction
import TauCeti.SecondOrderArithmetic.Subsystems.RangeSeparation

/-!
# Equivalence of `WKL₀`, `Σ⁰₁` separation, and injective range separation

Over `RCA₀`, this file proves Simpson's equivalence between weak König's lemma (`WKL₀`),
`Σ⁰₁` separation (`sigma01Sep`), and separation of disjoint ranges of total coded injections
[S, Lemma IV.4.4]. The forward direction `WKL₀ → sigma01Sep` comes from
`TauCeti.SecondOrderArithmetic.models_sigma01Sep_of_forall_exists_path` in
`Subsystems.BinarySeparation`, and the equivalence with injective range separation comes from
`TauCeti.SecondOrderArithmetic.models_sigma01Sep_iff_injective_range_separation` in
`Subsystems.RangeSeparation`.

To derive `WKL` from `Σ⁰₁` separation inside an arbitrary model `M ⊨ RCA₀`, we use the coded
upper bound `B : N → N` on all canonical binary sequence codes of length `k`
(`exists_isBinarySeqCode_bound`, imported from `Coding.Sequence.Bound`). Given an infinite coded
binary tree `T`, the two disjoint `Σ⁰₁` predicates say which child of a node `σ` ceases to have
extensions in `T` at a strictly smaller length. Any separating set `X` selects an extendable
child at every extendable node, so primitive recursion yields a coded binary path through `T`.

## Main results

* `TauCeti.SecondOrderArithmetic.models_sigma01Sep_of_models_WKL0`: every model of `WKL₀`
  satisfies `sigma01Sep`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_of_models_sigma01Sep`: over `basicAxioms` and
  `sigma0kInd 1`, `sigma01Sep` implies `WKL₀`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_sigma01Sep`: over `basicAxioms` and
  `sigma0kInd 1`, `M ⊨ WKL₀ ↔ M ⊨ sigma01Sep`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_models_RCA0_union_sigma01Sep`:
  `M ⊨ WKL₀ ↔ M ⊨ RCA₀ ∪ sigma01Sep`.
* `TauCeti.SecondOrderArithmetic.WKL0_entailsTheory_sigma01Sep` and
  `TauCeti.SecondOrderArithmetic.RCA0_union_sigma01Sep_entailsTheory_WKL0`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_injective_range_separation`: over
  `basicAxioms`, `sigma0kInd 1`, and `sigma0kCA 0`, `WKL₀` is equivalent to separating disjoint
  ranges of total coded injections.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §IV.4, Lemma IV.4.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Formulas for the `Σ⁰₁` turning predicates and path recursion -/

/-- `turnFormula false` says the `1`-child of `σ` dies at a length where the `0`-child still has
an extension in `T`; `turnFormula true` swaps the roles of `0` and `1`. -/
private def turnFormula (swap : Bool) : BareFormula L2 1 2 :=
  let dead : L2.Term (Empty ⊕ Fin 6) := if swap then &2 else &3
  let alive : L2.Term (Empty ⊕ Fin 6) := if swap then &3 else &2
  ∃ⁿ ∃ⁿ ∃ⁿ ∃ⁿ ∃ⁿ (
    L2.isBinarySeqCodeFormula (&0) (&1) ⊓
    L2.extendsSeqFormula (&0) (&1) 0 (&2) ⊓
    L2.extendsSeqFormula (&0) (&1) 1 (&3) ⊓
    L2.ltFormula (&1) (&4) ⊓
    .bdMem (L2.pairTerm (&4) (&5)) 1 ⊓
    L2.noBinaryExtAtFormula dead (&4) (&5) (Sum.inr 0) ⊓
    ∼(L2.noBinaryExtAtFormula alive (&4) (&5) (Sum.inr 0)))

private theorem isSigma01_turnFormula (swap : Bool) : (turnFormula swap).IsSigma0 1 :=
  .exN (.exN (.exN (.exN (.exN (.of_isSigma00 (by simp))))))

private def nextNodeFormula : BareFormula L2 3 1 :=
  let bitExt := (.bdMem (&0) 0 ⊓ L2.extendsSeqFormula (&0) (&1) 0 (&2)) ⊔
    (∼(.bdMem (&0) 0) ⊓ L2.extendsSeqFormula (&0) (&1) 1 (&2))
  (L2.isBinarySeqCodeFormula (&0) (&1) ⊓ bitExt) ⊔
    (∼(L2.isBinarySeqCodeFormula (&0) (&1)) ⊓ (&2 =' 0))

private def extIndFormula : BareFormula L2 1 3 :=
  ∀ⁿ ∀ⁿ ∀ⁿ (.bdMem (L2.pairTerm (&0) (&1)) 2 ⟹ .bdMem (L2.pairTerm (&2) (&3)) 1 ⟹
    L2.isBinarySeqCodeFormula (&1) (&0) ⊓
      (L2.leFormula (&0) (&2) ⟹ ∼(L2.noBinaryExtAtFormula (&1) (&2) (&3) (Sum.inr 0))))

section Models

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-! ### Turning predicate semantics -/

private theorem realize_turnFormula (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B)
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k))
    (swap : Bool) (σ : N) :
    (turnFormula swap).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] ↔
      ∃ l σ₀ σ₁ m : N, L2.IsBinarySeqCode σ l ∧ L2.ExtendsSeq σ l L2.zero σ₀ ∧
        L2.ExtendsSeq σ l L2.one σ₁ ∧ L2.lt l m ∧
        T.NoBinaryExtAt (if swap then σ₀ else σ₁) m ∧
        ¬ T.NoBinaryExtAt (if swap then σ₁ else σ₀) m := by
  have hg (m b : N) : L2.pair m b ∈ hB_coded.graph ↔ b = B m :=
    hB_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA m)
  simp only [turnFormula, BareFormula.Realize, BoundedFormula.realize_exN,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdMem,
    L2.realize_isBinarySeqCodeFormula hB hI0, L2.realize_extendsSeqFormula hB hI0,
    L2.realize_ltFormula, L2.realize_pairTerm, L2.realize_zero, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Matrix.empty_eq Fin.elim0, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, hg]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
  refine exists_congr fun l => exists_congr fun σ₀ => exists_congr fun σ₁ =>
    exists_congr fun m => ?_
  have hno_iff (ρ : L2.Term (Empty ⊕ Fin 6)) :
      (L2.noBinaryExtAtFormula ρ (&4) (&5) (Sum.inr 0)).Realize M Empty.elim
        ![σ, l, σ₀, σ₁, m, B m] Empty.elim ![T, hB_coded.graph] ↔
        T.NoBinaryExtAt (ρ.realize (Sum.elim Empty.elim ![σ, l, σ₀, σ₁, m, B m])) m :=
    L2.realize_noBinaryExtAtFormula_of_bound hB hI0 ρ (&4) (&5) (Sum.inr 0)
      (by simpa using hB_bound m)
  constructor
  · rintro ⟨b, ⟨⟨⟨⟨⟨⟨hbin, h0⟩, h1⟩, hlt⟩, rfl⟩, hd⟩, ha⟩⟩
    exact ⟨hbin, h0, h1, hlt, by cases swap <;> exact (hno_iff _).mp hd,
      by cases swap <;> exact fun h => ha ((hno_iff _).mpr h)⟩
  · rintro ⟨hbin, h0, h1, hlt, hd, ha⟩
    refine ⟨B m, ⟨⟨⟨⟨⟨⟨hbin, h0⟩, h1⟩, hlt⟩, rfl⟩, ?_⟩, ?_⟩⟩
    · cases swap <;> exact (hno_iff _).mpr hd
    · cases swap <;> exact fun h => ha ((hno_iff _).mp h)

private theorem not_exists_turnFormula_both (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B)
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k)) :
    ¬ ∃ σ : N, (turnFormula false).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] ∧
      (turnFormula true).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  rintro ⟨σ, hF, hT'⟩
  obtain ⟨l, σ₀, σ₁, m, hbin, h₀, h₁, hlm, hd₁, ha₀⟩ :=
    (realize_turnFormula hB hI0 hCA hB_coded hB_bound false σ).mp hF
  obtain ⟨l', σ₀', σ₁', m', hbin', h₀', h₁', hl'm', hd₀', ha₁'⟩ :=
    (realize_turnFormula hB hI0 hCA hB_coded hB_bound true σ).mp hT'
  obtain rfl := hbin.isSeqCode.unique_length hB hI0 hbin'.isSeqCode
  obtain rfl := h₀.unique hB hI0 h₀'
  obtain rfl := h₁.unique hB hI0 h₁'
  have hb₀ : L2.IsBinarySeqCode σ₀ (L2.add l L2.one) := h₀.isBinarySeqCode hB hI0 hbin (.inl rfl)
  have hb₁ : L2.IsBinarySeqCode σ₁ (L2.add l L2.one) := h₁.isBinarySeqCode hB hI0 hbin (.inr rfl)
  have hlm_le := (L2.add_one_le_iff hB hI0).mpr hlm
  have hl'm'_le := (L2.add_one_le_iff hB hI0).mpr hl'm'
  rcases L2.lt_trichotomy hB hI0 m m' with hlt | rfl | hgt
  · exact ha₁' (hT.isNatTree.noBinaryExtAt_mono hB hI1 hb₁.isSeqCode hlm_le (L2.le_of_lt hlt) hd₁)
  · exact ha₀ hd₀'
  · exact ha₀ (hT.isNatTree.noBinaryExtAt_mono hB hI1 hb₀.isSeqCode hl'm'_le (L2.le_of_lt hgt) hd₀')

/-! ### Recursive path construction from a separator -/

open scoped Classical in
private noncomputable def nextNode (X : CodedSet M) (σ k : N) : N :=
  if h : L2.IsBinarySeqCode σ k ∧
      ∃ t : N, L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) t then
    Classical.choose h.2
  else
    L2.zero

open scoped Classical in
private theorem nextNode_extendsSeq (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (X : CodedSet M) {σ k : N} (hbin : L2.IsBinarySeqCode σ k) :
    L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) (nextNode X σ k) := by
  have hex : ∃ u : N, L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) u :=
    (L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode _).exists
  simp only [nextNode, hbin, hex, and_self, dite_true]
  exact Classical.choose_spec hex

open scoped Classical in
private theorem isCodedFun2_nextNode (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (X : CodedSet M) :
    M.IsCodedFun2 (codedUniv hCA) (codedUniv hCA) (nextNode X) := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  refine Model.isCodedFun2_of_sigma00_graph hB hI0 hCA nextNodeFormula
    (by simp [nextNodeFormula]) Fin.elim0 ![X] fun σ _ k _ t => ?_
  have hreal : nextNodeFormula.Realize M (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 σ) k) t) ![X] ↔
      (L2.IsBinarySeqCode σ k ∧ L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) t) ∨
        (¬ L2.IsBinarySeqCode σ k ∧ t = L2.zero) := by
    by_cases hX : σ ∈ X <;>
      simp [nextNodeFormula, hX, L2.realize_isBinarySeqCodeFormula hB hI0,
        L2.realize_extendsSeqFormula hB hI0, Fin.snoc]
  rw [hreal]
  by_cases hbin : L2.IsBinarySeqCode σ k
  · have hspec := nextNode_extendsSeq hB hI1 X hbin
    simp only [hbin, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun ht => ht.unique hB hI0 hspec, fun h => h ▸ hspec⟩
  · simp [nextNode, hbin]

private theorem realize_extIndFormula (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} (hT : T.IsBinaryTree) {B s : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B) (hs_coded : M.IsCodedFun (codedUniv hCA) s)
    (hB_bound : ∀ k t : N, L2.IsBinarySeqCode t k → L2.lt t (B k)) (k : N) :
    extIndFormula.Realize M (Fin.snoc Fin.elim0 k) ![T, hB_coded.graph, hs_coded.graph] ↔
      L2.IsBinarySeqCode (s k) k ∧ T.IsExtendable (s k) := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  have hreal : extIndFormula.Realize M (Fin.snoc Fin.elim0 k)
        ![T, hB_coded.graph, hs_coded.graph] ↔
      L2.IsBinarySeqCode (s k) k ∧ ∀ m : N, L2.le k m → ¬ T.NoBinaryExtAt (s k) m := by
    simp only [extIndFormula, BareFormula.Realize, BoundedFormula.realize_allN,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdMem, L2.realize_pairTerm,
      L2.realize_isBinarySeqCodeFormula hB hI0, L2.realize_leFormula,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Matrix.empty_eq Fin.elim0, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      hs_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA k),
      hB_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA _)]
    constructor
    · intro h
      refine ⟨(h (s k) L2.zero (B L2.zero) rfl rfl).1, fun m hkm hno => ?_⟩
      exact (h (s k) m (B m) rfl rfl).2 hkm
        ((L2.realize_noBinaryExtAtFormula_of_bound hB hI0 _ _ _ _
          (by simpa using hB_bound m)).mpr hno)
    · rintro ⟨hbin, hno⟩ y m b rfl rfl
      exact ⟨hbin, fun hkm h => hno m hkm
        ((L2.realize_noBinaryExtAtFormula_of_bound hB hI0 _ _ _ _
          (by simpa using hB_bound m)).mp h)⟩
  rw [hreal]
  refine and_congr_right fun hbin => ?_
  rw [← not_iff_not, ← hT.exists_noBinaryExtAt_iff_not_isExtendable hB hI1 hbin.isSeqCode]
  push Not
  exact Iff.rfl

private theorem isExtendable_of_turn_sep (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B)
    (hB_bound : ∀ k t : N, L2.IsBinarySeqCode t k → L2.lt t (B k))
    {σ k σ₀ σ₁ : N} (hbin : L2.IsBinarySeqCode σ k)
    (h₀ : L2.ExtendsSeq σ k L2.zero σ₀) (h₁ : L2.ExtendsSeq σ k L2.one σ₁)
    (hor : T.IsExtendable σ₀ ∨ T.IsExtendable σ₁) (swap : Bool)
    (hno_turn : ¬ (turnFormula swap).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph]) :
    T.IsExtendable (if swap then σ₀ else σ₁) := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  have hb₀ : L2.IsBinarySeqCode σ₀ (L2.add k L2.one) := h₀.isBinarySeqCode hB hI0 hbin (.inl rfl)
  have hb₁ : L2.IsBinarySeqCode σ₁ (L2.add k L2.one) := h₁.isBinarySeqCode hB hI0 hbin (.inr rfl)
  by_contra hdead
  have halive : T.IsExtendable (if swap then σ₁ else σ₀) := by
    cases swap
    · exact hor.resolve_right hdead
    · exact hor.resolve_left hdead
  have hb_dead : L2.IsBinarySeqCode (if swap then σ₀ else σ₁) (L2.add k L2.one) := by
    cases swap <;> assumption
  have hb_alive : L2.IsBinarySeqCode (if swap then σ₁ else σ₀) (L2.add k L2.one) := by
    cases swap <;> assumption
  obtain ⟨m, hkm, hm⟩ :=
    (hT.exists_noBinaryExtAt_iff_not_isExtendable hB hI1 hb_dead.isSeqCode).mpr hdead
  exact hno_turn <| (realize_turnFormula hB hI0 hCA hB_coded hB_bound swap σ).mpr
    ⟨k, σ₀, σ₁, m, hbin, h₀, h₁, (L2.add_one_le_iff hB hI0).mp hkm, hm, fun hno_a =>
      (hT.exists_noBinaryExtAt_iff_not_isExtendable hB hI1 hb_alive.isSeqCode).mp
        ⟨m, hkm, hno_a⟩ halive⟩

open scoped Classical in
private theorem exists_extendable_nodeSeq (hM : M ⊨ RCA0) {T X : CodedSet M}
    (hT : T.IsInfiniteBinaryTree) {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) B)
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k))
    (hsep : ∀ σ : N,
      ((turnFormula false).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] → σ ∈ X) ∧
      ((turnFormula true).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] → σ ∉ X)) :
    ∃ s : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) s ∧
      s L2.zero = L2.zero ∧
      (∀ k : N, L2.ExtendsSeq (s k) k (if s k ∈ X then L2.zero else L2.one) (s (L2.add k L2.one))) ∧
      (∀ k : N, L2.IsBinarySeqCode (s k) k ∧ T.IsExtendable (s k)) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨s, hs_coded, hs0, hssucc⟩ := exists_primrec_unary hM (codedUniv hCA) (mem_codedUniv hCA)
    L2.zero (nextNode X) (isCodedFun2_nextNode hB hI1 hCA X)
  have hstep_ext (k : N) (hbin : L2.IsBinarySeqCode (s k) k) :
      L2.ExtendsSeq (s k) k (if s k ∈ X then L2.zero else L2.one) (s (L2.add k L2.one)) := by
    rw [hssucc k]
    exact nextNode_extendsSeq hB hI1 X hbin
  have hind : ∀ k : N, L2.IsBinarySeqCode (s k) k ∧ T.IsExtendable (s k) :=
    induction_of_models_pi0kInd (models_pi01Ind hM) extIndFormula
      (.allN (.allN (.allN (.of_isSigma00 (by simp)))))
      Fin.elim0 ![T, hB_coded.graph, hs_coded.graph]
      (realize_extIndFormula hB hI1 hCA hT.isBinaryTree hB_coded hs_coded hB_bound)
      (by rw [hs0]; exact ⟨L2.isBinarySeqCode_zero_zero hB,
        hT.isInfiniteNatTree.isExtendable_zero hB hI0⟩)
      fun k ⟨hbin, hext⟩ => by
        obtain ⟨σ₀, h₀, -⟩ := L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode L2.zero
        obtain ⟨σ₁, h₁, -⟩ := L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode L2.one
        have hor := hT.isBinaryTree.isExtendable_or_of_extendsSeq hB hI0 hext h₀ h₁
        by_cases hX : s k ∈ X
        · have hchoice : L2.ExtendsSeq (s k) k L2.zero (s (L2.add k L2.one)) := by
            simpa only [hX, ite_true] using hstep_ext k hbin
          rw [hchoice.unique hB hI0 h₀]
          exact ⟨h₀.isBinarySeqCode hB hI0 hbin (.inl rfl),
            isExtendable_of_turn_sep hB hI1 hCA hT.isBinaryTree hB_coded hB_bound hbin h₀ h₁ hor
              true fun h => (hsep (s k)).2 h hX⟩
        · have hchoice : L2.ExtendsSeq (s k) k L2.one (s (L2.add k L2.one)) := by
            simpa only [hX, ite_false] using hstep_ext k hbin
          rw [hchoice.unique hB hI0 h₁]
          exact ⟨h₁.isBinarySeqCode hB hI0 hbin (.inr rfl),
            isExtendable_of_turn_sep hB hI1 hCA hT.isBinaryTree hB_coded hB_bound hbin h₀ h₁ hor
              false fun h => hX ((hsep (s k)).1 h)⟩
  exact ⟨s, hs_coded, hs0, fun k => hstep_ext k (hind k).1, hind⟩

private theorem exists_isPath_of_models_sigma01Sep (hM : M ⊨ RCA0) (hS : M ⊨ sigma01Sep)
    {T : CodedSet M} (hT : T.IsInfiniteBinaryTree) : ∃ f : CodedSet M, f.IsPath T := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨B, hB_coded, hB_bound⟩ := exists_isBinarySeqCode_bound hM
  obtain ⟨X, hX⟩ := (M.satisfies_sepInstance (turnFormula false) (turnFormula true)).mp
    (models_sigma01Sep_iff.mp hS 0 2 (turnFormula false) (turnFormula true)
      (isSigma01_turnFormula false) (isSigma01_turnFormula true))
    Fin.elim0 ![T, hB_coded.graph]
    (not_exists_turnFormula_both hB hI1 hCA hT.isBinaryTree hB_coded hB_bound)
  obtain ⟨s, hs_coded, -, hs_step, hs_ind⟩ :=
    exists_extendable_nodeSeq hM hT hB_coded hB_bound fun σ => by
      simpa only [Matrix.Fin.snoc_vecEmpty] using hX σ
  let chiX : N → N := open scoped Classical in fun v => if v ∈ X then L2.zero else L2.one
  have hchi_coded : M.IsCodedFun (codedUniv hCA) chiX :=
    Model.isCodedFun_of_sigma00_graph hB hI0 hCA
      ((.bdMem (&0) 0 ⊓ (&1 =' 0)) ⊔ (∼(.bdMem (&0) 0) ⊓ (&1 =' 1)))
      (by simp) Fin.elim0 ![X] fun v _ y => by
        by_cases hv : v ∈ X <;> simp [chiX, hv, Fin.snoc]
  have hf_coded : M.IsCodedFun (codedUniv hCA) (chiX ∘ s) :=
    hs_coded.comp hB hI0 (models_RCA0_iff.mp hM).2.2 hchi_coded fun _ _ => mem_codedUniv hCA _
  refine ⟨hf_coded.graph, CodedSet.IsNatPath.isPath hB hI0 hT.isBinaryTree ?_⟩
  refine (CodedSet.isNatPath_iff_pair_and_prefixes hB hI0).mpr ⟨?_, fun k => ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := hf_coded.mem_graph.mp hp
    exact ⟨i, chiX (s i), rfl⟩
  · refine ⟨s k, (hs_ind k).2.mem hT.isBinaryTree.isNatTree, (hs_ind k).1.isSeqCode,
      fun i j hik => ?_⟩
    rw [hf_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA i)]
    have hpref := hs_coded.isSeqPrefix_of_le hB hI1 (mem_codedUniv hCA)
      (fun m => (hs_step m).isSeqPrefix hB) ((L2.add_one_le_iff hB hI0).mpr hik)
    have hagree := ((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 (hs_ind (L2.add i L2.one)).1.isSeqCode
      (hs_ind k).1.isSeqCode).mp hpref).2 i j (L2.lt_add_one hB i)
    rw [← hagree, (hs_step i).seqAt_iff hB hI0]
    simp only [L2.lt_irrefl hB hI0, false_and, true_and, false_or, Function.comp_apply, chiX]

/-! ### Equivalence theorems -/

/-- Every model of `WKL₀` satisfies `Σ⁰₁` separation [S, IV.4.4]. -/
theorem models_sigma01Sep_of_models_WKL0 (hM : M ⊨ WKL0) : M ⊨ sigma01Sep := by
  obtain ⟨hR, hW⟩ := models_WKL0_iff.mp hM
  exact models_sigma01Sep_of_forall_exists_path (models_RCA0_iff.mp hR).1
    (models_RCA0_iff.mp hR).2.1 (models_sigma0kCA_zero_of_models_RCA0 hR)
    ((Model.modelsWKL_def M).mp hW)

/-- Over `basicAxioms` and `Σ⁰₁` induction, `Σ⁰₁` separation implies `WKL₀` [S, IV.4.4]. -/
theorem models_WKL0_of_models_sigma01Sep (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hS : M ⊨ sigma01Sep) : M ⊨ WKL0 := by
  have hR : M ⊨ RCA0 := models_RCA0_iff.mpr ⟨hB, hI, models_delta01CA_of_models_sigma01Sep hS⟩
  exact models_WKL0_iff.mpr ⟨hR, (Model.modelsWKL_def M).mpr fun _ hT =>
    exists_isPath_of_models_sigma01Sep hR hS hT⟩

/-- Over `basicAxioms` and `Σ⁰₁` induction (in particular, over `RCA₀`), `WKL₀` is equivalent to
`Σ⁰₁` separation [S, IV.4.4]. -/
theorem models_WKL0_iff_sigma01Sep (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) :
    M ⊨ WKL0 ↔ M ⊨ sigma01Sep :=
  ⟨models_sigma01Sep_of_models_WKL0, models_WKL0_of_models_sigma01Sep hB hI⟩

/-- A second-order model satisfies `WKL₀` if and only if it satisfies `RCA₀ ∪ sigma01Sep`
[S, IV.4.4]. -/
theorem models_WKL0_iff_models_RCA0_union_sigma01Sep :
    M ⊨ WKL0 ↔ M ⊨ RCA0 ∪ sigma01Sep := by
  rw [Theory.model_union_iff]
  exact ⟨fun h => ⟨models_RCA0_of_models_WKL0 h, models_sigma01Sep_of_models_WKL0 h⟩,
    fun ⟨hR, hS⟩ => models_WKL0_of_models_sigma01Sep (models_RCA0_iff.mp hR).1
      (models_RCA0_iff.mp hR).2.1 hS⟩

/-- `WKL₀` semantically entails `Σ⁰₁` separation [S, IV.4.4]. -/
theorem WKL0_entailsTheory_sigma01Sep : WKL0.EntailsTheory sigma01Sep :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_sigma01Sep_of_models_WKL0 hM

/-- `RCA₀ ∪ sigma01Sep` semantically entails `WKL₀` [S, IV.4.4]. -/
theorem RCA0_union_sigma01Sep_entailsTheory_WKL0 :
    (RCA0 ∪ sigma01Sep).EntailsTheory WKL0 :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM =>
    models_WKL0_iff_models_RCA0_union_sigma01Sep.mpr hM

/-- Over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
`WKL₀` is equivalent to separating disjoint ranges of total coded injections [S, IV.4.4]. -/
theorem models_WKL0_iff_injective_range_separation (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 1) (hCA : M ⊨ sigma0kCA 0) :
    M ⊨ WKL0 ↔
      ∀ f g : N → N, M.IsCodedFun (codedUniv hCA) f → M.IsCodedFun (codedUniv hCA) g →
        Function.Injective f → Function.Injective g → Disjoint (Set.range f) (Set.range g) →
        ∃ X : CodedSet M, ∀ i, f i ∈ X ∧ g i ∉ X :=
  (models_WKL0_iff_sigma01Sep hB hI).trans
    (models_sigma01Sep_iff_injective_range_separation hB
      (models_setInd_of_models_sigma0kInd hI) hCA)

end Models

end TauCeti.SecondOrderArithmetic
