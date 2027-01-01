/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Total

/-!
# Coded trees and paths in models of `RCA₀`

This file defines coded trees `T ⊆ Seq`, infinite and finitely branching trees, binary trees
`T ⊆ 2^{<N}`, and infinite paths inside any extensional `L₂`-model `M` on top of the canonical
Gödel `β`-sequence coding of `Coding.Sequence` and total coded sequences `CodedSet.IsNatSeq`
from `Coding.Sequence.Total` [S, I.6.5, I.10.1, III.7.1].

All definitions are expressed directly in terms of `TauCeti.SecondOrder.CodedSet M` and the
`L2`-coding predicates (`L2.IsSeqCode`, `L2.IsBinarySeqCode`, `L2.IsSeqPrefix`, `L2.ExtendsSeq`,
`L2.SeqAt`). Internal tree infiniteness is defined as having a node of every length
(`∀ k, ∃ s ∈ T, IsSeqCode s k`), distinguishing it from Mathlib's ambient `Set.Infinite`; it
implies unboundedness of node codes in `N` (`IsInfiniteNatTree.infinite`), though unboundedness
alone does not imply infiniteness for general coded trees.

## Main definitions

* `TauCeti.SecondOrder.CodedSet.IsNatTree`: coded trees `T ⊆ Seq`, downward closed under
  `L2.IsSeqPrefix`.
* `TauCeti.SecondOrder.CodedSet.IsInfiniteNatTree`: coded trees containing a sequence of every
  length `k : N`.
* `TauCeti.SecondOrder.CodedSet.IsFinitelyBranchingTree`: coded trees whose nodes have bounded
  immediate child labels.
* `TauCeti.SecondOrder.CodedSet.IsExtendable`: nodes with extensions of unbounded length,
  the candidates for prefixes of an infinite path.
* `TauCeti.SecondOrder.CodedSet.IsNatPath`: coded total sequences whose finite prefixes all lie
  in a tree.
* `TauCeti.SecondOrder.CodedSet.IsBinaryTree`, `IsInfiniteBinaryTree`, and `IsPath`: binary
  specializations (`2^{<N}`) [S, I.10.1].

## Main results

* `TauCeti.SecondOrder.CodedSet.IsInfiniteNatTree.infinite`: the node codes of an infinite tree
  form an internally infinite coded set.
* `TauCeti.SecondOrder.CodedSet.IsBinaryTree.isFinitelyBranchingTree`: every binary tree is
  finitely branching.
* `TauCeti.SecondOrder.CodedSet.IsNatPath.isInfiniteNatTree`, `IsPath.isInfiniteBinaryTree`, and
  `IsNatPath.isPath`: a tree with a coded infinite path is infinite, and every path through a
  binary tree is a binary path.
* `TauCeti.SecondOrder.CodedSet.entry_of_mem_of_isSeqCode`,
  `exists_natTree_of_isSigma00`, and `IsNatTree.isFinitelyBranchingTree_of_entry_bound`:
  constructing coded trees from `Σ⁰₀`-definable entry predicates and establishing finite
  branching from last-entry bounds.
* `TauCeti.SecondOrder.CodedSet.exists_fullNatTree`, `exists_fullBinaryTree`, and
  `exists_prefixTree_of_isNatSeq`: concrete witnesses in any model of `basicAxioms`, `Σ⁰₁`
  induction, and `Σ⁰₀` comprehension.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.6.5, I.10.1, III.7.1.
-/

public section

universe w

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section Defs

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- `T : CodedSet M` is a coded tree in `N^{<N}`: it consists of canonical sequence codes and is
downward closed under `L2.IsSeqPrefix` [S, I.6.5, III.7.1]. -/
def IsNatTree (T : CodedSet M) : Prop :=
  (∀ s ∈ T, ∃ l : N, L2.IsSeqCode s l) ∧
    ∀ s t : N, t ∈ T → L2.IsSeqPrefix s t → s ∈ T

theorem isNatTree_def (T : CodedSet M) :
    T.IsNatTree ↔
      (∀ s ∈ T, ∃ l : N, L2.IsSeqCode s l) ∧
        ∀ s t : N, t ∈ T → L2.IsSeqPrefix s t → s ∈ T :=
  (Iff.rfl)

/-- `T : CodedSet M` is an infinite coded tree in `N^{<N}`: a coded tree containing a sequence of
every length `k : N` [S, I.6.5, III.7.1]. -/
def IsInfiniteNatTree (T : CodedSet M) : Prop :=
  T.IsNatTree ∧ ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k

theorem isInfiniteNatTree_def (T : CodedSet M) :
    T.IsInfiniteNatTree ↔ T.IsNatTree ∧ ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k :=
  (Iff.rfl)

/-- `T : CodedSet M` is finitely branching inside `M`: every node `s ∈ T` has bounded immediate
child labels [S, I.6.5, III.7.1]. -/
def IsFinitelyBranchingTree (T : CodedSet M) : Prop :=
  T.IsNatTree ∧
    ∀ s ∈ T, ∀ l : N, L2.IsSeqCode s l →
      ∃ b : N, ∀ j s' : N, s' ∈ T → L2.ExtendsSeq s l j s' → L2.lt j b

theorem isFinitelyBranchingTree_def (T : CodedSet M) :
    T.IsFinitelyBranchingTree ↔
      T.IsNatTree ∧
        ∀ s ∈ T, ∀ l : N, L2.IsSeqCode s l →
          ∃ b : N, ∀ j s' : N, s' ∈ T → L2.ExtendsSeq s l j s' → L2.lt j b :=
  (Iff.rfl)

/-- `f : CodedSet M` codes an infinite path through the coded tree `T` [S, I.6.5, III.7.1]. -/
def IsNatPath (f T : CodedSet M) : Prop :=
  f.IsNatSeq ∧
    ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k ∧
      ∀ i j : N, L2.lt i k → (L2.pair i j ∈ f ↔ L2.SeqAt s i j)

theorem isNatPath_def (f T : CodedSet M) :
    f.IsNatPath T ↔
      f.IsNatSeq ∧
        ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k ∧
          ∀ i j : N, L2.lt i k → (L2.pair i j ∈ f ↔ L2.SeqAt s i j) :=
  (Iff.rfl)

/-- `T : CodedSet M` is a coded binary tree in `2^{<N}` [S, I.10.1]. -/
def IsBinaryTree (T : CodedSet M) : Prop :=
  (∀ s ∈ T, ∃ l : N, L2.IsBinarySeqCode s l) ∧
    ∀ s t : N, t ∈ T → L2.IsSeqPrefix s t → s ∈ T

theorem isBinaryTree_def (T : CodedSet M) :
    T.IsBinaryTree ↔
      (∀ s ∈ T, ∃ l : N, L2.IsBinarySeqCode s l) ∧
        ∀ s t : N, t ∈ T → L2.IsSeqPrefix s t → s ∈ T :=
  (Iff.rfl)

/-- `T : CodedSet M` is a coded infinite binary tree in `M` [S, I.10.1]. -/
def IsInfiniteBinaryTree (T : CodedSet M) : Prop :=
  T.IsBinaryTree ∧ ∀ k : N, ∃ s ∈ T, L2.IsBinarySeqCode s k

theorem isInfiniteBinaryTree_def (T : CodedSet M) :
    T.IsInfiniteBinaryTree ↔ T.IsBinaryTree ∧ ∀ k : N, ∃ s ∈ T, L2.IsBinarySeqCode s k :=
  (Iff.rfl)

/-- `f : CodedSet M` codes an infinite binary path through `T` [S, I.10.1]. -/
def IsPath (f T : CodedSet M) : Prop :=
  f.IsNatPath T ∧ ∀ i j : N, L2.pair i j ∈ f → j = L2.zero ∨ j = L2.one

theorem isPath_def (f T : CodedSet M) :
    f.IsPath T ↔
      f.IsNatPath T ∧ ∀ i j : N, L2.pair i j ∈ f → j = L2.zero ∨ j = L2.one :=
  (Iff.rfl)

end Defs

section Properties

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Every member of a coded tree is a canonical sequence code. -/
theorem IsNatTree.exists_isSeqCode {T : CodedSet M} (hT : T.IsNatTree) {s : N} (hs : s ∈ T) :
    ∃ l : N, L2.IsSeqCode s l :=
  hT.1 s hs

/-- A coded tree is closed downward under `L2.IsSeqPrefix`. -/
theorem IsNatTree.mem_of_isSeqPrefix {T : CodedSet M} (hT : T.IsNatTree) {s t : N}
    (ht : t ∈ T) (hp : L2.IsSeqPrefix s t) : s ∈ T :=
  hT.2 s t ht hp

/-- Every nonempty coded tree contains the empty sequence `0`. -/
theorem IsNatTree.zero_mem_of_nonempty (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsNatTree) {t : N} (ht : t ∈ T) : (L2.zero : N) ∈ T := by
  obtain ⟨l, hl⟩ := hT.1 t ht
  exact hT.2 L2.zero t ht (L2.isSeqPrefix_zero_of_isSeqCode hB hI hl)

/-- The underlying coded tree of an infinite coded tree. -/
theorem IsInfiniteNatTree.isNatTree {T : CodedSet M} (hT : T.IsInfiniteNatTree) : T.IsNatTree :=
  hT.1

/-- An infinite coded tree contains a sequence of every length. -/
theorem IsInfiniteNatTree.exists_mem_isSeqCode {T : CodedSet M} (hT : T.IsInfiniteNatTree) (k : N) :
    ∃ s ∈ T, L2.IsSeqCode s k :=
  hT.2 k

/-- Every infinite coded tree contains the empty sequence `0`. -/
theorem IsInfiniteNatTree.zero_mem (hB : M ⊨ basicAxioms)
    {T : CodedSet M} (hT : T.IsInfiniteNatTree) : (L2.zero : N) ∈ T := by
  obtain ⟨s, hs, hs0⟩ := hT.2 L2.zero
  exact hT.1.2 L2.zero s hs ((L2.isSeqPrefix_def _ _).mpr
    ⟨L2.zero, L2.zero, L2.isSeqCode_zero_zero hB, hs0, L2.le_refl L2.zero,
      fun i _ hi => absurd hi (L2.not_lt_zero hB i)⟩)

/-- Every infinite coded tree is unbounded in `N`. -/
theorem IsInfiniteNatTree.infinite (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsInfiniteNatTree) : T.Infinite := by
  refine T.infinite_def.mpr fun a => ?_
  obtain ⟨s, hs, hsl⟩ := hT.2 (L2.add a L2.one)
  exact ⟨s, hs, (L2.add_one_le_iff hB hI).mp (hsl.le_self hB hI)⟩

/-- The underlying coded tree of a finitely branching coded tree. -/
theorem IsFinitelyBranchingTree.isNatTree {T : CodedSet M} (hT : T.IsFinitelyBranchingTree) :
    T.IsNatTree :=
  hT.1

/-- The underlying coded total sequence of a coded path. -/
theorem IsNatPath.isNatSeq {f T : CodedSet M} (h : f.IsNatPath T) : f.IsNatSeq :=
  h.1

/-- A coded tree admitting a coded infinite path is infinite. -/
theorem IsNatPath.isInfiniteNatTree {f T : CodedSet M} (hT : T.IsNatTree) (hf : f.IsNatPath T) :
    T.IsInfiniteNatTree :=
  ⟨hT, fun k => by obtain ⟨s, hs, hsk, -⟩ := hf.2 k; exact ⟨s, hs, hsk⟩⟩

/-- Every finite prefix of a coded path in `T` is uniquely determined. -/
theorem IsNatPath.existsUnique_prefix_mem (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {f T : CodedSet M} (hf : f.IsNatPath T) (k : N) :
    ∃! s : N, s ∈ T ∧ L2.IsSeqCode s k ∧
      ∀ i j : N, L2.lt i k → (L2.pair i j ∈ f ↔ L2.SeqAt s i j) := by
  obtain ⟨s, hs, hsk, hagree⟩ := hf.2 k
  refine ⟨s, ⟨hs, hsk, hagree⟩, fun s' ⟨_, hsk', hagree'⟩ => ?_⟩
  exact hsk'.ext hB hI hsk fun i j hi => (hagree' i j hi).symm.trans (hagree i j hi)

/-- Consecutive prefix codes along a coded path exist in `T`, agree with `f`, and are related by
single-element extension. -/
theorem IsNatPath.exists_prefix_extends (hB : M ⊨ basicAxioms)
    {f T : CodedSet M} (hf : f.IsNatPath T) (k : N) :
    ∃ s s' j : N, s ∈ T ∧ s' ∈ T ∧ L2.pair k j ∈ f ∧ L2.ExtendsSeq s k j s' ∧
      (∀ i y : N, L2.lt i k → (L2.pair i y ∈ f ↔ L2.SeqAt s i y)) ∧
      (∀ i y : N, L2.lt i (L2.add k L2.one) → (L2.pair i y ∈ f ↔ L2.SeqAt s' i y)) := by
  obtain ⟨s, hs, hcode, hagree⟩ := hf.2 k
  obtain ⟨s', hs', hcode', hagree'⟩ := hf.2 (L2.add k L2.one)
  obtain ⟨j, hj, -⟩ := ((isNatSeq_def f).mp hf.1).2 k
  refine ⟨s, s', j, hs, hs', hj, (L2.extendsSeq_def _ _ _ _).mpr
    ⟨hcode, hcode', fun i y hi => (hagree i y hi).symm.trans
      (hagree' i y ((L2.lt_add_one_iff hB).mpr (L2.le_of_lt hi))),
      (hagree' k j (L2.lt_add_one hB k)).mp hj⟩, hagree, hagree'⟩

/-- Every member of a coded binary tree is a canonical binary sequence code. -/
theorem IsBinaryTree.exists_isBinarySeqCode {T : CodedSet M} (hT : T.IsBinaryTree) {s : N}
    (hs : s ∈ T) : ∃ l : N, L2.IsBinarySeqCode s l :=
  hT.1 s hs

/-- Every coded binary tree is a coded tree in `N^{<N}`. -/
theorem IsBinaryTree.isNatTree {T : CodedSet M} (hT : T.IsBinaryTree) : T.IsNatTree :=
  ⟨fun s hs => let ⟨l, hl⟩ := hT.1 s hs; ⟨l, hl.isSeqCode⟩, hT.2⟩

/-- Every coded binary tree is finitely branching. -/
theorem IsBinaryTree.isFinitelyBranchingTree (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsBinaryTree) : T.IsFinitelyBranchingTree := by
  refine ⟨hT.isNatTree, fun s _ l _ => ⟨L2.add L2.one L2.one, fun j s' hs' hext => ?_⟩⟩
  obtain ⟨l', hl'⟩ := hT.1 s' hs'
  exact hl'.lt_two_of_seqAt hB hI ((L2.extendsSeq_def s l j s').mp hext).2.2.2

/-- The underlying binary tree of an infinite coded binary tree. -/
theorem IsInfiniteBinaryTree.isBinaryTree {T : CodedSet M} (hT : T.IsInfiniteBinaryTree) :
    T.IsBinaryTree :=
  hT.1

/-- Every infinite coded binary tree is an infinite coded tree in `N^{<N}`. -/
theorem IsInfiniteBinaryTree.isInfiniteNatTree {T : CodedSet M} (hT : T.IsInfiniteBinaryTree) :
    T.IsInfiniteNatTree :=
  ⟨hT.1.isNatTree, fun k => let ⟨s, hs, hsk⟩ := hT.2 k; ⟨s, hs, hsk.isSeqCode⟩⟩

/-- The underlying coded tree path of a binary path. -/
theorem IsPath.isNatPath {f T : CodedSet M} (h : f.IsPath T) : f.IsNatPath T :=
  h.1

/-- Every coded path through a coded binary tree is a binary path. -/
theorem IsNatPath.isPath (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {f T : CodedSet M} (hT : T.IsBinaryTree) (hf : f.IsNatPath T) : f.IsPath T := by
  refine ⟨hf, fun i j hij => ?_⟩
  obtain ⟨s, hs, hsk, hagree⟩ := hf.2 (L2.add i L2.one)
  obtain ⟨l, hl⟩ := hT.1 s hs
  obtain rfl := hl.isSeqCode.unique_length hB hI hsk
  exact ((L2.isBinarySeqCode_def s _).mp hl).2 i j (L2.lt_add_one hB i)
    ((hagree i j (L2.lt_add_one hB i)).mp hij)

/-- A coded binary tree admitting a coded binary path is infinite. -/
theorem IsPath.isInfiniteBinaryTree {f T : CodedSet M} (hT : T.IsBinaryTree) (hf : f.IsPath T) :
    T.IsInfiniteBinaryTree :=
  ⟨hT, fun k => by
    obtain ⟨s, hs, hsk, hagree⟩ := hf.1.2 k
    exact ⟨s, hs, (L2.isBinarySeqCode_def s k).mpr
      ⟨hsk, fun i j hi hat => hf.2 i j ((hagree i j hi).mpr hat)⟩⟩⟩

/-- A set of pairs is a path precisely when it agrees with a node at every length.
Agreement at length `i + 1` already forces totality and functionality at `i`. -/
theorem isNatPath_iff_pair_and_prefixes (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {f T : CodedSet M} :
    f.IsNatPath T ↔ (∀ p ∈ f, ∃ i j : N, p = L2.pair i j) ∧
      ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k ∧
        ∀ i j : N, L2.lt i k → (L2.pair i j ∈ f ↔ L2.SeqAt s i j) := by
  rw [isNatPath_def, isNatSeq_def]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hp, h⟩ => ⟨⟨hp, fun i => ?_⟩, h⟩⟩
  obtain ⟨s, _, hs, ha⟩ := h (L2.add i L2.one)
  exact (existsUnique_congr fun j => ha i j (L2.lt_add_one hB i)).mpr
    (hs.existsUnique_seqAt hB hI (L2.lt_add_one hB i))

end Properties

section Extendable

variable {N : Type w} [L2.Structure N] {M : Model N} {T : CodedSet M}

/-- A node is extendable if it has extensions in the tree of arbitrarily large internal length.
This is the internal analogue of `TauCeti.SecondOrderArithmetic.IsExtendable` for lists. -/
def IsExtendable (T : CodedSet M) (s : N) : Prop :=
  ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l

theorem isExtendable_def (T : CodedSet M) (s : N) :
    T.IsExtendable s ↔
      ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l :=
  (Iff.rfl)

/-- Downward closure puts every extendable node in the tree. -/
theorem IsExtendable.mem (hT : T.IsNatTree) {s : N} (hs : T.IsExtendable s) : s ∈ T := by
  obtain ⟨t, ht, hp, -⟩ := hs L2.zero
  exact hT.mem_of_isSeqPrefix ht hp

/-- Every prefix of an extendable node is extendable. -/
theorem IsExtendable.of_isSeqPrefix (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {s t : N} (ht : T.IsExtendable t) (hst : L2.IsSeqPrefix s t) :
    T.IsExtendable s := fun k => by
  obtain ⟨u, hu, htu, hl⟩ := ht k
  exact ⟨u, hu, hst.trans hB hI htu, hl⟩

/-- The root of an infinite coded tree is extendable. -/
theorem IsInfiniteNatTree.isExtendable_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hT : T.IsInfiniteNatTree) : T.IsExtendable L2.zero := fun k => by
  obtain ⟨t, ht, htk⟩ := hT.exists_mem_isSeqCode k
  exact ⟨t, ht, L2.isSeqPrefix_zero_of_isSeqCode hB hI htk, k, htk, L2.le_refl k⟩

/-- Every node on a coded path is extendable. -/
theorem IsNatPath.isExtendable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {f : CodedSet M} (hf : f.IsNatPath T) {s n : N} (hn : L2.IsSeqCode s n)
    (ha : ∀ i j : N, L2.lt i n → (L2.pair i j ∈ f ↔ L2.SeqAt s i j)) :
    T.IsExtendable s := by
  intro k
  have hnm := L2.le_add_right hB hI n k
  obtain ⟨t, ht, htm, hb⟩ := hf.2 (L2.add n k)
  refine ⟨t, ht, ?_, _, htm, L2.le_add_left hB hI n k⟩
  exact (L2.isSeqPrefix_def s t).mpr ⟨n, _, hn, htm, hnm, fun i j hi =>
    (ha i j hi).symm.trans (hb i j (L2.lt_of_lt_of_le hB hI hi hnm))⟩

end Extendable

section Witnesses

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- The full coded tree `N^{<N}` exists and is an infinite coded tree in any model of
`basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension. -/
theorem exists_fullNatTree (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) :
    ∃ T : CodedSet M, (∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsSeqCode s l) ∧ T.IsInfiniteNatTree := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 1 0 := L2.exLtN (&0 + 1) (L2.isSeqCodeFormula (&0) (&1))
  obtain ⟨T, hT⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ (.of_isSigma00 (by simp [φ])))
      Fin.elim0 Fin.elim0
  have hT_iff : ∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsSeqCode s l := fun s => by
    rw [hT s]
    simp only [φ, BareFormula.Realize, L2.realize_exLtN, L2.realize_isSeqCodeFormula hB hI0,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_zero]
    exact ⟨fun ⟨l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨l, hl.lt_add_one hB hI0, hl⟩⟩
  have htree : T.IsNatTree :=
    ⟨fun s hs => (hT_iff s).mp hs, fun s t _ hp => by
      obtain ⟨l₁, -, hs', -, -, -⟩ := (L2.isSeqPrefix_def s t).mp hp
      exact (hT_iff s).mpr ⟨l₁, hs'⟩⟩
  refine ⟨T, hT_iff, htree, fun k => ?_⟩
  obtain ⟨s, ⟨hsk, -⟩, -⟩ := L2.existsUnique_constSeqCode hB hI L2.zero k
  exact ⟨s, (hT_iff s).mpr ⟨k, hsk⟩, hsk⟩

/-- The full coded binary tree `2^{<N}` exists, is an infinite coded binary tree, and admits a
coded binary path in any model of `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension. -/
theorem exists_fullBinaryTree (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) :
    ∃ T : CodedSet M, (∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsBinarySeqCode s l) ∧
      T.IsInfiniteBinaryTree ∧ ∃ f : CodedSet M, f.IsPath T := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 1 0 := L2.exLtN (&0 + 1) (L2.isBinarySeqCodeFormula (&0) (&1))
  obtain ⟨T, hT⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ (.of_isSigma00 (by simp [φ])))
      Fin.elim0 Fin.elim0
  have hT_iff : ∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsBinarySeqCode s l := fun s => by
    rw [hT s]
    simp only [φ, BareFormula.Realize, L2.realize_exLtN, L2.realize_isBinarySeqCodeFormula hB hI0,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_zero]
    exact ⟨fun ⟨l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨l, hl.isSeqCode.lt_add_one hB hI0, hl⟩⟩
  have hbinTree : T.IsBinaryTree :=
    ⟨fun s hs => (hT_iff s).mp hs, fun s t ht hp => by
      obtain ⟨l₂, hl₂⟩ := (hT_iff t).mp ht
      obtain ⟨l₁, -, hl₁⟩ := hp.isBinarySeqCode hB hI0 hl₂
      exact (hT_iff s).mpr ⟨l₁, hl₁⟩⟩
  obtain ⟨f, hf, hpair⟩ := exists_isNatSeq_const hB hI0 hCA L2.zero
  have hpath : f.IsPath T :=
    ⟨⟨hf, fun k => by
        obtain ⟨s, ⟨hsk, hagree⟩, -⟩ := hf.existsUnique_prefix hB hI k
        have hbin : L2.IsBinarySeqCode s k :=
          (L2.isBinarySeqCode_def s k).mpr
            ⟨hsk, fun i j hi hat => .inl ((hpair i j).mp ((hagree i j hi).mp hat))⟩
        exact ⟨s, (hT_iff s).mpr ⟨k, hbin⟩, hsk, fun i j hi => (hagree i j hi).symm⟩⟩,
      fun i j hij => .inl ((hpair i j).mp hij)⟩
  exact ⟨T, hT_iff, hpath.isInfiniteBinaryTree hbinTree, f, hpath⟩

/-- If every member of `T` is a canonical sequence code whose entries satisfy `P l i v` at its
length `l`, then any decoded entry `(i, v)` of `s ∈ T` of known length `k` satisfies `P k i v`. -/
theorem entry_of_mem_of_isSeqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} {P : N → N → N → Prop}
    (hT : ∀ s ∈ T, ∃ l : N, L2.IsSeqCode s l ∧
      ∀ i v : N, L2.lt i l → L2.SeqAt s i v → P l i v)
    {s k i v : N} (hs : s ∈ T) (hsk : L2.IsSeqCode s k)
    (hi : L2.lt i k) (hat : L2.SeqAt s i v) : P k i v := by
  obtain ⟨l, hl, he⟩ := hT s hs
  obtain rfl := hl.unique_length hB hI hsk
  exact he i v hi hat

/-- Every `Σ⁰₀`-definable entry predicate `P l i v` that is downward monotone in the sequence
length `l` defines a coded tree `T ⊆ Seq` in any model of `basicAxioms`, `Σ⁰₀` induction, and
`Σ⁰₀` comprehension: a canonical sequence code `c` of length `l` belongs to `T` iff every decoded
entry `(i, v)` with `i < l` satisfies `P l i v`. -/
theorem exists_natTree_of_isSigma00 (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (φ : BareFormula L2 (n + 3) s) (hφ : φ.IsSigma00)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) {P : N → N → N → Prop}
    (hP : ∀ l i v : N, L2.lt i l →
      (φ.Realize M (Fin.snoc (Fin.snoc (Fin.snoc xs l) i) v) Xs ↔ P l i v))
    (hmono : ∀ l₁ l₂ i v : N, L2.le l₁ l₂ → L2.lt i l₁ → P l₂ i v → P l₁ i v) :
    ∃ T : CodedSet M,
      (∀ c : N, c ∈ T ↔ ∃ l : N, L2.IsSeqCode c l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt c i v → P l i v) ∧
      T.IsNatTree := by
  let σ : Fin (n + 3) → L2.Term (Empty ⊕ Fin (n + 4)) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun j : Fin n => &(Fin.castAdd 4 j))
      (&((Fin.last (n + 1)).castSucc.castSucc)))
      (&((Fin.last (n + 2)).castSucc)))
      (&(Fin.last (n + 3)))
  let φ' : BareFormula L2 (n + 4) s := φ.substBoundN σ
  let ψ : BareFormula L2 (n + 1) s :=
    L2.exLtN (&(Fin.last n) + 1)
      (L2.isSeqCodeFormula (&((Fin.last n).castSucc)) (&(Fin.last (n + 1))) ⊓
        L2.allLtN (&(Fin.last (n + 1)))
          (L2.allLtN (&((Fin.last n).castSucc.castSucc))
            (L2.seqAtFormula (&((Fin.last n).castSucc.castSucc.castSucc))
              (&((Fin.last (n + 2)).castSucc)) (&(Fin.last (n + 3))) ⟹ φ')))
  obtain ⟨T, hT⟩ :=
    (M.satisfies_caInstance ψ).mp
      (models_sigma0kCA_iff.mp hCA n s ψ (.of_isSigma00 (by simp [ψ, φ', hφ.substBoundN]))) xs Xs
  have hT_iff : ∀ c : N, c ∈ T ↔ ∃ l : N, L2.IsSeqCode c l ∧
      ∀ i v : N, L2.lt i l → L2.SeqAt c i v → P l i v := fun c => by
    rw [hT c]
    have hφ' : ∀ l i v : N, L2.lt i l →
        (φ'.Realize M (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs c) l) i) v) Xs ↔ P l i v) :=
      fun l i v hi => by
        refine (BoundedFormula.realize_substBoundN σ φ).trans ?_
        have heq : (fun k => FirstOrder.Language.Term.realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs c) l) i) v))
              (σ k)) = Fin.snoc (Fin.snoc (Fin.snoc xs l) i) v := by
          funext k
          refine Fin.lastCases (by simp [σ]) (fun k => Fin.lastCases (by simp [σ])
            (fun k => Fin.lastCases (by simp [σ]) (fun j => by
              simp [σ, Fin.snoc_castAdd (m := 3), Fin.snoc_castAdd (m := 2),
                Fin.snoc_castAdd (m := 1), Fin.snoc_castAdd (m := 0)]) k) k) k
        exact (congrArg (BoundedFormula.Realize φ M Empty.elim · Empty.elim Xs) heq).to_iff.trans
          (hP l i v hi)
    simp only [ψ, BareFormula.Realize, L2.realize_exLtN, L2.realize_allLtN,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨l, -, hl, hentry⟩
      exact ⟨l, hl, fun i v hi hat => (hφ' l i v hi).mp (hentry i hi v (hat.lt_right hB hI0) hat)⟩
    · rintro ⟨l, hl, hentry⟩
      exact ⟨l, hl.lt_add_one hB hI0, hl, fun i hi v _ hat =>
        (hφ' l i v hi).mpr (hentry i v hi hat)⟩
  refine ⟨T, hT_iff, fun c hc => let ⟨l, hl, _⟩ := (hT_iff c).mp hc; ⟨l, hl⟩, fun c d hd hp => ?_⟩
  obtain ⟨l₁, l₂, hc₁, hd₂, h12, hcd⟩ := (L2.isSeqPrefix_def c d).mp hp
  refine (hT_iff c).mpr ⟨l₁, hc₁, fun i v hi hat => ?_⟩
  exact hmono l₁ l₂ i v h12 hi (entry_of_mem_of_isSeqCode hB hI0 (fun t => (hT_iff t).mp)
    hd hd₂ (L2.lt_of_lt_of_le hB hI0 hi h12) ((hcd i v hi).mp hat))

/-- A coded tree whose nodes satisfy an entry predicate `P l i v` is finitely branching whenever
for every length `l` the last-position entries `v` satisfying `P (l + 1) l v` are bounded. -/
theorem IsNatTree.isFinitelyBranchingTree_of_entry_bound (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {T : CodedSet M} (hTtree : T.IsNatTree) {P : N → N → N → Prop}
    (hT : ∀ s ∈ T, ∃ l : N, L2.IsSeqCode s l ∧
      ∀ i v : N, L2.lt i l → L2.SeqAt s i v → P l i v)
    (hbound : ∀ l : N, ∃ b : N, ∀ v : N, P (L2.add l L2.one) l v → L2.lt v b) :
    T.IsFinitelyBranchingTree := by
  refine ⟨hTtree, fun s _ l _ => ?_⟩
  obtain ⟨b, hb⟩ := hbound l
  refine ⟨b, fun j s' hs' hext => ?_⟩
  have hext' := (L2.extendsSeq_def s l j s').mp hext
  exact hb j (entry_of_mem_of_isSeqCode hB hI hT hs' hext'.2.1 (L2.lt_add_one hB l) hext'.2.2.2)

/-- Every coded total sequence `f : N → N` generates a coded tree of its finite initial segments,
which is infinite and finitely branching and has `f` as a coded path. -/
theorem exists_prefixTree_of_isNatSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {f : CodedSet M} (hf : f.IsNatSeq) :
    ∃ T : CodedSet M,
      (∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsSeqCode s l ∧
        ∀ i j : N, L2.lt i l → (L2.SeqAt s i j ↔ L2.pair i j ∈ f)) ∧
      T.IsInfiniteNatTree ∧ T.IsFinitelyBranchingTree ∧ f.IsNatPath T := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨T, hT, htree⟩ := exists_natTree_of_isSigma00 hB hI0 hCA
    (.bdMem (L2.pairTerm (&1) (&2)) 0) (by simp) Fin.elim0 ![f]
    (P := fun _ i j => L2.pair i j ∈ f) (fun _ _ _ _ => by simp [BareFormula.Realize, Fin.snoc])
    (fun _ _ _ _ _ _ h => h)
  have hT_iff : ∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsSeqCode s l ∧
      ∀ i j : N, L2.lt i l → (L2.SeqAt s i j ↔ L2.pair i j ∈ f) := fun s =>
    (hT s).trans <| exists_congr fun l => and_congr_right fun hl =>
      ⟨fun he i j hi => ⟨he i j hi, fun hij => by
          obtain ⟨j', hj', -⟩ := hl.existsUnique_seqAt hB hI0 hi
          rwa [hf.eq_of_mem (he i j' hi hj') hij] at hj'⟩,
        fun h i j hi hat => (h i j hi).mp hat⟩
  have hpath : f.IsNatPath T :=
    ⟨hf, fun k => by
      obtain ⟨s, ⟨hsk, hagree⟩, -⟩ := hf.existsUnique_prefix hB hI k
      exact ⟨s, (hT_iff s).mpr ⟨k, hsk, hagree⟩, hsk, fun i j hi => (hagree i j hi).symm⟩⟩
  have hfin : T.IsFinitelyBranchingTree :=
    htree.isFinitelyBranchingTree_of_entry_bound hB hI0 (fun s => (hT s).mp) fun l => by
      obtain ⟨y, hy, -⟩ := ((isNatSeq_def f).mp hf).2 l
      exact ⟨L2.add y L2.one, fun v hv => (hf.eq_of_mem hv hy) ▸ L2.lt_add_one hB y⟩
  exact ⟨T, hT_iff, hpath.isInfiniteNatTree htree, hfin, hpath⟩

end Witnesses

end TauCeti.SecondOrder.CodedSet
