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
implies unboundedness of node codes in `N` (`IsInfiniteNatTree.unbounded`), though unboundedness
alone does not imply infiniteness for general coded trees.

## Main definitions

* `TauCeti.SecondOrder.CodedSet.IsNatTree`: coded trees `T ⊆ Seq`, downward closed under
  `L2.IsSeqPrefix`.
* `TauCeti.SecondOrder.CodedSet.IsInfiniteNatTree`: coded trees containing a sequence of every
  length `k : N`.
* `TauCeti.SecondOrder.CodedSet.IsFinitelyBranchingTree`: coded trees whose nodes have bounded
  immediate child labels.
* `TauCeti.SecondOrder.CodedSet.IsNatPath`: coded total sequences whose finite prefixes all lie
  in a tree.
* `TauCeti.SecondOrder.CodedSet.IsBinaryTree`, `IsInfiniteBinaryTree`, and `IsPath`: binary
  specializations (`2^{<N}`) [S, I.10.1].
* `TauCeti.SecondOrder.CodedSet.IsExtendible`: nodes of a coded set admitting extensions of
  arbitrarily large length [S, I.10.2].

## Main results

* `TauCeti.SecondOrder.CodedSet.IsInfiniteNatTree.unbounded` and `not_bounded_lt`: every infinite
  coded tree is unbounded in `N`.
* `TauCeti.SecondOrder.CodedSet.IsBinaryTree.isFinitelyBranchingTree`: every binary tree is
  finitely branching.
* `TauCeti.SecondOrder.CodedSet.IsNatPath.isInfiniteNatTree`, `IsPath.isInfiniteBinaryTree`, and
  `IsNatPath.isPath`: a tree with a coded infinite path is infinite, and every path through a
  binary tree is a binary path.
* `TauCeti.SecondOrder.CodedSet.IsInfiniteNatTree.isExtendible_zero`,
  `IsNatTree.not_isExtendible_iff`, `IsBinaryTree.exists_isExtendible_child`, and
  `exists_isExtendible`: basic properties and `Σ⁰₂` comprehension for extendible nodes.
* `TauCeti.SecondOrder.CodedSet.IsNatSeq.exists_isNatPath`: extracting a coded infinite path from
  a coded sequence of coherent prefix codes in `T`.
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

/-- `s` belongs to `T` and has extensions in `T` of arbitrarily large length [S, I.10.2]. -/
def IsExtendible (T : CodedSet M) (s : N) : Prop :=
  s ∈ T ∧ ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.le k l ∧ L2.IsSeqCode t l

theorem isExtendible_def (T : CodedSet M) (s : N) :
    T.IsExtendible s ↔
      s ∈ T ∧ ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.le k l ∧ L2.IsSeqCode t l :=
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
theorem IsInfiniteNatTree.unbounded (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsInfiniteNatTree) (a : N) : ∃ s ∈ T, L2.lt a s := by
  obtain ⟨s, hs, hsl⟩ := hT.2 (L2.add a L2.one)
  exact ⟨s, hs, (L2.add_one_le_iff hB hI).mp (hsl.le_self hB hI)⟩

/-- No infinite coded tree is bounded above under `L2.lt`. -/
theorem IsInfiniteNatTree.not_bounded_lt (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsInfiniteNatTree) : ¬ Set.Bounded L2.lt (T : Set N) := by
  rintro ⟨a, ha⟩
  obtain ⟨s, hs, hlt⟩ := hT.unbounded hB hI a
  exact L2.lt_asymm hB hI hlt (ha s hs)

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

/-- Every extendible node belongs to the tree. -/
theorem IsExtendible.mem {T : CodedSet M} {s : N} (h : T.IsExtendible s) : s ∈ T :=
  h.1

/-- The empty sequence `0` is extendible in every infinite coded tree. -/
theorem IsInfiniteNatTree.isExtendible_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsInfiniteNatTree) : T.IsExtendible L2.zero :=
  ⟨hT.zero_mem hB, fun k => by
    obtain ⟨t, ht, htk⟩ := hT.exists_mem_isSeqCode k
    exact ⟨t, ht, L2.isSeqPrefix_zero_of_isSeqCode hB hI htk, k, L2.le_refl k, htk⟩⟩

/-- In a coded tree, a node fails to be extendible iff all its extensions in `T` have length
bounded below some `k`. -/
theorem IsNatTree.not_isExtendible_iff {T : CodedSet M} (hT : T.IsNatTree) {u : N} :
    ¬ T.IsExtendible u ↔
      ∃ k : N, ∀ t ∈ T, L2.IsSeqPrefix u t → ∀ m : N, L2.le k m → ¬ L2.IsSeqCode t m := by
  refine ⟨fun hu => ?_, fun ⟨k, hk⟩ ⟨_, hall⟩ => ?_⟩
  · by_cases hmem : u ∈ T
    · have h : ¬ ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix u t ∧ ∃ m : N, L2.le k m ∧ L2.IsSeqCode t m :=
        fun hall => hu ⟨hmem, hall⟩
      push Not at h
      exact h
    · exact ⟨L2.zero, fun t ht hp _ _ _ => hmem (hT.mem_of_isSeqPrefix ht hp)⟩
  · obtain ⟨t, ht, hp, m, hkm, htm⟩ := hall k
    exact hk t ht hp m hkm htm

/-- Every extendible node of a coded binary tree has an extendible binary child [S, I.10.2]. -/
theorem IsBinaryTree.exists_isExtendible_child (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {T : CodedSet M} (hT : T.IsBinaryTree) {s l : N}
    (hs : T.IsExtendible s) (hsl : L2.IsSeqCode s l) :
    ∃ b s' : N, (b = L2.zero ∨ b = L2.one) ∧ L2.ExtendsSeq s l b s' ∧ T.IsExtendible s' := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨hTcode, -⟩ := (isBinaryTree_def T).mp hT
  obtain ⟨s₀, h0, -⟩ := L2.existsUnique_extendsSeq hB hI hsl L2.zero
  obtain ⟨s₁, h1, -⟩ := L2.existsUnique_extendsSeq hB hI hsl L2.one
  by_contra hnone
  have hne0 : ¬ T.IsExtendible s₀ := fun h => hnone ⟨L2.zero, s₀, .inl rfl, h0, h⟩
  have hne1 : ¬ T.IsExtendible s₁ := fun h => hnone ⟨L2.one, s₁, .inr rfl, h1, h⟩
  obtain ⟨k₀, hk₀⟩ := hT.isNatTree.not_isExtendible_iff.mp hne0
  obtain ⟨k₁, hk₁⟩ := hT.isNatTree.not_isExtendible_iff.mp hne1
  let k := L2.add (L2.add k₀ k₁) (L2.add l L2.one)
  obtain ⟨t, ht, hst, m, hkm, htm⟩ := hs.2 k
  have hl1m : L2.le (L2.add l L2.one) m :=
    L2.le_trans hB hI0 (L2.le_add_left hB hI0 (L2.add k₀ k₁) (L2.add l L2.one)) hkm
  have hlm : L2.lt l m := (L2.add_one_le_iff hB hI0).mp hl1m
  obtain ⟨j, hj, -⟩ := htm.existsUnique_seqAt hB hI0 hlm
  obtain ⟨mt, hmt⟩ := hTcode t ht
  obtain rfl := hmt.isSeqCode.unique_length hB hI0 htm
  have hjbin : j = L2.zero ∨ j = L2.one := ((L2.isBinarySeqCode_def t mt).mp hmt).2 l j hlm hj
  obtain ⟨u, ⟨hu, hut⟩, -⟩ := L2.existsUnique_prefix_of_isSeqCode hB hI htm hl1m
  have hsu : L2.ExtendsSeq s l j u := (L2.extendsSeq_def s l j u).mpr
    ⟨hsl, hu, fun i y hi =>
      (((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 hsl htm).mp hst).2 i y hi).trans
        (((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 hu htm).mp hut).2 i y
          (L2.lt_trans hB hI0 hi (L2.lt_add_one hB l))).symm,
     (((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 hu htm).mp hut).2 l j (L2.lt_add_one hB l)).mpr hj⟩
  have hk01 : L2.le (L2.add k₀ k₁) mt :=
    L2.le_trans hB hI0 (L2.le_add_right hB hI0 (L2.add k₀ k₁) (L2.add l L2.one)) hkm
  rcases hjbin with rfl | rfl
  · have hEq := hsu.unique hB hI0 h0
    exact hk₀ t ht (hEq ▸ hut) mt
      (L2.le_trans hB hI0 (L2.le_add_right hB hI0 k₀ k₁) hk01) htm
  · have hEq := hsu.unique hB hI0 h1
    exact hk₁ t ht (hEq ▸ hut) mt
      (L2.le_trans hB hI0 (L2.le_add_left hB hI0 k₀ k₁) hk01) htm

end Properties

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

/-- Build the coded set of all finite initial segments of a coded total sequence `f`. -/
private theorem exists_prefixTreeSet (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {f : CodedSet M} (hf : f.IsNatSeq) :
    ∃ T : CodedSet M, ∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsSeqCode s l ∧
      ∀ i j : N, L2.lt i l → (L2.SeqAt s i j ↔ L2.pair i j ∈ f) := by
  let φ : BareFormula L2 1 1 :=
    L2.exLtN (&0 + 1)
      (L2.isSeqCodeFormula (&0) (&1) ⊓
        L2.allLtN (&1) (L2.allLtN (&0)
          (L2.seqAtFormula (&0) (&2) (&3) ⇔ .bdMem (L2.pairTerm (&2) (&3)) 0)))
  obtain ⟨T, hT⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 1 φ (.of_isSigma00 (by simp [φ])))
      Fin.elim0 ![f]
  refine ⟨T, fun s => ?_⟩
  have hreal : φ.Realize M (Fin.snoc Fin.elim0 s) ![f] ↔ ∃ l : N, L2.lt l (L2.add s L2.one) ∧
      L2.IsSeqCode s l ∧ ∀ i : N, L2.lt i l → ∀ j : N, L2.lt j s →
        (L2.SeqAt s i j ↔ L2.pair i j ∈ f) := by
    simp [φ, L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0, Fin.snoc]
  rw [hT s, hreal]
  refine ⟨?_, fun ⟨l, hl, hagree⟩ => ⟨l, hl.lt_add_one hB hI0, hl, fun i hi j _ => hagree i j hi⟩⟩
  rintro ⟨l, -, hl, hagree⟩
  refine ⟨l, hl, fun i j hi => ⟨fun hat => (hagree i hi j (hat.lt_right hB hI0)).mp hat,
    fun hij => ?_⟩⟩
  obtain ⟨j', hj', -⟩ := hl.existsUnique_seqAt hB hI0 hi
  have hj_eq := hf.eq_of_mem ((hagree i hi j' (hj'.lt_right hB hI0)).mp hj') hij
  rwa [hj_eq] at hj'

/-- Every coded total sequence `f : N → N` generates a coded tree of its finite initial segments,
which is infinite and finitely branching and has `f` as a coded path. -/
theorem exists_prefixTree_of_isNatSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {f : CodedSet M} (hf : f.IsNatSeq) :
    ∃ T : CodedSet M,
      (∀ s : N, s ∈ T ↔ ∃ l : N, L2.IsSeqCode s l ∧
        ∀ i j : N, L2.lt i l → (L2.SeqAt s i j ↔ L2.pair i j ∈ f)) ∧
      T.IsInfiniteNatTree ∧ T.IsFinitelyBranchingTree ∧ f.IsNatPath T := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨T, hT_iff⟩ := exists_prefixTreeSet hB hI0 hCA hf
  have htree : T.IsNatTree :=
    ⟨fun s hs => by obtain ⟨l, hl, -⟩ := (hT_iff s).mp hs; exact ⟨l, hl⟩,
      fun s t ht hp => by
        obtain ⟨l₂, hl₂, hagree₂⟩ := (hT_iff t).mp ht
        obtain ⟨l₁, l₂', hs₁, ht₂, h12, hst⟩ := (L2.isSeqPrefix_def s t).mp hp
        obtain rfl := ht₂.unique_length hB hI0 hl₂
        exact (hT_iff s).mpr ⟨l₁, hs₁, fun i j hi =>
          (hst i j hi).trans (hagree₂ i j (L2.lt_of_lt_of_le hB hI0 hi h12))⟩⟩
  have hpath : f.IsNatPath T :=
    ⟨hf, fun k => by
      obtain ⟨s, ⟨hsk, hagree⟩, -⟩ := hf.existsUnique_prefix hB hI k
      exact ⟨s, (hT_iff s).mpr ⟨k, hsk, hagree⟩, hsk, fun i j hi => (hagree i j hi).symm⟩⟩
  have hfin : T.IsFinitelyBranchingTree :=
    ⟨htree, fun s _ l _ => by
      obtain ⟨y, hy, -⟩ := ((isNatSeq_def f).mp hf).2 l
      refine ⟨L2.add y L2.one, fun j s' hs' hext => ?_⟩
      obtain ⟨l', hl', hagree'⟩ := (hT_iff s').mp hs'
      have hext' := (L2.extendsSeq_def s l j s').mp hext
      obtain rfl := hl'.unique_length hB hI0 hext'.2.1
      have hjy := hf.eq_of_mem ((hagree' l j (L2.lt_add_one hB l)).mp hext'.2.2.2) hy
      exact hjy ▸ L2.lt_add_one hB y⟩
  exact ⟨T, hT_iff, hpath.isInfiniteNatTree htree, hfin, hpath⟩

/-- `Σ⁰₂` formula expressing the negation of the extension quantifier in `IsExtendible`. -/
private def notExtendibleBodyFormula : BareFormula L2 1 1 :=
  ∃ⁿ (∀ⁿ (∼(.bdMem (&(Fin.last 2)) 0 ⊓
    L2.isSeqPrefixFormula (&(Fin.last 0).castSucc.castSucc) (&(Fin.last 2)) ⊓
    L2.exLtN (&(Fin.last 2) + 1)
      (L2.leFormula (&(Fin.last 1).castSucc.castSucc) (&(Fin.last 3)) ⊓
        L2.isSeqCodeFormula (&(Fin.last 2).castSucc) (&(Fin.last 3))))))

/-- The coded set of extendible nodes of `T` exists in any model of `basicAxioms`, `Σ⁰₀`
induction, and `Σ⁰₂` comprehension [S, I.10.2]. -/
theorem exists_isExtendible (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 2) (T : CodedSet M) :
    ∃ E : CodedSet M, ∀ s : N, s ∈ E ↔ T.IsExtendible s := by
  have hφ : notExtendibleBodyFormula.IsSigma0 2 :=
    .exN (.lift (.allN (.lift (.sigma00 (by simp)))))
  obtain ⟨B, hBmem⟩ :=
    (M.satisfies_caInstance notExtendibleBodyFormula).mp
      (models_sigma0kCA_iff.mp hCA 0 1 notExtendibleBodyFormula hφ) Fin.elim0 ![T]
  have hCA0 : M ⊨ sigma0kCA 0 := hCA.mono (sigma0kCA_mono (Nat.zero_le 2))
  obtain ⟨Bc, hBc⟩ := exists_compl_codedSet hCA0 B
  obtain ⟨E, hE⟩ := exists_inter_codedSet hCA0 T Bc
  refine ⟨E, fun s => ?_⟩
  rw [hE s, hBc s, hBmem s, isExtendible_def]
  simp only [notExtendibleBodyFormula, BareFormula.Realize, BoundedFormula.realize_exN,
    BoundedFormula.realize_allN, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdMem, L2.realize_isSeqPrefixFormula hB hI, L2.realize_exLtN,
    L2.realize_leFormula, L2.realize_isSeqCodeFormula hB hI, L2.realize_add, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, and_assoc]
  refine and_congr_right fun _ => ?_
  push Not
  exact forall_congr' fun k => exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun ⟨l, _, hkl, htl⟩ => ⟨l, hkl, htl⟩,
       fun ⟨l, hkl, htl⟩ => ⟨l, htl.lt_add_one hB hI, hkl, htl⟩⟩

/-- `Σ⁰₁` formula extracting `{(i, j) | ∃ s, (i + 1, s) ∈ g ∧ SeqAt s i j}` from `g`. -/
private def pathOfPrefixesSigmaFormula : BareFormula L2 1 1 :=
  ∃ⁿ (L2.exPairFormula (&(Fin.last 0).castSucc)
    (.bdMem (L2.pairTerm (&(Fin.last 2).castSucc + 1) (&(Fin.last 1).castSucc.castSucc)) 0 ⊓
      L2.seqAtFormula (&(Fin.last 1).castSucc.castSucc) (&(Fin.last 2).castSucc)
        (&(Fin.last 3))))

/-- `Π⁰₁` formula equivalent to `pathOfPrefixesSigmaFormula` when `g` is a total sequence. -/
private def pathOfPrefixesPiFormula : BareFormula L2 1 1 :=
  ∀ⁿ (L2.exPairFormula (&(Fin.last 0).castSucc)
    (.bdMem (L2.pairTerm (&(Fin.last 2).castSucc + 1) (&(Fin.last 1).castSucc.castSucc)) 0 ⟹
      L2.seqAtFormula (&(Fin.last 1).castSucc.castSucc) (&(Fin.last 2).castSucc)
        (&(Fin.last 3))))

private theorem realize_pathOfPrefixes_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {g : CodedSet M} (hg : g.IsNatSeq) (p : N) :
    (pathOfPrefixesSigmaFormula.Realize M (Fin.snoc Fin.elim0 p) ![g] ↔
        ∃ i j s : N, p = L2.pair i j ∧ L2.pair (L2.add i L2.one) s ∈ g ∧ L2.SeqAt s i j) ∧
      (pathOfPrefixesPiFormula.Realize M (Fin.snoc Fin.elim0 p) ![g] ↔
        ∃ i j s : N, p = L2.pair i j ∧ L2.pair (L2.add i L2.one) s ∈ g ∧ L2.SeqAt s i j) := by
  have hS : pathOfPrefixesSigmaFormula.Realize M (Fin.snoc Fin.elim0 p) ![g] ↔
      ∃ i j s : N, p = L2.pair i j ∧ L2.pair (L2.add i L2.one) s ∈ g ∧ L2.SeqAt s i j := by
    simp only [pathOfPrefixesSigmaFormula, BareFormula.Realize, BoundedFormula.realize_exN,
      L2.realize_exPairFormula hB hI, BoundedFormula.realize_inf, BoundedFormula.realize_bdMem,
      L2.realize_seqAtFormula hB hI, L2.realize_pairTerm, L2.realize_add, L2.realize_one,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
    exact ⟨fun ⟨s, i, j, hp, hgs, hat⟩ => ⟨i, j, s, hp, hgs, hat⟩,
      fun ⟨i, j, s, hp, hgs, hat⟩ => ⟨s, i, j, hp, hgs, hat⟩⟩
  refine ⟨hS, ?_⟩
  simp only [pathOfPrefixesPiFormula, BareFormula.Realize, BoundedFormula.realize_allN,
    L2.realize_exPairFormula hB hI, BoundedFormula.realize_imp, BoundedFormula.realize_bdMem,
    L2.realize_seqAtFormula hB hI, L2.realize_pairTerm, L2.realize_add, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
  constructor
  · intro h
    obtain ⟨i, j, hp, -⟩ := h L2.zero
    obtain ⟨s₀, hgs₀, -⟩ := ((isNatSeq_def g).mp hg).2 (L2.add i L2.one)
    obtain ⟨i', j', hp', himp⟩ := h s₀
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp (hp.symm.trans hp')
    exact ⟨i, j, s₀, hp, hgs₀, himp hgs₀⟩
  · rintro ⟨i, j, s, rfl, hgs, hat⟩ s'
    refine ⟨i, j, rfl, fun hgs' => ?_⟩
    exact hg.eq_of_mem hgs' hgs ▸ hat

/-- A coded total sequence `g` of coherent finite prefix codes inside `T` determines a coded
infinite path through `T` in any model of `basicAxioms`, `Σ⁰₀` induction, and `Δ⁰₁`
comprehension. -/
theorem IsNatSeq.exists_isNatPath (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ delta01CA) {T g : CodedSet M} (hg : g.IsNatSeq)
    (hmem : ∀ k s : N, L2.pair k s ∈ g → s ∈ T ∧ L2.IsSeqCode s k)
    (hagree : ∀ k s i s' j : N, L2.lt i k → L2.pair k s ∈ g →
      L2.pair (L2.add i L2.one) s' ∈ g → (L2.SeqAt s' i j ↔ L2.SeqAt s i j)) :
    ∃ f : CodedSet M, f.IsNatPath T ∧
      ∀ i s j : N, L2.pair (L2.add i L2.one) s ∈ g → (L2.pair i j ∈ f ↔ L2.SeqAt s i j) := by
  have hSigma : pathOfPrefixesSigmaFormula.IsSigma0 1 :=
    .exN (.lift (.sigma00 (by simp)))
  have hPi : pathOfPrefixesPiFormula.IsPi0 1 :=
    .allN (.lift (.sigma00 (by simp)))
  have hreal := realize_pathOfPrefixes_iff hB hI hg
  obtain ⟨f, hf⟩ := (M.satisfies_deltaCAInstance pathOfPrefixesSigmaFormula
    pathOfPrefixesPiFormula).mp (models_delta0kCA_iff.mp hCA 0 1 _ _ hSigma hPi) Fin.elim0 ![g]
    (fun p => (hreal p).1.trans (hreal p).2.symm)
  have hf_mem : ∀ p : N, p ∈ f ↔
      ∃ i j s : N, p = L2.pair i j ∧ L2.pair (L2.add i L2.one) s ∈ g ∧ L2.SeqAt s i j :=
    fun p => (hf p).trans (hreal p).1
  have hf_pair : ∀ i s j : N, L2.pair (L2.add i L2.one) s ∈ g →
      (L2.pair i j ∈ f ↔ L2.SeqAt s i j) := fun i s j hgs => by
    rw [hf_mem]
    refine ⟨?_, fun hat => ⟨i, j, s, rfl, hgs, hat⟩⟩
    rintro ⟨i', j', s', hp, hgs', hat'⟩
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp
    exact hg.eq_of_mem hgs' hgs ▸ hat'
  refine ⟨f, (isNatPath_def f T).mpr ⟨(isNatSeq_def f).mpr ⟨fun p hp => ?_, fun i => ?_⟩,
    fun k => ?_⟩, hf_pair⟩
  · obtain ⟨i, j, -, hpEq, -, -⟩ := (hf_mem p).mp hp
    exact ⟨i, j, hpEq⟩
  · obtain ⟨s, hgs, -⟩ := ((isNatSeq_def g).mp hg).2 (L2.add i L2.one)
    exact (existsUnique_congr fun j => (hf_pair i s j hgs).symm).mp
      ((hmem _ s hgs).2.existsUnique_seqAt hB hI (L2.lt_add_one hB i))
  · obtain ⟨s, hgs, -⟩ := ((isNatSeq_def g).mp hg).2 k
    obtain ⟨hsT, hcode⟩ := hmem k s hgs
    refine ⟨s, hsT, hcode, fun i j hi => ?_⟩
    obtain ⟨s', hgs', -⟩ := ((isNatSeq_def g).mp hg).2 (L2.add i L2.one)
    exact (hf_pair i s' j hgs').trans (hagree k s i s' j hi hgs hgs')

end Witnesses

end TauCeti.SecondOrder.CodedSet
