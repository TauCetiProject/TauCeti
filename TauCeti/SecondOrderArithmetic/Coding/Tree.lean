/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Total
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec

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
* `TauCeti.SecondOrder.CodedSet.IsExtendable`: nodes with extensions of unbounded length,
  the candidates for prefixes of an infinite path.
* `TauCeti.SecondOrder.CodedSet.IsNatPath`: coded total sequences whose finite prefixes all lie
  in a tree.
* `TauCeti.SecondOrder.CodedSet.IsBinaryTree`, `IsInfiniteBinaryTree`, and `IsPath`: binary
  specializations (`2^{<N}`) [S, I.10.1].

## Main results

* `TauCeti.SecondOrder.CodedSet.IsInfiniteNatTree.unbounded` and `not_bounded_lt`: every infinite
  coded tree is unbounded in `N`.
* `TauCeti.SecondOrder.CodedSet.IsBinaryTree.isFinitelyBranchingTree`: every binary tree is
  finitely branching.
* `TauCeti.SecondOrder.CodedSet.IsNatPath.isInfiniteNatTree`, `IsPath.isInfiniteBinaryTree`, and
  `IsNatPath.isPath`: a tree with a coded infinite path is infinite, and every path through a
  binary tree is a binary path.
* `TauCeti.SecondOrder.CodedSet.exists_extendableSet`: arithmetical comprehension codes
  the extendable nodes of any coded set.
* `TauCeti.SecondOrder.CodedSet.exists_branch_of_closed`: in `RCA₀`, primitive recursion follows
  a coded choice of successors that preserves a family containing the root.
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
This is the internal analogue of `TauCeti.SecondOrderArithmetic.IsExtendable` for lists.
Using unbounded lengths lets us split at a binary fork without first coding truncations. -/
def IsExtendable (T : CodedSet M) (s : N) : Prop :=
  ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l

theorem isExtendable_iff (T : CodedSet M) (s : N) :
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

/-- In a binary tree at least one of the two children of an extendable node is extendable.
The two children are supplied as sequence codes, without assuming either lies in the tree. -/
theorem IsBinaryTree.isExtendable_or (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hT : T.IsBinaryTree) {s n u v : N} (hs : T.IsExtendable s)
    (hu : L2.ExtendsSeq s n L2.zero u) (hv : L2.ExtendsSeq s n L2.one v) :
    T.IsExtendable u ∨ T.IsExtendable v := by
  by_contra! h
  obtain ⟨a, ha⟩ := not_forall.mp ((isExtendable_iff T u).not.mp h.1)
  obtain ⟨b, hb⟩ := not_forall.mp ((isExtendable_iff T v).not.mp h.2)
  -- Take a single extension past the fork and meeting both proposed height bounds.
  obtain ⟨t, ht, hp, m, htm, hm⟩ := hs (L2.add (L2.add n L2.one) (L2.add a b))
  have hnm := (L2.add_one_le_iff hB hI).mp (L2.le_trans hB hI (L2.le_add_right hB hI _ _) hm)
  have hab := L2.le_trans hB hI (L2.le_add_left hB hI _ _) hm
  obtain ⟨l, hl⟩ := hT.exists_isBinarySeqCode ht
  obtain rfl := hl.isSeqCode.unique_length hB hI htm
  obtain ⟨j, hj, -⟩ := htm.existsUnique_seqAt hB hI hnm
  rcases ((L2.isBinarySeqCode_def _ _).mp hl).2 n j hnm hj with rfl | rfl
  · exact ha ⟨t, ht, hu.isSeqPrefix_of_seqAt hB hI hp hj, _, htm,
      L2.le_trans hB hI (L2.le_add_right hB hI a b) hab⟩
  · exact hb ⟨t, ht, hv.isSeqPrefix_of_seqAt hB hI hp hj, _, htm,
      L2.le_trans hB hI (L2.le_add_left hB hI a b) hab⟩

/-- Arithmetical comprehension codes the extendable nodes of `T`, even without a tree hypothesis. -/
theorem exists_extendableSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (T : CodedSet M) :
    ∃ E : CodedSet M, ∀ s : N, s ∈ E ↔ T.IsExtendable s := by
  let φ : BareFormula L2 1 1 :=
    ∀ⁿ ∃ⁿ (.bdMem (&2) 0 ⊓ L2.isSeqPrefixFormula (&0) (&2) ⊓
      ∃ⁿ (L2.isSeqCodeFormula (&2) (&3) ⊓ L2.leFormula (&1) (&3)))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨E, hE⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![T]
  refine ⟨E, fun s => (hE s).trans ?_⟩
  simp [φ, isExtendable_iff, L2.realize_isSeqPrefixFormula hB hI,
    L2.realize_isSeqCodeFormula hB hI, Fin.snoc, and_assoc]

end Extendable

section Branch

variable {N : Type w} [L2.Structure N] {M : Model N}

open Classical in
/-- The direction chosen at a node, with `L` recording where to go left. -/
private noncomputable def branchBit (L : CodedSet M) (s : N) : N :=
  if s ∈ L then L2.zero else L2.one

/-- Follow a coded choice of directions by primitive recursion. The step function returns
zero on inputs that do not encode a sequence of the given length. -/
private theorem exists_branchPrefixes (hR : M ⊨ RCA0) (L : CodedSet M) :
    ∃ p : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hR)) p ∧
      p L2.zero = L2.zero ∧ ∀ n, L2.IsSeqCode (p n) n →
        L2.ExtendsSeq (p n) n (branchBit L (p n)) (p (L2.add n L2.one)) := by
  have hB := (models_RCA0_iff.mp hR).1
  have hI := (models_RCA0_iff.mp hR).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hR
  have step : ∀ s n : N, ∃ g : N,
      (L2.IsSeqCode s n → L2.ExtendsSeq s n (branchBit L s) g) ∧
      (¬ L2.IsSeqCode s n → g = L2.zero) := by
    intro s n
    by_cases hs : L2.IsSeqCode s n
    · obtain ⟨t, ht, -⟩ := L2.existsUnique_extendsSeq hB hI hs (branchBit L s)
      exact ⟨t, fun _ => ht, fun h => absurd hs h⟩
    · exact ⟨L2.zero, fun h => absurd h hs, fun _ => rfl⟩
  choose g hg using step
  let φ : BareFormula L2 3 1 :=
    (L2.isSeqCodeFormula (&0) (&1) ⟹
      ((.bdMem (&0) 0 ⟹ L2.extendsSeqFormula (&0) (&1) 0 (&2)) ⊓
        (∼(.bdMem (&0) 0) ⟹ L2.extendsSeqFormula (&0) (&1) 1 (&2)))) ⊓
    (∼(L2.isSeqCodeFormula (&0) (&1)) ⟹ (&2 =' 0))
  have hstep : M.IsCodedFun2 (codedUniv hCA) (codedUniv hCA) g := by
    refine Model.isCodedFun2_of_sigma00_graph hB hI0 hCA φ (by simp [φ]) Fin.elim0 ![L] ?_
    intro s _ n _ t
    by_cases hs : L2.IsSeqCode s n
    · have hiff : L2.ExtendsSeq s n (branchBit L s) t ↔ t = g s n :=
        ⟨fun h => h.unique hB hI0 ((hg s n).1 hs), fun h => h ▸ (hg s n).1 hs⟩
      rw [← hiff]
      by_cases h : s ∈ L <;>
        simp [φ, Fin.snoc, L2.realize_isSeqCodeFormula hB hI0,
          L2.realize_extendsSeqFormula hB hI0, hs, branchBit, h]
    · rw [(hg s n).2 hs]
      simp [φ, Fin.snoc, L2.realize_isSeqCodeFormula hB hI0, hs]
  obtain ⟨p, hp, h0, hrec⟩ :=
    exists_primrec_unary hR _ (mem_codedUniv hCA) L2.zero g hstep
  exact ⟨p, hp, h0, fun n hn => (hrec n).symm ▸ (hg (p n) n).1 hn⟩

/-- For a fixed coordinate and value, agreement is a `Σ⁰₁` invariant. The sole unbounded
witness is the current node, read from the graph of the recursion. -/
private theorem branchPrefix_spec (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {E P f : CodedSet M} {p : N → N}
    (hP : ∀ n s, L2.pair n s ∈ P ↔ s = p n)
    (h0 : p L2.zero ∈ E) (hz : L2.IsSeqCode (p L2.zero) L2.zero)
    (hs : ∀ n, p n ∈ E → L2.IsSeqCode (p n) n →
      p (L2.add n L2.one) ∈ E ∧
        ∃ k, (∀ j, L2.pair n j ∈ f ↔ j = k) ∧ L2.ExtendsSeq (p n) n k (p (L2.add n L2.one)))
    (i j : N) :
    ∀ n, p n ∈ E ∧ L2.IsSeqCode (p n) n ∧
      (L2.lt i n → (L2.pair i j ∈ f ↔ L2.SeqAt (p n) i j)) := by
  have hI0 := hI.mono (sigma0kInd_mono (k := 0) zero_le_one)
  let φ : BareFormula L2 3 3 :=
    ∃ⁿ (.bdMem (L2.pairTerm (&2) (&3)) 0 ⊓ (.bdMem (&3) 1 ⊓
      (L2.isSeqCodeFormula (&3) (&2) ⊓ (L2.ltFormula (&0) (&2) ⟹
        (.bdMem (L2.pairTerm (&0) (&1)) 2 ⇔ L2.seqAtFormula (&3) (&0) (&1))))))
  refine induction_of_models_sigma0kInd hI φ (.exN (.of_isSigma00 (by simp)))
    ![i, j] ![P, E, f] ?_ ⟨h0, hz, fun hi => absurd hi (L2.not_lt_zero hB i)⟩ ?_
  · intro n
    simp [φ, hP, L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0]
  · rintro n ⟨hn, hlen, ih⟩
    obtain ⟨ht, k, hk, he⟩ := hs n hn hlen
    obtain ⟨_, hlen', ha, hat⟩ := (L2.extendsSeq_def _ _ _ _).mp he
    refine ⟨ht, hlen', fun hi => ?_⟩
    rcases (L2.le_def _ _).mp ((L2.lt_add_one_iff hB).mp hi) with hlt | rfl
    · exact (ih hlt).trans (ha i j hlt)
    · rw [hk]
      exact ⟨fun h => h.symm ▸ hat, fun h => hlen'.eq_of_seqAt hB hI0 h hat⟩

open Classical in
/-- A coded choice of children that preserves `E` gives a coded branch through `E`.
At each prefix the branch goes left exactly when that prefix belongs to `L`. -/
theorem exists_branch_of_closed (hR : M ⊨ RCA0) {E L : CodedSet M}
    (h0 : L2.zero ∈ E)
    (hclosed : ∀ s ∈ E, ∀ n t, L2.ExtendsSeq s n (if s ∈ L then L2.zero else L2.one) t → t ∈ E) :
    ∃ f : CodedSet M, f.IsPath E ∧ ∀ n s, L2.IsSeqCode s n →
      (∀ i j, L2.lt i n → (L2.pair i j ∈ f ↔ L2.SeqAt s i j)) →
      (L2.pair n L2.zero ∈ f ↔ s ∈ L) := by
  have hB := (models_RCA0_iff.mp hR).1
  have hI := (models_RCA0_iff.mp hR).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hR
  obtain ⟨p, hp, hz, hs⟩ := exists_branchPrefixes hR L
  have hb : M.IsCodedFun (codedUniv hCA) (branchBit L) := by
    let φ : BareFormula L2 2 1 :=
      (.bdMem (&0) 0 ⟹ (&1 =' 0)) ⊓ (∼(.bdMem (&0) 0) ⟹ (&1 =' 1))
    refine Model.isCodedFun_of_sigma00_graph hB hI0 hCA φ (by simp [φ]) Fin.elim0 ![L] ?_
    intro s _ j
    by_cases h : s ∈ L <;> simp [φ, Fin.snoc, branchBit, h]
  have hf := hp.comp hB hI0 (models_RCA0_iff.mp hR).2.2 hb (fun _ _ => mem_codedUniv hCA _)
  have hpair : ∀ i j, L2.pair i j ∈ hf.graph ↔ j = branchBit L (p i) :=
    fun i _ => hf.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA i)
  have spec := branchPrefix_spec (p := p) (P := hp.graph) (f := hf.graph) (E := E) hB hI
    (fun n _ => hp.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA n))
    (hz.symm ▸ h0) (hz.symm ▸ L2.isSeqCode_zero_zero hB)
    (fun n hn hlen => ⟨hclosed _ hn n _ (hs n hlen), _, hpair n, hs n hlen⟩)
  refine ⟨hf.graph, ⟨(isNatPath_iff_pair_and_prefixes hB hI0).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := hf.mem_graph.mp hx
    exact ⟨i, _, hi⟩
  · intro n
    obtain ⟨hn, hlen, _⟩ := spec L2.zero L2.zero n
    exact ⟨p n, hn, hlen, fun i j => (spec i j n).2.2⟩
  · intro i j hij
    rw [(hpair i j).mp hij]
    by_cases h : p i ∈ L <;> simp [branchBit, h]
  · intro n s hn ha
    have heq : s = p n := hn.ext hB hI0 (spec L2.zero L2.zero n).2.1 fun i j hi =>
      (ha i j hi).symm.trans ((spec i j n).2.2 hi)
    rw [heq, hpair]
    by_cases h : p n ∈ L <;> simp [branchBit, h, (L2.one_ne_zero hB).symm]

end Branch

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

end Witnesses

end TauCeti.SecondOrder.CodedSet
