/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.Computability.SingleOracle.Characteristic
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Data.List.Sections
import TauCeti.Data.PFun.Basic
import TauCeti.Order.KonigLemma

/-!
# Trees, König's lemma, and Kleene's basis theorem for `ω`-models

This file develops external trees of finite sequences on an arbitrary type `α` as subsets of
`List α` belonging to Mathlib's `Descriptive.tree α`, together with finite branching, infinite
paths (via `Descriptive.Tree.initialSegment`), `Encodable`-based encodings as subsets of `ℕ`,
König's lemma for finitely branching trees, and the relativized Kleene basis theorem for binary
trees.

For a binary tree `T : Set (List Bool)`, a node `σ` is **extendable** if it has extensions in `T`
of every length. The greedy sequence `leftmostPath T` (with finite prefixes `leftmostPrefix T n`)
chooses `false` whenever extending by `false` remains extendable, and `true` otherwise; when `T`
is infinite, it is the leftmost infinite path through `T`. When `T` is `X`-computable (meaning
`encodeTree T` is Turing reducible to `X`), extendability is `Π⁰₁(X)` and therefore decidable in
the Turing jump `X'`, so `leftmostPath T` is computable in `X'`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsTree`, `IsInfiniteTree`, `IsFinitelyBranching`, `IsPath`,
  `encodeTree`: trees of finite sequences, infinite and finitely branching trees, infinite paths,
  and encodings as subsets of `ℕ`.
* `TauCeti.SecondOrderArithmetic.IsBinaryTree`, `IsInfiniteBinaryTree`, `IsNatPath`,
  `encodeNatTree`: specializations to `Bool` and `ℕ`.
* `TauCeti.SecondOrderArithmetic.pathSet`: the subset `{n | f n = true}` coding a binary sequence
  `f : ℕ → Bool`.
* `TauCeti.SecondOrderArithmetic.encodeNatPath`: the graph `{⟨n, f n⟩ | n : ℕ}` coding a sequence
  `f : ℕ → ℕ`.
* `TauCeti.SecondOrderArithmetic.IsExtendable`, `leftmostPrefix`, `leftmostPath`: extendable nodes
  of a tree, and the greedy binary sequence and its finite prefixes (giving the leftmost infinite
  path when the binary tree is infinite).

## Main results

* `TauCeti.SecondOrderArithmetic.turingReducible_pathSet_iff_computableIn`,
  `TauCeti.SecondOrderArithmetic.turingReducible_encodeNatPath_iff_computableIn`: `pathSet f`
  (respectively `encodeNatPath f`) is Turing reducible to `P` iff `f` is computable in `P`.
* `TauCeti.SecondOrderArithmetic.turingReducible_encodeTree_iff`: the encoding of a tree is
  computable in `X` iff membership in the tree is decidable relative to `X`.
* `TauCeti.SecondOrderArithmetic.evenBits_initialSegment`: even-index projection of an initial
  segment.
* `TauCeti.SecondOrderArithmetic.extendsBits_pathSet_initialSegment`,
  `TauCeti.SecondOrderArithmetic.isPath_setOf_extendsBits_iff`,
  `TauCeti.SecondOrderArithmetic.isInfiniteBinaryTree_setOf_extendsBits`,
  `TauCeti.SecondOrderArithmetic.exists_code_computesCharFun_encodeTree_extendsBits`:
  initial-segment extension of `pathSet`, path characterization, infiniteness, and uniform
  single-oracle program computing the encoded prefix tree of any set oracle.
* `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isPath_of_isFinitelyBranching`: König's
  lemma for finitely branching trees, with equivalence and finite-alphabet corollaries.
* `TauCeti.SecondOrderArithmetic.IsInfiniteTree.isPath_leftmostPath`: the leftmost sequence of an
  infinite binary tree is an infinite path through it.
* `TauCeti.SecondOrderArithmetic.isPi_one_isExtendable`: extendability in an `X`-computable binary
  tree is `Π⁰₁(X)`.
* `TauCeti.SecondOrderArithmetic.isSigma_succ_finite_tree`: finiteness of a uniform family of
  trees over a finite alphabet with `Σ⁰_{n+1}(X)` nonmembership is `Σ⁰_{n+1}(X)`.
* `TauCeti.SecondOrderArithmetic.computableIn_jump_leftmostPath`,
  `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isPath_turingReducible_jump`: relativized
  Kleene's basis theorem—every infinite `X`-computable binary tree has an `X'`-computable leftmost
  path.
* `TauCeti.SecondOrderArithmetic.isPi_two_isExtendable`: extendability in an `X`-computable tree
  over a `Primcodable` alphabet is `Π⁰₂(X)`.
* `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isNatPath_turingReducible_jump_jump`: every
  infinite finitely branching `X`-computable tree on `ℕ` has an `X''`-computable leftmost path.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8.17, 4.6.3.
-/

public section

namespace TauCeti.SecondOrderArithmetic

section Trees

variable {α : Type*} {T : Set (List α)}

/-- A **tree** on `α` represented via `List α`, defined as membership in Mathlib's
`Descriptive.tree α` (downward closure under prefix). -/
def IsTree (T : Set (List α)) : Prop :=
  T ∈ Descriptive.tree α

theorem isTree_def : IsTree T ↔ T ∈ Descriptive.tree α :=
  (Iff.rfl)

theorem isTree_iff : IsTree T ↔ ∀ ⦃σ : List α⦄ ⦃a : α⦄, σ ++ [a] ∈ T → σ ∈ T :=
  (Iff.rfl)

/-- A tree is closed under dropping suffixes. -/
theorem IsTree.mem_of_append (hT : IsTree T) {σ τ : List α} (h : σ ++ τ ∈ T) : σ ∈ T :=
  Descriptive.Tree.mem_of_append (T := ⟨T, hT⟩) h

/-- A tree is closed downward under `List.IsPrefix`. -/
theorem IsTree.mem_of_prefix (hT : IsTree T) {σ τ : List α} (hp : σ <+: τ) (h : τ ∈ T) :
    σ ∈ T :=
  Descriptive.Tree.mem_of_prefix (T := ⟨T, hT⟩) hp h

/-- Every initial segment `σ.take n` of a node in a tree lies in the tree. -/
theorem IsTree.take_mem (hT : IsTree T) {σ : List α} (h : σ ∈ T) (n : ℕ) : σ.take n ∈ T :=
  hT.mem_of_prefix (σ.take_prefix n) h

/-- Every nonempty tree contains the root `[]`. -/
theorem IsTree.nil_mem_of_nonempty (hT : IsTree T) (hne : T.Nonempty) : [] ∈ T :=
  let ⟨σ, hσ⟩ := hne
  hT.mem_of_prefix σ.nil_prefix hσ

/-- The full set `Set.univ` of finite sequences on `α` is a tree. -/
@[simp]
theorem isTree_univ : IsTree (Set.univ : Set (List α)) :=
  fun _ _ _ => Set.mem_univ _

/-- An infinite tree on `α`. -/
def IsInfiniteTree (T : Set (List α)) : Prop :=
  IsTree T ∧ T.Infinite

theorem isInfiniteTree_iff : IsInfiniteTree T ↔ IsTree T ∧ T.Infinite :=
  (Iff.rfl)

/-- The underlying tree property of an infinite tree. -/
theorem IsInfiniteTree.isTree (hT : IsInfiniteTree T) : IsTree T :=
  hT.1

/-- An infinite tree is infinite as a set of finite sequences. -/
theorem IsInfiniteTree.infinite (hT : IsInfiniteTree T) : T.Infinite :=
  hT.2

/-- Every infinite tree contains the root `[]`. -/
theorem IsInfiniteTree.nil_mem (hT : IsInfiniteTree T) : [] ∈ T :=
  hT.isTree.nil_mem_of_nonempty hT.infinite.nonempty

/-- When `α` is nonempty, the full tree `Set.univ : Set (List α)` is infinite. -/
@[simp]
theorem isInfiniteTree_univ [Nonempty α] : IsInfiniteTree (Set.univ : Set (List α)) :=
  ⟨isTree_univ, Set.infinite_univ⟩

/-- A tree `T ⊆ List α` is **finitely branching** if each node has finitely many immediate
children. -/
def IsFinitelyBranching (T : Set (List α)) : Prop :=
  ∀ σ ∈ T, {a : α | σ ++ [a] ∈ T}.Finite

theorem isFinitelyBranching_iff :
    IsFinitelyBranching T ↔ ∀ σ ∈ T, {a : α | σ ++ [a] ∈ T}.Finite :=
  (Iff.rfl)

/-- Every set of finite sequences over a finite alphabet is finitely branching. -/
@[simp]
theorem isFinitelyBranching_of_finite [Finite α] (T : Set (List α)) : IsFinitelyBranching T :=
  fun _ _ => Set.toFinite _

/-- A finitely branching tree has finitely many nodes of each fixed length. -/
theorem IsFinitelyBranching.finite_length (hT : IsTree T) (hfin : IsFinitelyBranching T) (n : ℕ) :
    {σ ∈ T | σ.length = n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton ([] : List α)).subset ?_
    rintro σ ⟨-, hlen⟩
    exact List.length_eq_zero_iff.mp hlen
  | succ n ih =>
    have hsub : {σ ∈ T | σ.length = n + 1} ⊆
        ⋃ τ ∈ {τ ∈ T | τ.length = n}, (fun a => τ ++ [a]) '' {a | τ ++ [a] ∈ T} := by
      rintro σ ⟨hσ, hlen⟩
      have hne : σ ≠ [] := fun h => by simp [h] at hlen
      have hdecomp : σ.dropLast ++ [σ.getLast hne] = σ := List.dropLast_append_getLast hne
      have hdrop : σ.dropLast ∈ T := hT.mem_of_append (hdecomp.symm ▸ hσ)
      have hmem : σ.dropLast ++ [σ.getLast hne] ∈ T := hdecomp.symm ▸ hσ
      refine Set.mem_biUnion ⟨hdrop, ?_⟩ ⟨σ.getLast hne, hmem, hdecomp⟩
      simp [hlen]
    exact (ih.biUnion fun τ hτ => (hfin τ hτ.1).image _).subset hsub

/-- A finitely branching tree has finitely many nodes of length at most `n`. -/
theorem IsFinitelyBranching.finite_length_le (hT : IsTree T) (hfin : IsFinitelyBranching T)
    (n : ℕ) : {σ ∈ T | σ.length ≤ n}.Finite :=
  TauCeti.finite_length_le_of_finite_length fun k _ => hfin.finite_length hT k

/-- Every infinite finitely branching tree contains a node of every length. -/
theorem IsInfiniteTree.exists_length (hT : IsInfiniteTree T) (hfin : IsFinitelyBranching T)
    (n : ℕ) : ∃ σ ∈ T, σ.length = n :=
  TauCeti.exists_mem_length_eq_of_prefix_closed
    (fun _ _ hp h => hT.isTree.mem_of_prefix hp h)
    (fun k _ => hfin.finite_length hT.isTree k) hT.infinite

/-- An infinite path `f : ℕ → α` through a tree `T ⊆ List α`. -/
def IsPath (f : ℕ → α) (T : Set (List α)) : Prop :=
  ∀ n : ℕ, Descriptive.Tree.initialSegment f n ∈ T

theorem isPath_iff {f : ℕ → α} :
    IsPath f T ↔ ∀ n : ℕ, Descriptive.Tree.initialSegment f n ∈ T :=
  (Iff.rfl)

/-- For a tree `T`, `IsPath f T` agrees with `Descriptive.Tree.IsBranch ⟨T, isTree_def.mp hT⟩ f`. -/
theorem isPath_iff_isBranch {f : ℕ → α} (hT : IsTree T) :
    IsPath f T ↔ Descriptive.Tree.IsBranch ⟨T, isTree_def.mp hT⟩ f := by
  rw [isPath_iff, Descriptive.Tree.isBranch_iff]
  exact forall_congr' fun _ => Iff.rfl

/-- Every finite prefix of an infinite path lies in the tree. -/
theorem IsPath.mem {f : ℕ → α} (hf : IsPath f T) (n : ℕ) :
    Descriptive.Tree.initialSegment f n ∈ T :=
  hf n

/-- Any set of finite sequences containing an infinite path is infinite. -/
theorem IsPath.infinite {f : ℕ → α} (hf : IsPath f T) : T.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := Descriptive.Tree.initialSegment f) ?_ hf
  intro m n h
  rw [← Descriptive.Tree.length_initialSegment f m,
    ← Descriptive.Tree.length_initialSegment f n, h]

/-- Encode a tree `T ⊆ List α` as a subset of `ℕ` via `Encodable.encode`. -/
def encodeTree [Encodable α] (T : Set (List α)) : Set ℕ :=
  Encodable.encode '' T

theorem encodeTree_def [Encodable α] : encodeTree T = Encodable.encode '' T :=
  (rfl)

theorem mem_encodeTree_iff [Encodable α] {n : ℕ} :
    n ∈ encodeTree T ↔ ∃ σ ∈ T, Encodable.encode σ = n :=
  (Iff.rfl)

@[simp]
theorem encode_mem_encodeTree_iff [Encodable α] {σ : List α} :
    Encodable.encode σ ∈ encodeTree T ↔ σ ∈ T :=
  Encodable.encode_injective.mem_set_image

/-- A tree is determined by its encoding. -/
theorem encodeTree_injective [Encodable α] :
    Function.Injective (encodeTree : Set (List α) → Set ℕ) :=
  Set.image_injective.2 Encodable.encode_injective

@[simp]
theorem encodeTree_inj [Encodable α] {S : Set (List α)} : encodeTree S = encodeTree T ↔ S = T :=
  encodeTree_injective.eq_iff

/-- A **binary tree** represented via `List Bool`: downward closed under prefix. -/
abbrev IsBinaryTree : Set (List Bool) → Prop :=
  IsTree

/-- An infinite binary tree. -/
abbrev IsInfiniteBinaryTree : Set (List Bool) → Prop :=
  IsInfiniteTree

/-- An infinite path `f : ℕ → ℕ` through a tree `T ⊆ List ℕ`. -/
abbrev IsNatPath : (ℕ → ℕ) → Set (List ℕ) → Prop :=
  IsPath

/-- Encode a tree `T ⊆ List ℕ` as a subset of `ℕ`. -/
abbrev encodeNatTree : Set (List ℕ) → Set ℕ :=
  encodeTree

/-- Code an infinite binary sequence `f : ℕ → Bool` as `{n | f n = true}`. -/
def pathSet (f : ℕ → Bool) : Set ℕ :=
  {n | f n = true}

theorem pathSet_def (f : ℕ → Bool) : pathSet f = {n | f n = true} :=
  (rfl)

@[simp]
theorem mem_pathSet_iff {f : ℕ → Bool} {n : ℕ} : n ∈ pathSet f ↔ f n = true :=
  (Iff.rfl)

/-- A binary sequence `f : ℕ → Bool` is computable in `P` iff its coded set `pathSet f` is Turing
reducible to `P`. -/
theorem turingReducible_pathSet_iff_computableIn (f : ℕ → Bool) (P : Set ℕ) :
    TuringReducible (pathSet f).oracle P.oracle ↔ ComputableIn {P.oracle} f := by
  rw [← TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible,
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
  constructor
  · rintro ⟨b, hb, hbf⟩
    have heq : b = f := funext fun n => Bool.eq_iff_iff.mpr (hbf n)
    exact heq ▸ hb
  · intro hf
    exact ⟨f, hf, fun _ => Iff.rfl⟩

/-- A binary sequence is determined by its coded set. -/
theorem pathSet_injective : Function.Injective pathSet := fun _ _ h =>
  funext fun n => Bool.eq_iff_iff.2 (mem_pathSet_iff.symm.trans ((Set.ext_iff.1 h n).trans
    mem_pathSet_iff))

@[simp]
theorem pathSet_inj {f g : ℕ → Bool} : pathSet f = pathSet g ↔ f = g :=
  pathSet_injective.eq_iff

/-- The encoding of a tree is Turing reducible to `X` exactly when membership in the tree is
decidable relative to `X`. -/
theorem turingReducible_encodeTree_iff [Primcodable α] {X : Set ℕ} :
    TuringReducible (encodeTree T).oracle X.oracle ↔
      TauCeti.ArithmeticalHierarchy.IsSigma X 0 (· ∈ T) := by
  rw [← TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible]
  constructor
  · intro h
    exact (h.preimage Primrec.encode.computableIn).of_eq fun _ => encode_mem_encodeTree_iff
  · intro h
    obtain ⟨c, hc, hceq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.1 h
    have hc₂ : ComputableIn₂ {X.oracle} fun (_ : ℕ) σ => c σ := hc.comp ComputableIn.snd
    refine TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun n => ((Encodable.decode₂ (List α) n).map c).getD false,
        Primrec.option_getD.computableIn.comp
          ((ComputableIn.option_map Primrec.decode₂.computableIn hc₂).pair
            (ComputableIn.const false)), fun n => ?_⟩
    beta_reduce
    rw [mem_encodeTree_iff]
    cases h : Encodable.decode₂ (List α) n with
    | none =>
      simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff, not_exists,
        not_and]
      intro σ _ hσ
      have hmem := Encodable.mem_decode₂.2 hσ
      rw [h] at hmem
      exact Option.not_mem_none σ hmem
    | some σ =>
      rw [Option.map_some, Option.getD_some, hceq]
      refine ⟨fun hσ => ⟨σ, hσ, Encodable.mem_decode₂.1 h⟩, fun ⟨τ, hτ, hτn⟩ => ?_⟩
      rw [Encodable.mem_decode₂.2 hτn, Option.some_inj] at h
      rwa [← h]

/-- Code a sequence `f : ℕ → ℕ` by its graph `{⟨n, f n⟩ | n : ℕ}`. -/
def encodeNatPath (f : ℕ → ℕ) : Set ℕ :=
  Set.range fun n => Nat.pair n (f n)

theorem encodeNatPath_def (f : ℕ → ℕ) : encodeNatPath f = Set.range fun n => Nat.pair n (f n) :=
  (rfl)

theorem mem_encodeNatPath_iff {f : ℕ → ℕ} {p : ℕ} :
    p ∈ encodeNatPath f ↔ f p.unpair.1 = p.unpair.2 := by
  refine ⟨?_, fun h => ⟨p.unpair.1, by simp [h]⟩⟩
  rintro ⟨n, rfl⟩
  simp

@[simp]
theorem pair_mem_encodeNatPath_iff {f : ℕ → ℕ} {n m : ℕ} :
    Nat.pair n m ∈ encodeNatPath f ↔ f n = m := by
  simp [mem_encodeNatPath_iff]

/-- A sequence of naturals is determined by its graph. -/
theorem encodeNatPath_injective : Function.Injective encodeNatPath := fun _ _ h =>
  funext fun _ => (pair_mem_encodeNatPath_iff.1 (h ▸ pair_mem_encodeNatPath_iff.2 rfl)).symm

@[simp]
theorem encodeNatPath_inj {f g : ℕ → ℕ} : encodeNatPath f = encodeNatPath g ↔ f = g :=
  encodeNatPath_injective.eq_iff

/-- The graph coding `encodeNatPath f` is the preimage of the graph of `f` under `Nat.unpair`. -/
theorem encodeNatPath_eq_preimage_unpair_graph (f : ℕ → ℕ) :
    encodeNatPath f = Nat.unpair ⁻¹' f.graph := by
  ext p
  exact mem_encodeNatPath_iff.trans (Set.mem_preimage.trans Function.mem_graph).symm

/-- A sequence `f : ℕ → ℕ` is computable in `P` iff its graph `encodeNatPath f` is Turing
reducible to `P`. -/
theorem turingReducible_encodeNatPath_iff_computableIn (f : ℕ → ℕ) (P : Set ℕ) :
    TuringReducible (encodeNatPath f).oracle P.oracle ↔ ComputableIn {P.oracle} f := by
  rw [encodeNatPath_eq_preimage_unpair_graph]
  exact ⟨(f.turingEquivalent_oracle_preimage_unpair_graph).1.trans,
    (f.turingEquivalent_oracle_preimage_unpair_graph).2.trans⟩

end Trees

section Konig

variable {α : Type*} {T : Set (List α)}

/-- **König's lemma** for finitely branching trees: every infinite finitely branching tree on `α`
has an infinite path. -/
theorem IsInfiniteTree.exists_isPath_of_isFinitelyBranching (hT : IsInfiniteTree T)
    (hfin : IsFinitelyBranching T) : ∃ f : ℕ → α, IsPath f T := by
  obtain ⟨g, hmem, hlen, htake⟩ := TauCeti.exists_seq_take_eq_of_prefix_closed
    (fun _ _ hp h => hT.isTree.mem_of_prefix hp h) (hfin.finite_length hT.isTree) hT.infinite
  let f : ℕ → α := fun n => (g (n + 1))[n]'(by rw [hlen (n + 1)]; exact Nat.lt_succ_self n)
  refine ⟨f, fun n => ?_⟩
  have heq : Descriptive.Tree.initialSegment f n = g n := by
    rw [Descriptive.Tree.initialSegment_def]
    refine List.ext_getElem (by simp [hlen n]) fun i hi₁ hi₂ => ?_
    have hin : i < n := by simpa using hi₁
    have hproj : (g n).take (i + 1) = g (i + 1) := htake (Nat.succ_le_of_lt hin)
    have hget : (g (i + 1))[i]'(by rw [hlen (i + 1)]; exact Nat.lt_succ_self i) = (g n)[i]'hi₂ := by
      simp [← hproj, List.getElem_take]
    simpa [f] using hget
  rw [heq]
  exact hmem n

/-- A finitely branching tree has an infinite path if and only if it is infinite. -/
theorem IsTree.exists_isPath_iff_infinite_of_isFinitelyBranching (hT : IsTree T)
    (hfin : IsFinitelyBranching T) : (∃ f : ℕ → α, IsPath f T) ↔ T.Infinite :=
  ⟨fun ⟨_, hf⟩ => hf.infinite, fun hinf =>
    IsInfiniteTree.exists_isPath_of_isFinitelyBranching ⟨hT, hinf⟩ hfin⟩

/-- Every infinite tree over a finite alphabet has an infinite path. -/
theorem IsInfiniteTree.exists_isPath_of_finite [Finite α] (hT : IsInfiniteTree T) :
    ∃ f : ℕ → α, IsPath f T :=
  hT.exists_isPath_of_isFinitelyBranching (isFinitelyBranching_of_finite T)

end Konig

section LeftmostPathAndKleeneBasis

/-- A node `σ` of a tree `T` is **extendable** if it has extensions in `T` of every length. -/
def IsExtendable {α : Type*} (T : Set (List α)) (σ : List α) : Prop :=
  ∀ n : ℕ, ∃ τ : List α, τ.length = n ∧ σ ++ τ ∈ T

theorem isExtendable_iff {α : Type*} {T : Set (List α)} {σ : List α} :
    IsExtendable T σ ↔ ∀ n : ℕ, ∃ τ : List α, τ.length = n ∧ σ ++ τ ∈ T :=
  (Iff.rfl)

/-- Every extendable node belongs to the tree. -/
theorem IsExtendable.mem {α : Type*} {T : Set (List α)} {σ : List α} (h : IsExtendable T σ) :
    σ ∈ T := by
  obtain ⟨τ, hlen, hmem⟩ := h 0
  have hnil : τ = [] := List.length_eq_zero_iff.mp hlen
  simpa [hnil] using hmem

/-- Every finite prefix of an infinite path through `T` is extendable in `T`. -/
theorem IsExtendable.of_isPath {α : Type*} {T : Set (List α)} {f : ℕ → α} (hf : IsPath f T)
    (n : ℕ) : IsExtendable T (Descriptive.Tree.initialSegment f n) := fun m => by
  obtain ⟨τ, hτ⟩ :=
    Descriptive.Tree.initialSegment_prefix_initialSegment f (Nat.le_add_right n m)
  exact ⟨τ, by simpa using congrArg List.length hτ, by rw [hτ]; exact hf (n + m)⟩

/-- The root `[]` of an infinite finitely branching tree is extendable. -/
theorem IsInfiniteTree.isExtendable_nil {α : Type*} {T : Set (List α)} (hT : IsInfiniteTree T)
    (hfin : IsFinitelyBranching T) : IsExtendable T [] := fun n => by
  obtain ⟨τ, hτ, hlen⟩ := hT.exists_length hfin n
  exact ⟨τ, hlen, by simpa using hτ⟩

/-- In a finitely branching tree, every extendable node has an extendable immediate child. -/
theorem IsTree.exists_isExtendable_append_singleton {α : Type*} {T : Set (List α)}
    (hT : IsTree T) (hfin : IsFinitelyBranching T) {σ : List α} (hσ : IsExtendable T σ) :
    ∃ a : α, IsExtendable T (σ ++ [a]) := by
  by_contra h
  push Not at h
  have hfail : ∀ a : α, ∃ m : ℕ, ∀ τ : List α, τ.length = m → (σ ++ [a]) ++ τ ∉ T :=
    fun a => by simpa [isExtendable_iff] using h a
  choose m hm using hfail
  obtain ⟨M, hM⟩ := ((hfin σ hσ.mem).image m).bddAbove
  obtain ⟨τ, hτlen, hτmem⟩ := hσ (M + 1)
  cases τ with
  | nil => simp at hτlen
  | cons a τ' =>
    have hlen' : τ'.length = M := by simpa using hτlen
    have hmem' : (σ ++ [a]) ++ τ' ∈ T := by simpa [List.append_assoc] using hτmem
    have ha : a ∈ {a | σ ++ [a] ∈ T} := hT.mem_of_append hmem'
    have hle : m a ≤ τ'.length := hlen' ▸ hM ⟨a, ha, rfl⟩
    have htake : (σ ++ [a]) ++ τ'.take (m a) ∈ T :=
      hT.mem_of_prefix
        ((List.prefix_append_right_inj (σ ++ [a])).mpr (τ'.take_prefix (m a))) hmem'
    exact hm a (τ'.take (m a)) (List.length_take_of_le hle) htake

/-- In a binary tree, every extendable node has at least one extendable immediate child. -/
theorem IsTree.isExtendable_append_singleton_or {T : Set (List Bool)} (hT : IsTree T)
    {σ : List Bool} (hσ : IsExtendable T σ) :
    IsExtendable T (σ ++ [false]) ∨ IsExtendable T (σ ++ [true]) := by
  obtain ⟨b, hb⟩ := hT.exists_isExtendable_append_singleton (isFinitelyBranching_of_finite T) hσ
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

/-- The length-`n` prefix of the greedy binary sequence `leftmostPath T`. At each step it chooses
`false` when the `false`-extension is extendable, and `true` otherwise; when `T` is an infinite
binary tree, this is the length-`n` prefix of its leftmost infinite path. -/
noncomputable def leftmostPrefix (T : Set (List Bool)) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let σ := leftmostPrefix T n
    σ ++ [open Classical in decide (¬ IsExtendable T (σ ++ [false]))]

/-- The greedy binary sequence associated to `T`: at position `n` it outputs `false` iff extending
`leftmostPrefix T n` by `false` remains extendable in `T`. When `T` is an infinite binary tree,
this is its leftmost infinite path. -/
noncomputable def leftmostPath (T : Set (List Bool)) (n : ℕ) : Bool :=
  open Classical in decide (¬ IsExtendable T (leftmostPrefix T n ++ [false]))

@[simp]
theorem leftmostPrefix_zero (T : Set (List Bool)) : leftmostPrefix T 0 = [] :=
  (rfl)

theorem leftmostPrefix_succ (T : Set (List Bool)) (n : ℕ) :
    leftmostPrefix T (n + 1) = leftmostPrefix T n ++ [leftmostPath T n] :=
  (rfl)

theorem leftmostPath_eq_false_iff (T : Set (List Bool)) (n : ℕ) :
    leftmostPath T n = false ↔ IsExtendable T (leftmostPrefix T n ++ [false]) := by
  classical
  simp [leftmostPath]

theorem leftmostPath_eq_true_iff (T : Set (List Bool)) (n : ℕ) :
    leftmostPath T n = true ↔ ¬ IsExtendable T (leftmostPrefix T n ++ [false]) := by
  classical
  simp [leftmostPath]

/-- `leftmostPrefix T n` consists of the first `n` values of `leftmostPath T`. -/
theorem leftmostPrefix_eq_initialSegment (T : Set (List Bool)) (n : ℕ) :
    leftmostPrefix T n = Descriptive.Tree.initialSegment (leftmostPath T) n := by
  induction n with
  | zero => rw [leftmostPrefix_zero, Descriptive.Tree.initialSegment_zero]
  | succ n ih => rw [leftmostPrefix_succ, ih, Descriptive.Tree.initialSegment_succ]

/-- Every prefix `leftmostPrefix T n` of an infinite binary tree is extendable. -/
theorem IsInfiniteTree.isExtendable_leftmostPrefix {T : Set (List Bool)}
    (hT : IsInfiniteBinaryTree T) (n : ℕ) : IsExtendable T (leftmostPrefix T n) := by
  induction n with
  | zero => exact hT.isExtendable_nil (isFinitelyBranching_of_finite T)
  | succ n ih =>
    rw [leftmostPrefix_succ]
    cases hb : leftmostPath T n with
    | false => exact (leftmostPath_eq_false_iff T n).mp hb
    | true =>
      exact (hT.isTree.isExtendable_append_singleton_or ih).resolve_left
        ((leftmostPath_eq_true_iff T n).mp hb)

/-- The leftmost sequence of an infinite binary tree is an infinite path through it. -/
theorem IsInfiniteTree.isPath_leftmostPath {T : Set (List Bool)} (hT : IsInfiniteBinaryTree T) :
    IsPath (leftmostPath T) T := fun n => by
  rw [← leftmostPrefix_eq_initialSegment]
  exact (hT.isExtendable_leftmostPrefix n).mem

/-- At the first coordinate where `leftmostPath T` differs from another infinite path `g` of `T`,
it takes the smaller value (`false ≤ true`). -/
theorem leftmostPath_le_of_isPath {T : Set (List Bool)} {g : ℕ → Bool} (hg : IsPath g T) {n : ℕ}
    (hpre : ∀ i < n, leftmostPath T i = g i) : leftmostPath T n ≤ g n := by
  cases hg_n : g n with
  | true => exact Bool.le_true _
  | false =>
    have hext : IsExtendable T (Descriptive.Tree.initialSegment g (n + 1)) :=
      IsExtendable.of_isPath hg (n + 1)
    have hprefix : Descriptive.Tree.initialSegment g (n + 1) =
        leftmostPrefix T n ++ [false] := by
      rw [Descriptive.Tree.initialSegment_succ, hg_n, leftmostPrefix_eq_initialSegment,
        Descriptive.Tree.initialSegment_eq_initialSegment_iff.mpr hpre]
    rw [hprefix] at hext
    rw [(leftmostPath_eq_false_iff T n).mpr hext]

/-- Extendability in an `X`-computable binary tree is a `Π⁰₁(X)` predicate. -/
theorem isPi_one_isExtendable {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    TauCeti.ArithmeticalHierarchy.IsPi X 1 (IsExtendable T) := by
  have hmem : TauCeti.ArithmeticalHierarchy.IsSigma X 0 (· ∈ T) :=
    turingReducible_encodeTree_iff.1 hTc
  have hidx : Primrec fun q : (List Bool × ℕ) × ℕ =>
      q.1.1 ++ (List.allBoolLists q.1.2).getD q.2 [] :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.list_getD ([] : List Bool)).comp
        (Primrec.list_allBoolLists.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hbound : ComputableIn {X.oracle} fun p : List Bool × ℕ => (List.allBoolLists p.2).length :=
    (Primrec.list_length.comp (Primrec.list_allBoolLists.comp Primrec.snd)).computableIn
  have hmat : TauCeti.ArithmeticalHierarchy.IsSigma X 0
      (fun p : List Bool × ℕ => ∃ τ : List Bool, τ.length = p.2 ∧ p.1 ++ τ ∈ T) :=
    ((hmem.preimage hidx.computableIn).exists_lt hbound).of_eq fun p => by
      simp_rw [← List.mem_allBoolLists, List.exists_mem_iff_getElem]
      exact exists_congr fun i =>
        ⟨fun ⟨hi, h⟩ => ⟨hi, by rwa [← List.getD_eq_getElem _ [] hi]⟩,
         fun ⟨hi, h⟩ => ⟨hi, by rwa [List.getD_eq_getElem _ [] hi]⟩⟩
  exact TauCeti.ArithmeticalHierarchy.isPi_succ_iff.mpr ⟨_, hmat, fun _ => isExtendable_iff⟩

/-- Finiteness of a uniform family of trees `T : ι → Descriptive.tree α` over a finite alphabet
whose nonmembership relation `w ∉ T a` is `Σ⁰_{n+1}(X)` is a `Σ⁰_{n+1}(X)` predicate. -/
theorem isSigma_succ_finite_tree {ι α : Type*} [Primcodable ι] [Finite α] [Primcodable α]
    {X : Set ℕ} {n : ℕ} (T : ι → Descriptive.tree α)
    (hT : TauCeti.ArithmeticalHierarchy.IsSigma X (n + 1) fun p : ι × List α => p.2 ∉ T p.1) :
    TauCeti.ArithmeticalHierarchy.IsSigma X (n + 1) fun a : ι =>
      (T a : Set (List α)).Finite := by
  let : Fintype α := Fintype.ofFinite α
  let l : List α := Finset.univ.toList
  have hl : ∀ a : α, a ∈ l := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  let level : ℕ → List (List α) := fun m => (List.replicate m l).sections
  have hlevel : Primrec level :=
    Primrec.list_sections.comp (Primrec.list_replicate.comp Primrec.id (Primrec.const l))
  have hidx : Primrec fun q : (ι × ℕ) × ℕ => (q.1.1, (level q.1.2).getD q.2 []) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.list_getD ([] : List α)).comp
        (hlevel.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hbound : ComputableIn {X.oracle} fun p : ι × ℕ => (level p.2).length :=
    (Primrec.list_length.comp (hlevel.comp Primrec.snd)).computableIn
  have hall := (hT.preimage hidx.computableIn).forall_lt hbound
  have hiff : ∀ p : ι × ℕ,
      (∀ i < (level p.2).length, (level p.2).getD i [] ∉ T p.1) ↔
      (∀ w : List α, w.length = p.2 → w ∉ T p.1) := fun p => by
    have hmem : ∀ w : List α, w ∈ level p.2 ↔ w.length = p.2 := fun w => by
      simp [level, List.mem_sections_replicate, hl]
    simp_rw [← hmem, List.forall_mem_iff_getElem]
    exact forall₂_congr fun i hi => by rw [List.getD_eq_getElem _ [] hi]
  exact ((hall.of_eq hiff).exists_nat).of_eq fun a =>
    (Descriptive.Tree.finite_iff_exists_forall_length_notMem (T a)).symm

private theorem exists_computableIn_jump_nextBit {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ∃ f : List Bool → Bool, ComputableIn {X.jump.oracle} f ∧
      ∀ n, f (leftmostPrefix T n) = leftmostPath T n := by
  obtain ⟨d, hd, hdeq⟩ :=
    TauCeti.ArithmeticalHierarchy.isDelta_succ_iff_exists_computableIn.mp
      (isPi_one_isExtendable hTc).delta_succ
  refine ⟨fun σ => !(d (σ ++ [false])),
    Primrec.not.computableIn.comp
      (hd.comp (Primrec.list_concat.comp Primrec.id (Primrec.const false)).computableIn),
    fun n => Bool.eq_iff_iff.mpr ?_⟩
  simp [Bool.eq_false_iff, hdeq, leftmostPath_eq_true_iff]

/-- The sequence of greedy prefixes `leftmostPrefix T` of an `X`-computable binary tree (which
are the prefixes of its leftmost infinite path when `T` is infinite) is computable in the Turing
jump `X'`. -/
theorem computableIn_jump_leftmostPrefix {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ComputableIn {X.jump.oracle} (leftmostPrefix T) := by
  obtain ⟨f, hf, hfeq⟩ := exists_computableIn_jump_nextBit hTc
  have hrec : ∀ n, Nat.rec (motive := fun _ => List Bool) []
      (fun _ b => b ++ [f b]) n = leftmostPrefix T n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only
      rw [ih, hfeq n, leftmostPrefix_succ]
  exact hf.nat_rec_append_singleton.of_eq fun n => congrArg Part.some (hrec n)

/-- The greedy sequence `leftmostPath T` of an `X`-computable binary tree (which is its leftmost
infinite path when `T` is infinite) is computable in the Turing jump `X'`. -/
theorem computableIn_jump_leftmostPath {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ComputableIn {X.jump.oracle} (leftmostPath T) := by
  obtain ⟨f, hf, hfeq⟩ := exists_computableIn_jump_nextBit hTc
  exact (hf.comp (computableIn_jump_leftmostPrefix hTc)).of_eq
    fun n => congrArg Part.some (hfeq n)

/-- The coded set of the greedy sequence `leftmostPath T` for an `X`-computable binary tree (which
codes its leftmost infinite path when `T` is infinite) is Turing reducible to the Turing jump
`X'`. -/
theorem turingReducible_pathSet_leftmostPath_jump {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    TuringReducible (pathSet (leftmostPath T)).oracle X.jump.oracle :=
  (turingReducible_pathSet_iff_computableIn _ _).mpr (computableIn_jump_leftmostPath hTc)

/-- **Relativized Kleene's basis theorem**: every infinite `X`-computable binary tree has an
infinite path computable in the Turing jump `X'` (Dzhafarov–Mummert, 2.8.17). -/
theorem IsInfiniteTree.exists_isPath_turingReducible_jump {X : Set ℕ} {T : Set (List Bool)}
    (hT : IsInfiniteBinaryTree T) (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ∃ f : ℕ → Bool, IsPath f T ∧ TuringReducible (pathSet f).oracle X.jump.oracle :=
  ⟨leftmostPath T, hT.isPath_leftmostPath, turingReducible_pathSet_leftmostPath_jump hTc⟩

/-- Extendability in an `X`-computable tree over a `Primcodable` alphabet is a `Π⁰₂(X)`
predicate. -/
theorem isPi_two_isExtendable {α : Type*} [Primcodable α] {X : Set ℕ} {T : Set (List α)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    TauCeti.ArithmeticalHierarchy.IsPi X 2 (IsExtendable T) := by
  have hmem : TauCeti.ArithmeticalHierarchy.IsSigma X 0 (· ∈ T) :=
    turingReducible_encodeTree_iff.1 hTc
  have hlen : TauCeti.ArithmeticalHierarchy.IsSigma X 0
      (fun q : (List α × ℕ) × List α => q.2.length = q.1.2) :=
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun q => q.2.length == q.1.2,
        (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst)).computableIn,
        fun _ => by simp⟩
  have happ : TauCeti.ArithmeticalHierarchy.IsSigma X 0
      (fun q : (List α × ℕ) × List α => q.1.1 ++ q.2 ∈ T) :=
    hmem.preimage (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).computableIn
  have hmat : TauCeti.ArithmeticalHierarchy.IsSigma X 1
      (fun p : List α × ℕ => ∃ τ : List α, τ.length = p.2 ∧ p.1 ++ τ ∈ T) :=
    (hlen.and happ).succ.exists
  exact TauCeti.ArithmeticalHierarchy.isPi_succ_iff.mpr ⟨_, hmat, fun _ => isExtendable_iff⟩

private noncomputable def leftmostNatPrefix (T : Set (List ℕ)) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let σ := leftmostNatPrefix T n
    σ ++ [open Classical in if h : ∃ a : ℕ, IsExtendable T (σ ++ [a]) then Nat.find h else 0]

private noncomputable def leftmostNatPath (T : Set (List ℕ)) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ a : ℕ, IsExtendable T (leftmostNatPrefix T n ++ [a]) then Nat.find h else 0

private theorem leftmostNatPrefix_eq_initialSegment (T : Set (List ℕ)) (n : ℕ) :
    leftmostNatPrefix T n = Descriptive.Tree.initialSegment (leftmostNatPath T) n := by
  induction n with
  | zero => rw [leftmostNatPrefix, Descriptive.Tree.initialSegment_zero]
  | succ n ih =>
    simp only [leftmostNatPrefix, Descriptive.Tree.initialSegment_succ, leftmostNatPath, ih]

private theorem isExtendable_leftmostNatPrefix {T : Set (List ℕ)}
    (hT : IsInfiniteTree T) (hfin : IsFinitelyBranching T) (n : ℕ) :
    IsExtendable T (leftmostNatPrefix T n) := by
  induction n with
  | zero => exact hT.isExtendable_nil hfin
  | succ n ih =>
    classical
    have hex : ∃ a : ℕ, IsExtendable T (leftmostNatPrefix T n ++ [a]) :=
      hT.isTree.exists_isExtendable_append_singleton hfin ih
    simpa [leftmostNatPrefix, hex] using Nat.find_spec hex

private theorem leftmostNatPrefix_eq_iff {T : Set (List ℕ)}
    (hT : IsInfiniteTree T) (hfin : IsFinitelyBranching T) {n : ℕ} {σ : List ℕ} :
    σ = leftmostNatPrefix T n ↔
      σ.length = n ∧ ∀ i < n,
        IsExtendable T (σ.take (i + 1)) ∧
        ∀ b < σ.getD i 0, ¬ IsExtendable T (σ.take i ++ [b]) := by
  classical
  constructor
  · rintro rfl
    have htake (k : ℕ) (hk : k ≤ n) :
        (leftmostNatPrefix T n).take k = leftmostNatPrefix T k := by
      rw [leftmostNatPrefix_eq_initialSegment, leftmostNatPrefix_eq_initialSegment]
      refine List.ext_getElem (by simp [Nat.min_eq_left hk]) fun i hi₁ hi₂ => ?_
      simp [Descriptive.Tree.getElem_initialSegment]
    have hlen : (leftmostNatPrefix T n).length = n := by
      rw [leftmostNatPrefix_eq_initialSegment, Descriptive.Tree.length_initialSegment]
    refine ⟨hlen, fun i hi => ⟨?_, fun b hb => ?_⟩⟩
    · rw [htake (i + 1) hi]
      exact isExtendable_leftmostNatPrefix hT hfin (i + 1)
    · rw [htake i hi.le]
      have hex : ∃ a : ℕ, IsExtendable T (leftmostNatPrefix T i ++ [a]) :=
        hT.isTree.exists_isExtendable_append_singleton hfin
          (isExtendable_leftmostNatPrefix hT hfin i)
      have hval : (leftmostNatPrefix T n).getD i 0 = Nat.find hex := by
        rw [leftmostNatPrefix_eq_initialSegment,
          List.getD_eq_getElem _ 0 (by simp [hi]),
          Descriptive.Tree.getElem_initialSegment, leftmostNatPath, dite_eq_left hex]
      exact Nat.find_min hex (hval ▸ hb)
  · rintro ⟨hlen, hprop⟩
    have htake : ∀ k ≤ n, σ.take k = leftmostNatPrefix T k := by
      intro k hk
      induction k with
      | zero => simp [leftmostNatPrefix]
      | succ k ih =>
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        have hkn : k < σ.length := by omega
        have hex : ∃ a : ℕ, IsExtendable T (leftmostNatPrefix T k ++ [a]) :=
          hT.isTree.exists_isExtendable_append_singleton hfin
            (isExtendable_leftmostNatPrefix hT hfin k)
        have hstep : σ.take (k + 1) = σ.take k ++ [σ.getD k 0] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hkn, Option.toList_some,
            List.getD_eq_getElem σ 0 hkn]
        have hval : σ.getD k 0 = Nat.find hex := by
          refine ((Nat.find_eq_iff hex).2 ⟨?_, ?_⟩).symm
          · rw [← ih hk', ← hstep]
            exact (hprop k hk).1
          · intro b hb
            rw [← ih hk']
            exact (hprop k hk).2 b hb
        rw [hstep, ih hk', hval]
        simp only [leftmostNatPrefix, dite_eq_left hex]
    simpa [List.take_of_length_le hlen.le] using htake n le_rfl

private theorem isSigma_zero_isLeftmostNatPrefix {X : Set ℕ} {T : Set (List ℕ)}
    (hExt : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0 (IsExtendable T)) :
    TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0
      (fun q : ℕ × List ℕ => q.2.length = q.1.unpair.1 + 1 ∧
        ∀ i < q.1.unpair.1 + 1,
          IsExtendable T (q.2.take (i + 1)) ∧
          ∀ b < q.2.getD i 0, ¬ IsExtendable T (q.2.take i ++ [b])) := by
  have hnotExt : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0
      (fun σ => ¬ IsExtendable T σ) :=
    TauCeti.ArithmeticalHierarchy.isSigma_not_iff.2
      (TauCeti.ArithmeticalHierarchy.isPi_zero_iff.2 hExt)
  have hf1 : Primrec fun q : ℕ × List ℕ => q.1.unpair.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hlen : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0
      (fun q : ℕ × List ℕ => q.2.length = q.1.unpair.1 + 1) :=
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun q => q.2.length == q.1.unpair.1 + 1,
        (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) hf1).computableIn,
        fun _ => by simp⟩
  have hcoord : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0
      (fun r : (ℕ × List ℕ) × ℕ =>
        IsExtendable T (r.1.2.take (r.2 + 1)) ∧
        ∀ b < r.1.2.getD r.2 0, ¬ IsExtendable T (r.1.2.take r.2 ++ [b])) :=
    (hExt.preimage (Primrec.list_take.comp (Primrec.succ.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)).computableIn).and
      ((hnotExt.preimage (Primrec.list_append.comp
          (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).computableIn).forall_lt
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computableIn)
  exact hlen.and (hcoord.forall_lt hf1.computableIn)

private theorem isSigma_one_mem_encodeNatPath_leftmostNatPath {X : Set ℕ} {T : Set (List ℕ)}
    (hT : IsInfiniteTree T) (hfin : IsFinitelyBranching T)
    (hExt : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0 (IsExtendable T)) :
    TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 1
      (· ∈ encodeNatPath (leftmostNatPath T)) := by
  have hval : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0
      (fun q : ℕ × List ℕ => q.2.getD q.1.unpair.1 0 = q.1.unpair.2) :=
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun q => q.2.getD q.1.unpair.1 0 == q.1.unpair.2,
        (Primrec.beq.comp
          ((Primrec.list_getD 0).comp Primrec.snd
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).computableIn,
        fun _ => by simp⟩
  refine (((isSigma_zero_isLeftmostNatPrefix hExt).and hval).succ.exists).of_eq fun p => ?_
  rw [mem_encodeNatPath_iff]
  constructor
  · rintro ⟨σ, ⟨hσlen, hσprop⟩, hσval⟩
    have hσeq : σ = leftmostNatPrefix T (p.unpair.1 + 1) :=
      (leftmostNatPrefix_eq_iff hT hfin).2 ⟨hσlen, hσprop⟩
    rw [hσeq, leftmostNatPrefix_eq_initialSegment, List.getD_eq_getElem _ 0 (by simp),
      Descriptive.Tree.getElem_initialSegment] at hσval
    exact hσval
  · intro hp
    refine ⟨leftmostNatPrefix T (p.unpair.1 + 1),
      (leftmostNatPrefix_eq_iff hT hfin).1 rfl, ?_⟩
    rw [leftmostNatPrefix_eq_initialSegment, List.getD_eq_getElem _ 0 (by simp),
      Descriptive.Tree.getElem_initialSegment, hp]

/-- Every infinite finitely branching `X`-computable tree on `ℕ` has an infinite path whose
graph is computable in the double Turing jump `X''`. -/
theorem IsInfiniteTree.exists_isNatPath_turingReducible_jump_jump {X : Set ℕ} {T : Set (List ℕ)}
    (hT : IsInfiniteTree T) (hfin : IsFinitelyBranching T)
    (hTc : TuringReducible (encodeNatTree T).oracle X.oracle) :
    ∃ f : ℕ → ℕ, IsNatPath f T ∧ TuringReducible (encodeNatPath f).oracle X.jump.jump.oracle := by
  refine ⟨leftmostNatPath T, fun n => ?_, ?_⟩
  · rw [← leftmostNatPrefix_eq_initialSegment]
    exact (isExtendable_leftmostNatPrefix hT hfin n).mem
  · have hExt : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 0 (IsExtendable T) :=
      TauCeti.ArithmeticalHierarchy.isDelta_succ_iff_isSigma_zero_iterate_jump.1
        (isPi_two_isExtendable hTc).delta_succ
    have hsig := isSigma_one_mem_encodeNatPath_leftmostNatPath hT hfin hExt
    have hnot : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 1
        (fun p => p ∉ encodeNatPath (leftmostNatPath T)) := by
      have hne : TauCeti.ArithmeticalHierarchy.IsSigma X.jump.jump 1
          (fun q : ℕ × ℕ => q.2 ≠ q.1.unpair.2) :=
        (TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
          ⟨fun q : ℕ × ℕ => !(q.2 == q.1.unpair.2),
            (Primrec.not.comp (Primrec.beq.comp Primrec.snd
              (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))).computableIn,
            fun _ => by simp⟩).succ
      have hmem := hsig.preimage
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          Primrec.snd).computableIn
      refine ((hne.and hmem).exists_nat).of_eq fun p => ?_
      simp only [mem_encodeNatPath_iff, Nat.unpair_pair]
      exact ⟨fun ⟨y, hy, hfy⟩ => by omega, fun h => ⟨leftmostNatPath T p.unpair.1, h, rfl⟩⟩
    exact TauCeti.ArithmeticalHierarchy.isDelta_one_mem_iff_turingReducible.1
      (TauCeti.ArithmeticalHierarchy.isDelta_iff.2
        ⟨hsig, TauCeti.ArithmeticalHierarchy.isSigma_not_iff.1 hnot⟩)

/-- Taking the even-indexed entries of `initialSegment h n` yields the length-`n / 2` initial
segment of `fun i => h (2 * i)`. -/
@[simp]
theorem evenBits_initialSegment (h : ℕ → Bool) (n : ℕ) :
    (Descriptive.Tree.initialSegment h n).evenBits =
      Descriptive.Tree.initialSegment (fun i => h (2 * i)) (n / 2) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Descriptive.Tree.initialSegment_def]

/-- `pathSet f` extends every finite initial segment of `f`. -/
@[simp]
theorem extendsBits_pathSet_initialSegment (f : ℕ → Bool) (m : ℕ) :
    (pathSet f).ExtendsBits (Descriptive.Tree.initialSegment f m) :=
  Set.extendsBits_iff_getElem.2 fun _ _ => by simp [Descriptive.Tree.initialSegment_def]

/-- A binary sequence `f` is an infinite path through `{w : List Bool | X.ExtendsBits w}` iff
`pathSet f = X`. -/
@[simp]
theorem isPath_setOf_extendsBits_iff {X : Set ℕ} {f : ℕ → Bool} :
    IsPath f {w : List Bool | X.ExtendsBits w} ↔ pathSet f = X := by
  constructor
  · intro hf
    refine Set.ext fun n => ?_
    have h := (isPath_iff.1 hf (n + 1)).mem_iff_getElem (z := n) (by simp)
    rw [Descriptive.Tree.getElem_initialSegment] at h
    simpa [mem_pathSet_iff] using h.symm
  · rintro rfl
    exact isPath_iff.2 (extendsBits_pathSet_initialSegment f)

/-- The prefix tree `{w : List Bool | X.ExtendsBits w}` of any set `X : Set ℕ` is an infinite
binary tree. -/
@[simp]
theorem isInfiniteBinaryTree_setOf_extendsBits (X : Set ℕ) :
    IsInfiniteBinaryTree {w : List Bool | X.ExtendsBits w} := by
  classical
  have hpath : IsPath (fun n => decide (n ∈ X)) {w : List Bool | X.ExtendsBits w} :=
    isPath_setOf_extendsBits_iff.2 (Set.ext fun _ => by simp)
  exact isInfiniteTree_iff.2
    ⟨isTree_iff.2 fun _ _ h => Set.ExtendsBits.of_prefix h (List.prefix_append _ _),
     hpath.infinite⟩

/-- Uniform single-oracle program computing the encoded binary prefix tree
`{w : List Bool | X.ExtendsBits w}` from `X.oracle`. -/
theorem exists_code_computesCharFun_encodeTree_extendsBits :
    ∃ Φ : TauCeti.Oracle.Single.Code, ∀ X : Set ℕ,
      TauCeti.Oracle.Single.ComputesCharFun X.oracle Φ
        (encodeTree {w : List Bool | X.ExtendsBits w}) := by
  let g : ℕ × ℕ × List ℕ → ℕ := fun q =>
    ((Encodable.decode₂ (List Bool) q.1).elim false fun w =>
      decide (w <+: q.2.2.map (· == 1))).toNat
  have hmap : Primrec fun p : (ℕ × ℕ × List ℕ) × List Bool => p.1.2.2.map (· == 1) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to₂
  have htest : Primrec₂ fun (q : ℕ × ℕ × List ℕ) (w : List Bool) =>
      decide (w <+: q.2.2.map (· == 1)) :=
    (List.primrecRel_isPrefix.comp Primrec.snd hmap).decide.to₂
  have hg : Primrec g :=
    (Primrec.bool_toNat.comp <|
      Primrec.option_casesOn (Primrec.decode₂.comp Primrec.fst) (Primrec.const false) htest).of_eq
      fun q => by cases hd : Encodable.decode₂ (List Bool) q.1 <;> simp [g, hd]
  obtain ⟨ca, hca⟩ := TauCeti.Oracle.Single.Code.exists_code_answers_apply hg
  obtain ⟨cp, hcp⟩ := TauCeti.Oracle.Single.Code.exists_code_of_computable (g := fun n =>
    Nat.pair n ((Encodable.decode₂ (List Bool) n).elim 0 List.length)) <|
    Primrec.to_comp <| Primrec₂.natPair.comp Primrec.id <|
      (Primrec.option_casesOn Primrec.decode₂ (Primrec.const 0)
        (Primrec.list_length.comp Primrec.snd).to₂).of_eq
        fun n => by cases Encodable.decode₂ (List Bool) n <;> simp
  refine ⟨.comp ca cp, fun X => TauCeti.Oracle.Single.computesCharFun_iff.2 (funext fun n => ?_)⟩
  classical
  rw [Set.oracle_eq_indicator X, TauCeti.Oracle.Single.Code.eval_comp, hcp, PFun.some_bind, hca,
    Set.oracle_apply, Set.indicator_apply]
  simp only [Part.some_inj]
  cases hd : Encodable.decode₂ (List Bool) n with
  | none =>
    have hnot : n ∉ encodeTree {w : List Bool | X.ExtendsBits w} := by
      rw [mem_encodeTree_iff]
      rintro ⟨w, -, rfl⟩
      simp [Encodable.decode₂_encode] at hd
    simp [g, hd, hnot]
  | some w =>
    have hw : Encodable.encode w = n := Encodable.decode₂_eq_some.1 hd
    have hmem_iff : n ∈ encodeTree {v : List Bool | X.ExtendsBits v} ↔ X.ExtendsBits w := by
      rw [← hw, encode_mem_encodeTree_iff]; rfl
    have hbits : ((List.range w.length).map (X.indicator 1)).map (· == 1) =
        (List.range w.length).map fun z => decide (z ∈ X) := by
      rw [List.map_map]
      refine List.map_congr_left fun z _ => ?_
      by_cases hz : z ∈ X <;> simp [hz]
    have hiff : w <+: (List.range w.length).map (fun z => decide (z ∈ X)) ↔ X.ExtendsBits w :=
      ⟨(X.extendsBits_map_range _).of_prefix, fun h => h.prefix_map_range le_rfl⟩
    by_cases hExt : X.ExtendsBits w <;> simp [g, hd, hbits, hiff, hmem_iff, hExt]

end LeftmostPathAndKleeneBasis

end TauCeti.SecondOrderArithmetic
