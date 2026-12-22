/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections
import TauCeti.Order.KonigLemma

/-!
# Trees, König's lemma, and Kleene's basis theorem for `ω`-models

This file develops external trees of finite sequences on an arbitrary type `α` as subsets of
`List α` belonging to Mathlib's `Descriptive.tree α`, together with finite branching, infinite
paths, `Encodable`-based encodings as subsets of `ℕ`, König's lemma for finitely branching trees,
and the relativized Kleene basis theorem for binary trees.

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
* `TauCeti.SecondOrderArithmetic.IsExtendable`, `leftmostPrefix`, `leftmostPath`: extendable nodes
  of a tree, and the greedy binary sequence and its finite prefixes (giving the leftmost infinite
  path when the binary tree is infinite).

## Main results

* `TauCeti.SecondOrderArithmetic.turingReducible_pathSet_iff_computableIn`: `pathSet f` is Turing
  reducible to `P` iff `f` is computable in `P`.
* `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isPath_of_isFinitelyBranching`: König's
  lemma for finitely branching trees, with equivalence and finite-alphabet corollaries.
* `TauCeti.SecondOrderArithmetic.IsInfiniteTree.isPath_leftmostPath`: the leftmost sequence of an
  infinite binary tree is an infinite path through it.
* `TauCeti.SecondOrderArithmetic.isPi_one_isExtendable`: extendability in an `X`-computable binary
  tree is `Π⁰₁(X)`.
* `TauCeti.SecondOrderArithmetic.computableIn_jump_leftmostPath`,
  `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isPath_turingReducible_jump`: relativized
  Kleene's basis theorem—every infinite `X`-computable binary tree has an `X'`-computable leftmost
  path.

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
    (n : ℕ) : {σ ∈ T | σ.length ≤ n}.Finite := by
  refine ((Finset.range (n + 1)).finite_toSet.biUnion
    fun k _ => hfin.finite_length hT k).subset ?_
  rintro σ ⟨hσ, hlen⟩
  exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)) ⟨hσ, rfl⟩

/-- Every infinite finitely branching tree contains a node of every length. -/
theorem IsInfiniteTree.exists_length (hT : IsInfiniteTree T) (hfin : IsFinitelyBranching T)
    (n : ℕ) : ∃ σ ∈ T, σ.length = n := by
  have ⟨τ, hτT, hτlen⟩ : ∃ τ ∈ T, ¬ τ.length ≤ n := by
    by_contra! h
    exact hT.infinite ((hfin.finite_length_le hT.isTree n).subset fun τ hτ => ⟨hτ, h τ hτ⟩)
  exact ⟨τ.take n, hT.isTree.take_mem hτT n, List.length_take_of_le (Nat.le_of_not_ge hτlen)⟩

/-- An infinite path `f : ℕ → α` through a tree `T ⊆ List α`. -/
def IsPath (f : ℕ → α) (T : Set (List α)) : Prop :=
  ∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T

theorem isPath_iff {f : ℕ → α} :
    IsPath f T ↔ ∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T :=
  (Iff.rfl)

/-- Every finite prefix of an infinite path lies in the tree. -/
theorem IsPath.mem {f : ℕ → α} (hf : IsPath f T) (n : ℕ) :
    List.ofFn (fun i : Fin n => f i) ∈ T :=
  hf n

/-- Any set of finite sequences containing an infinite path is infinite. -/
theorem IsPath.infinite {f : ℕ → α} (hf : IsPath f T) : T.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => List.ofFn (fun i : Fin n => f i)) ?_ hf
  intro m n h
  simpa using congrArg List.length h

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
  have heq : List.ofFn (fun i : Fin n => f i) = g n := by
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
    (n : ℕ) : IsExtendable T (List.ofFn (fun i : Fin n => f i)) := by
  intro m
  refine ⟨List.ofFn (fun i : Fin m => f (n + i)), by simp, ?_⟩
  have heq : List.ofFn (fun i : Fin n => f i) ++ List.ofFn (fun i : Fin m => f (n + i)) =
      List.ofFn (fun i : Fin (n + m) => f i) := by
    rw [List.ofFn_add]
    rfl
  rw [heq]
  exact hf (n + m)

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
theorem leftmostPrefix_eq_ofFn (T : Set (List Bool)) (n : ℕ) :
    leftmostPrefix T n = List.ofFn (fun i : Fin n => leftmostPath T i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [leftmostPrefix_succ, ih, List.ofFn_succ', List.concat_eq_append]
    rfl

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
  rw [← leftmostPrefix_eq_ofFn]
  exact (hT.isExtendable_leftmostPrefix n).mem

/-- At the first coordinate where `leftmostPath T` differs from another infinite path `g` of `T`,
it takes the smaller value (`false ≤ true`). -/
theorem leftmostPath_le_of_isPath {T : Set (List Bool)} {g : ℕ → Bool} (hg : IsPath g T) {n : ℕ}
    (hpre : ∀ i < n, leftmostPath T i = g i) : leftmostPath T n ≤ g n := by
  cases hg_n : g n with
  | true => exact Bool.le_true _
  | false =>
    have hext : IsExtendable T (List.ofFn (fun i : Fin (n + 1) => g i)) :=
      IsExtendable.of_isPath hg (n + 1)
    have hprefix : List.ofFn (fun i : Fin (n + 1) => g i) = leftmostPrefix T n ++ [false] := by
      rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last, hg_n, leftmostPrefix_eq_ofFn]
      congr 2
      exact funext fun i => (hpre i i.isLt).symm
    rw [hprefix] at hext
    rw [(leftmostPath_eq_false_iff T n).mpr hext]

/-- Extendability in an `X`-computable binary tree is a `Π⁰₁(X)` predicate. -/
theorem isPi_one_isExtendable {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    TauCeti.ArithmeticalHierarchy.IsPi X 1 (IsExtendable T) := by
  have hmem : TauCeti.ArithmeticalHierarchy.IsSigma X 0 (· ∈ T) :=
    ((TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.mpr hTc).preimage
      Primrec.encode.computableIn).of_eq fun _ => encode_mem_encodeTree_iff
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
      constructor
      · rintro ⟨i, hi, hT⟩
        have hget : (List.allBoolLists p.2).getD i [] = (List.allBoolLists p.2)[i]'hi := by
          simp [List.getD_eq_getElem?_getD, hi]
        refine ⟨(List.allBoolLists p.2)[i]'hi, ?_, hget ▸ hT⟩
        exact List.mem_allBoolLists.mp (List.getElem_mem hi)
      · rintro ⟨τ, hlen, hT⟩
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (List.mem_allBoolLists.mpr hlen)
        refine ⟨i, hi, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
        exact hT
  exact TauCeti.ArithmeticalHierarchy.isPi_succ_iff.mpr ⟨_, hmat, fun _ => isExtendable_iff⟩

private theorem exists_computableIn_jump_isExtendable {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ∃ d : List Bool → Bool, ComputableIn {X.jump.oracle} d ∧
      ∀ σ, d σ = true ↔ IsExtendable T σ :=
  TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.mp
    (TauCeti.ArithmeticalHierarchy.isDelta_two_iff_isSigma_zero_jump.mp
      (isPi_one_isExtendable hTc).delta_succ)

private theorem not_decide_eq_leftmostPath {T : Set (List Bool)} {d : List Bool → Bool}
    (hdeq : ∀ σ, d σ = true ↔ IsExtendable T σ) (n : ℕ) :
    (!(d (leftmostPrefix T n ++ [false]))) = leftmostPath T n := by
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff, hdeq, leftmostPath_eq_true_iff]

/-- The sequence of greedy prefixes `leftmostPrefix T` of an `X`-computable binary tree (which
are the prefixes of its leftmost infinite path when `T` is infinite) is computable in the Turing
jump `X'`. -/
theorem computableIn_jump_leftmostPrefix {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ComputableIn {X.jump.oracle} (leftmostPrefix T) := by
  obtain ⟨d, hd, hdeq⟩ := exists_computableIn_jump_isExtendable hTc
  have hbit : ComputableIn {X.jump.oracle} fun σ : List Bool => !(d (σ ++ [false])) :=
    Primrec.not.computableIn.comp
      (hd.comp ((Primrec.list_concat.comp Primrec.id (Primrec.const false)).computableIn))
  have hstep : ComputableIn₂ {X.jump.oracle} fun (_ : ℕ) (p : ℕ × List Bool) =>
      p.2 ++ [!(d (p.2 ++ [false]))] :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hbit.comp (ComputableIn.snd.comp ComputableIn.snd)))
  have hrec : ∀ n, Nat.rec (motive := fun _ => List Bool) []
      (fun _ b => b ++ [!(d (b ++ [false]))]) n = leftmostPrefix T n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only
      rw [ih, not_decide_eq_leftmostPath hdeq n, leftmostPrefix_succ]
  exact (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const ([] : List Bool)) hstep).of_eq
    fun n => congrArg Part.some (hrec n)

/-- The greedy sequence `leftmostPath T` of an `X`-computable binary tree (which is its leftmost
infinite path when `T` is infinite) is computable in the Turing jump `X'`. -/
theorem computableIn_jump_leftmostPath {X : Set ℕ} {T : Set (List Bool)}
    (hTc : TuringReducible (encodeTree T).oracle X.oracle) :
    ComputableIn {X.jump.oracle} (leftmostPath T) := by
  obtain ⟨d, hd, hdeq⟩ := exists_computableIn_jump_isExtendable hTc
  have hpre := computableIn_jump_leftmostPrefix hTc
  have hcomp : ComputableIn {X.jump.oracle} fun n : ℕ =>
      !(d (leftmostPrefix T n ++ [false])) :=
    Primrec.not.computableIn.comp
      (hd.comp ((Primrec.list_concat.comp Primrec.id (Primrec.const false)).computableIn.comp hpre))
  exact hcomp.of_eq fun n => congrArg Part.some (not_decide_eq_leftmostPath hdeq n)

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

end LeftmostPathAndKleeneBasis

end TauCeti.SecondOrderArithmetic
