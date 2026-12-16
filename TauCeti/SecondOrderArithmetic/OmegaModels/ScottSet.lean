/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
import Mathlib.Data.Fintype.Pi

/-!
# Trees on finite alphabets and Scott sets

A **tree** `T : Set (List α)` is a set of finite sequences closed downward under prefixes,
expressed as membership in Mathlib's `Descriptive.tree α`. We develop the basic tree predicates
(`IsTree`, `IsInfiniteTree`, `IsFinitelyBranching`, `IsPath`), tree encodings into `ℕ` via
`Encodable.encode`, the level-existence characterization of infinite trees on a finite
alphabet, and König's lemma for finitely branching infinite trees
(`IsInfiniteTree.exists_isPath_of_isFinitelyBranching`).

A **Scott set** is a Turing ideal `S : Set (Set ℕ)` such that every infinite binary tree whose
encoding belongs to `S` has an infinite path whose coded set `pathSet f = {n | f n = true}`
belongs to `S`. Equivalently, Scott sets are the second-order parts of `ω`-models of `WKL₀`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsTree`, `IsInfiniteTree`, `IsFinitelyBranching`, `IsPath`,
  `encodeTree`, `pathSet`: prefix-closed trees of lists, infinite paths, and encodings in `ℕ`.
* `TauCeti.SecondOrderArithmetic.IsBinaryTree`, `IsInfiniteBinaryTree`, `IsNatPath`,
  `encodeNatTree`: specializations to `Bool` and `ℕ`.
* `TauCeti.SecondOrderArithmetic.IsScottSet`: Turing ideals closed under paths through coded
  infinite binary trees.

## Main results

* `TauCeti.SecondOrderArithmetic.IsTree.infinite_iff_forall_exists_length`: on a finite alphabet, a
  tree is infinite if and only if it has nodes of every length.
* `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isPath_of_isFinitelyBranching`,
  `TauCeti.SecondOrderArithmetic.IsInfiniteTree.exists_isPath_of_finite`: König's lemma for
  finitely branching infinite trees.
* `TauCeti.SecondOrderArithmetic.isScottSet_univ`: `Set.univ` is a Scott set.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §4.6.3.
-/

public section

namespace TauCeti.SecondOrderArithmetic

/-! ### Trees and paths -/

/-- A **tree** on `α` represented via `List α`, defined as membership in Mathlib's
`Descriptive.tree α` (downward closure under prefix). -/
def IsTree {α : Type*} (T : Set (List α)) : Prop :=
  T ∈ Descriptive.tree α

/-- An infinite tree on `α`. -/
def IsInfiniteTree {α : Type*} (T : Set (List α)) : Prop :=
  IsTree T ∧ T.Infinite

/-- A tree `T ⊆ List α` is finitely branching if each node has finitely many immediate children. -/
def IsFinitelyBranching {α : Type*} (T : Set (List α)) : Prop :=
  ∀ σ ∈ T, {a : α | σ ++ [a] ∈ T}.Finite

/-- An infinite path `f : ℕ → α` through a tree `T ⊆ List α`. -/
def IsPath {α : Type*} (f : ℕ → α) (T : Set (List α)) : Prop :=
  ∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T

/-- Encode a tree `T ⊆ List α` as a subset of `ℕ` via `Encodable.encode`. -/
def encodeTree {α : Type*} [Encodable α] (T : Set (List α)) : Set ℕ :=
  Encodable.encode '' T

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

/-- Code an infinite path `f : ℕ → Bool` as `{n | f n = true}`. -/
def pathSet (f : ℕ → Bool) : Set ℕ :=
  {n | f n = true}

/-- Unfolding lemma for `IsTree`. -/
theorem isTree_iff {α : Type*} {T : Set (List α)} :
    IsTree T ↔ ∀ ⦃x : List α⦄ ⦃a : α⦄, x ++ [a] ∈ T → x ∈ T :=
  Iff.rfl

/-- Unfolding lemma for `IsInfiniteTree`. -/
theorem isInfiniteTree_iff {α : Type*} {T : Set (List α)} :
    IsInfiniteTree T ↔ IsTree T ∧ T.Infinite :=
  Iff.rfl

/-- An infinite tree is a tree. -/
theorem IsInfiniteTree.isTree {α : Type*} {T : Set (List α)} (hT : IsInfiniteTree T) :
    IsTree T :=
  (isInfiniteTree_iff.1 hT).1

/-- An infinite tree is infinite. -/
theorem IsInfiniteTree.infinite {α : Type*} {T : Set (List α)} (hT : IsInfiniteTree T) :
    T.Infinite :=
  (isInfiniteTree_iff.1 hT).2

/-- Unfolding lemma for `IsFinitelyBranching`. -/
theorem isFinitelyBranching_iff {α : Type*} {T : Set (List α)} :
    IsFinitelyBranching T ↔ ∀ σ ∈ T, {a : α | σ ++ [a] ∈ T}.Finite :=
  Iff.rfl

/-- Unfolding lemma for `IsPath`. -/
theorem isPath_iff {α : Type*} {f : ℕ → α} {T : Set (List α)} :
    IsPath f T ↔ ∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T :=
  Iff.rfl

/-- Membership in `encodeTree T` unfolds to image under `Encodable.encode`. -/
theorem mem_encodeTree {α : Type*} [Encodable α] {T : Set (List α)} {n : ℕ} :
    n ∈ encodeTree T ↔ ∃ σ ∈ T, Encodable.encode σ = n :=
  Iff.rfl

/-- The code of a finite sequence lies in `encodeTree T` if and only if the sequence lies in `T`. -/
@[simp]
theorem encode_mem_encodeTree_iff {α : Type*} [Encodable α] {T : Set (List α)} {σ : List α} :
    Encodable.encode σ ∈ encodeTree T ↔ σ ∈ T :=
  Encodable.encode_injective.mem_set_image

/-- Membership in `pathSet f` means `f n = true`. -/
@[simp]
theorem mem_pathSet {f : ℕ → Bool} {n : ℕ} : n ∈ pathSet f ↔ f n = true :=
  Iff.rfl

namespace IsTree

variable {α : Type*} {T : Set (List α)}

/-- A tree is closed under removing any suffix. -/
theorem mem_of_append (hT : IsTree T) {σ τ : List α} (h : σ ++ τ ∈ T) : σ ∈ T :=
  Descriptive.Tree.mem_of_append (T := ⟨T, hT⟩) h

/-- A tree is downward closed under list prefixes. -/
theorem mem_of_prefix (hT : IsTree T) {σ τ : List α} (h' : σ <+: τ) (h : τ ∈ T) : σ ∈ T :=
  Descriptive.Tree.mem_of_prefix (T := ⟨T, hT⟩) h' h

/-- Every initial segment `σ.take n` of a node `σ ∈ T` belongs to `T`. -/
theorem take_mem (hT : IsTree T) {σ : List α} (h : σ ∈ T) (n : ℕ) : σ.take n ∈ T :=
  hT.mem_of_prefix (σ.take_prefix n) h

/-- A nonempty tree contains the root `[]`. -/
theorem nil_mem_of_nonempty (hT : IsTree T) (hne : T.Nonempty) : [] ∈ T :=
  let ⟨σ, hσ⟩ := hne
  hT.mem_of_prefix σ.nil_prefix hσ

/-- The residual tree `{τ | σ ++ τ ∈ T}` above a node `σ` is a tree. -/
theorem subAt (hT : IsTree T) (σ : List α) : IsTree {τ : List α | σ ++ τ ∈ T} :=
  (Descriptive.Tree.subAt ⟨T, hT⟩ σ).property

/-- On a finite alphabet, a tree is infinite if and only if it contains nodes of every length. -/
theorem infinite_iff_forall_exists_length [Finite α] (hT : IsTree T) :
    T.Infinite ↔ ∀ n : ℕ, ∃ σ ∈ T, σ.length = n := by
  constructor
  · intro hinf n
    by_contra! hlen
    have hlt : ∀ σ ∈ T, σ.length < n := fun σ hσ =>
      lt_of_not_ge fun hn => hlen (σ.take n) (hT.take_mem hσ n) (List.length_take_of_le hn)
    have hsub : T ⊆ ⋃ k ∈ {k : ℕ | k < n},
        List.ofFn '' Set.pi Set.univ (fun _ : Fin k => (Set.univ : Set α)) := by
      intro σ hσ
      refine Set.mem_iUnion₂.2 ⟨σ.length, hlt σ hσ, fun i => σ[i], fun _ _ => Set.mem_univ _, ?_⟩
      simp
    exact hinf (((Set.finite_lt_nat n).biUnion fun k _ =>
      (Set.Finite.pi fun _ : Fin k => Set.finite_univ).image List.ofFn).subset hsub)
  · intro hlen hfin
    have hsurj : List.length '' T = Set.univ := by
      ext n
      simpa using hlen n
    exact Set.infinite_univ (hsurj ▸ hfin.image List.length)

/-- On a finite alphabet, `σ` has infinitely many extensions in `T` if and only if `σ` has
extensions of every length in `T`. -/
theorem infinite_extensions_iff_forall_exists_length [Finite α] (hT : IsTree T) (σ : List α) :
    {τ : List α | σ ++ τ ∈ T}.Infinite ↔ ∀ n : ℕ, ∃ τ : List α, τ.length = n ∧ σ ++ τ ∈ T := by
  simpa [and_comm] using (hT.subAt σ).infinite_iff_forall_exists_length

/-- In a finitely branching tree, if `σ` has infinitely many extensions, then some immediate child
`σ ++ [a]` also has infinitely many extensions. -/
theorem exists_infinite_extensions_concat (hT : IsTree T) (hfb : IsFinitelyBranching T)
    {σ : List α} (hσ : {τ : List α | σ ++ τ ∈ T}.Infinite) :
    ∃ a : α, {τ : List α | (σ ++ [a]) ++ τ ∈ T}.Infinite := by
  by_contra! hno
  obtain ⟨τ₀, hτ₀⟩ := hσ.nonempty
  have hσ_mem : σ ∈ T := hT.mem_of_append hτ₀
  have hsub : {τ : List α | σ ++ τ ∈ T} ⊆
      {[]} ∪ ⋃ a ∈ {a : α | σ ++ [a] ∈ T}, (a :: ·) '' {τ : List α | (σ ++ [a]) ++ τ ∈ T} := by
    rintro (_ | ⟨a, τ⟩) hτ
    · exact Or.inl rfl
    · have ha : σ ++ [a] ∈ T := hT.mem_of_append (by simpa [List.append_assoc] using hτ)
      exact Or.inr <| Set.mem_iUnion₂.2 ⟨a, ha, τ, by simpa [List.append_assoc] using hτ, rfl⟩
  have hfin : ({τ : List α | σ ++ τ ∈ T}).Finite :=
    ((Set.finite_singleton []).union
      ((hfb σ hσ_mem).biUnion fun a _ => (hno a).image _)).subset hsub
  exact hσ hfin

end IsTree

/-- Every tree on a finite alphabet is finitely branching. -/
theorem isFinitelyBranching_of_finite {α : Type*} [Finite α] (T : Set (List α)) :
    IsFinitelyBranching T :=
  fun _ _ => Set.toFinite _

/-- The full set `Set.univ : Set (List α)` is a tree. -/
theorem isTree_univ (α : Type*) : IsTree (Set.univ : Set (List α)) :=
  fun _ _ _ => Set.mem_univ _

/-- Over a nonempty alphabet, `Set.univ : Set (List α)` is an infinite tree. -/
theorem isInfiniteTree_univ (α : Type*) [Nonempty α] :
    IsInfiniteTree (Set.univ : Set (List α)) := by
  refine ⟨isTree_univ α, ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact Set.infinite_of_injective_forall_mem
    (fun n m h => by simpa using congrArg List.length h)
    fun n => Set.mem_univ (List.replicate n a)

/-- Every sequence is a path through `Set.univ`. -/
theorem isPath_univ {α : Type*} (f : ℕ → α) : IsPath f Set.univ :=
  fun _ => Set.mem_univ _

/-- **König's lemma for finitely branching trees**: every infinite finitely branching tree admits an
infinite path. -/
theorem IsInfiniteTree.exists_isPath_of_isFinitelyBranching {α : Type*} {T : Set (List α)}
    (hT : IsInfiniteTree T) (hfb : IsFinitelyBranching T) :
    ∃ f : ℕ → α, IsPath f T := by
  let step : {σ : List α // {τ : List α | σ ++ τ ∈ T}.Infinite} →
      {σ : List α // {τ : List α | σ ++ τ ∈ T}.Infinite} :=
    fun σ => ⟨σ.val ++ [(hT.1.exists_infinite_extensions_concat hfb σ.property).choose],
      (hT.1.exists_infinite_extensions_concat hfb σ.property).choose_spec⟩
  let p : ℕ → {σ : List α // {τ : List α | σ ++ τ ∈ T}.Infinite} :=
    Nat.rec ⟨[], by simpa using hT.2⟩ fun _ => step
  let f : ℕ → α := fun n => (hT.1.exists_infinite_extensions_concat hfb (p n).property).choose
  have hp : ∀ n, (p n).val = List.ofFn (fun i : Fin n => f i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [p, step, ih, List.ofFn_succ', List.concat_eq_append, f, Fin.val_castSucc,
        Fin.val_last]
  refine ⟨f, fun n => ?_⟩
  obtain ⟨τ, hτ⟩ := (p n).property.nonempty
  rw [← hp n]
  exact hT.1.mem_of_append hτ

/-- Every infinite tree on a finite alphabet admits an infinite path. -/
theorem IsInfiniteTree.exists_isPath_of_finite {α : Type*} [Finite α] {T : Set (List α)}
    (hT : IsInfiniteTree T) : ∃ f : ℕ → α, IsPath f T :=
  hT.exists_isPath_of_isFinitelyBranching (isFinitelyBranching_of_finite T)

/-! ### Scott sets -/

/-- A **Scott set**: a Turing ideal closed under infinite paths through coded infinite binary
trees [S, VIII.2; DM, 4.6.3]. -/
structure IsScottSet (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- Every infinite binary tree coded in `S` has an infinite path coded in `S`. -/
  has_path : ∀ T : Set (List Bool), IsInfiniteBinaryTree T → encodeTree T ∈ S →
    ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S

/-- The full powerset `Set.univ` of `ℕ` is a Scott set. -/
theorem isScottSet_univ : IsScottSet Set.univ where
  toIsTuringIdeal := isTuringIdeal_univ
  has_path _ hT _ :=
    let ⟨f, hf⟩ := hT.exists_isPath_of_finite
    ⟨f, hf, Set.mem_univ _⟩

end TauCeti.SecondOrderArithmetic
