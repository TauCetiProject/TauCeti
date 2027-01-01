/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.Tree
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Bodies of descriptive trees, strict extension and the tree representation of analytic sets

For a descriptive tree `T : Descriptive.tree A`, the **body** `Descriptive.Tree.body T` is the set
of infinite branches `x : ℕ → A`, the sequences all of whose initial segments
`Descriptive.Tree.initialSegment x n` lie in `T`.

A tree is well-founded (`Descriptive.Tree.IsWellFounded`, defined through immediate extension in
`TauCeti.SetTheory.Descriptive.Tree`) exactly when its body is empty, and exactly when **strict
extension** `Descriptive.Tree.StrictExt T` (also defined there) is well-founded on its nodes; no
finiteness of the branching is needed.

For a discrete alphabet the body of a tree is closed in `ℕ → A`, and the body of the tree of
initial segments of the points of a set `C` is the closure of `C`, so every closed subset of
`ℕ → A` is a body. Consequently every analytic subset of Cantor space `ℕ → Bool` is the projection
of the body of a tree on `Bool × ℕ`.

## Main definitions

* `Descriptive.Tree.initialSegment x n`: the list of the first `n` values of `x : ℕ → A`.
* `Descriptive.Tree.IsBranch T x` and `Descriptive.Tree.body T`: infinite branches and the body.
* `Descriptive.Tree.initialSegmentTree C`: the tree of initial segments of the points of `C`.

## Main results

* `Descriptive.Tree.body_eq_univ_iff`: over a nonempty alphabet, only the full tree has every
  sequence as a branch.
* `Descriptive.Tree.isWellFounded_iff_body_eq_empty` and
  `Descriptive.Tree.wellFounded_strictExt_iff`: a tree is well-founded iff its body is empty iff
  strict extension is well-founded on its nodes.
* `Descriptive.Tree.isClosed_setOf_initialSegment_mem`, `Descriptive.Tree.isClosed_body` and
  `Descriptive.Tree.body_initialSegmentTree`: level sets and bodies are closed, and the body of the
  tree of initial segments of a set is its closure.
* `Descriptive.Tree.nonempty_iInter_body_of_antitone_infinite` and
  `Descriptive.Tree.nonempty_body_of_infinite`: over a finite alphabet, an antitone sequence of
  infinite trees has a common infinite branch, and in particular every infinite tree has an
  infinite branch.
* `MeasureTheory.exists_tree_of_analyticSet_cantor`: the tree representation of analytic subsets
  of Cantor space.

## References

* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Sections 2.A, 2.B, 2.E and 25.A.
* David Marker, *Lectures on infinitary model theory*, Chapter 9.
* The names and statements of `initialSegment`, `IsBranch` and `body` are those of
  [Mathlib PR 41946](https://github.com/leanprover-community/mathlib4/pull/41946).
-/

public section

universe u

open Filter Function Set Topology

namespace Descriptive.Tree

variable {A : Type u} {S T : tree A}

/-! ### Initial segments, branches and bodies -/

/-- The list of the first `n` values of an infinite sequence. -/
def initialSegment (x : ℕ → A) (n : ℕ) : List A :=
  List.ofFn fun i : Fin n ↦ x i

/-- Unfolding lemma for `Descriptive.Tree.initialSegment`. -/
theorem initialSegment_def (x : ℕ → A) (n : ℕ) :
    initialSegment x n = List.ofFn fun i : Fin n ↦ x i :=
  (rfl)

@[simp] lemma initialSegment_zero (x : ℕ → A) : initialSegment x 0 = [] := by
  rfl

@[simp] lemma length_initialSegment (x : ℕ → A) (n : ℕ) : (initialSegment x n).length = n := by
  simp [initialSegment]

/-- Indexing into an initial segment returns the corresponding coordinate of the sequence. -/
@[simp]
theorem getElem_initialSegment (x : ℕ → A) (n : ℕ) {i : ℕ} (h : i < (initialSegment x n).length) :
    (initialSegment x n)[i] = x i := by
  simp [initialSegment]

/-- An initial segment of `x` is the image of `List.range n` under `x`. -/
theorem initialSegment_eq_range_map (x : ℕ → A) (n : ℕ) :
    initialSegment x n = (List.range n).map x :=
  List.ext_getElem (by simp) fun i _ _ => by simp

/-- Passing from length `n` to length `n + 1` appends the next coordinate. -/
lemma initialSegment_succ (x : ℕ → A) (n : ℕ) :
    initialSegment x (n + 1) = initialSegment x n ++ [x n] := by
  simpa [initialSegment] using List.ofFn_succ' (fun i : Fin (n + 1) ↦ x i)

/-- Applying a map to a sequence maps its initial segments pointwise. -/
@[simp]
theorem initialSegment_comp {B : Type*} (f : B → A) (x : ℕ → B) (n : ℕ) :
    initialSegment (f ∘ x) n = (initialSegment x n).map f := by
  simp [initialSegment_def, List.map_ofFn, Function.comp_def]

/-- A nonempty initial segment splits into its first entry and the initial segment of the tail. -/
theorem initialSegment_succ' (x : ℕ → A) (n : ℕ) :
    initialSegment x (n + 1) = x 0 :: initialSegment (fun k => x (k + 1)) n := by
  simp [initialSegment_def, List.ofFn_succ]

/-- Shorter initial segments are prefixes of longer ones. -/
theorem initialSegment_prefix_initialSegment (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    initialSegment x m <+: initialSegment x n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (initialSegment_succ x n ▸ List.prefix_append _ _)

/-- Two sequences have the same initial segment of length `n` iff they agree below `n`. -/
theorem initialSegment_eq_initialSegment_iff {x y : ℕ → A} {n : ℕ} :
    initialSegment x n = initialSegment y n ↔ ∀ i < n, x i = y i := by
  simp only [initialSegment, List.ofFn_inj, funext_iff, Fin.forall_iff]

/-- Taking a window of length `k` starting at `m` from an initial segment of length at least
`m + k` returns the shifted entries of the sequence. -/
theorem take_drop_initialSegment (x : ℕ → A) {m k n : ℕ} (h : m + k ≤ n) :
    ((initialSegment x n).drop m).take k = List.ofFn fun i : Fin k ↦ x (m + i) := by
  apply List.ext_getElem
  · simp; omega
  · intro t ht1 ht2
    simp [initialSegment_def]

/-- An infinite sequence is a branch when every finite initial segment belongs to the tree. -/
def IsBranch (T : tree A) (x : ℕ → A) : Prop :=
  ∀ n, initialSegment x n ∈ T

/-- Unfolding lemma for `Descriptive.Tree.IsBranch`. -/
theorem isBranch_iff {x : ℕ → A} : IsBranch T x ↔ ∀ n, initialSegment x n ∈ T :=
  Iff.rfl

/-- A tree with an infinite branch is infinite. -/
theorem IsBranch.infinite {x : ℕ → A} (hx : IsBranch T x) : (T : Set (List A)).Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := initialSegment x)
    (fun _ _ h => by simpa using congrArg List.length h)
    hx

/-- The body of a tree is the set of all its infinite branches. -/
def body (T : tree A) : Set (ℕ → A) :=
  {x | IsBranch T x}

@[simp] lemma mem_body {x : ℕ → A} : x ∈ body T ↔ ∀ n, initialSegment x n ∈ T :=
  Iff.rfl

/-- A branch forces the root to belong to the tree. -/
lemma nil_mem_of_isBranch {x : ℕ → A} (hx : IsBranch T x) : [] ∈ T := by
  simpa using hx 0

/-- Inclusion of trees induces inclusion of their bodies. -/
@[gcongr] lemma body_mono (h : S ≤ T) : body S ⊆ body T := by
  intro x hx n
  exact h (hx n)

/-- The empty tree has empty body. -/
@[simp]
theorem body_bot : body (⊥ : tree A) = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => nil_mem_of_isBranch hx

/-- Every infinite sequence is a branch of the full tree. -/
@[simp]
theorem body_top : body (⊤ : tree A) = Set.univ := by
  ext x
  simp

/-- A tree is well-founded exactly when it has no infinite branch. -/
theorem isWellFounded_iff_body_eq_empty : IsWellFounded T ↔ body T = ∅ := by
  rw [isWellFounded_iff_forall_exists_notMem, eq_empty_iff_forall_notMem]
  simp only [mem_body, not_forall]
  rfl

/-- A tree is ill-founded exactly when it has an infinite branch. -/
theorem not_isWellFounded_iff_exists_mem_body : ¬ IsWellFounded T ↔ ∃ x, x ∈ body T := by
  simp only [not_isWellFounded_iff, mem_body, initialSegment_def]

/-- Over a nonempty alphabet, the full tree is the only tree of which every sequence is a
branch. -/
@[simp]
theorem body_eq_univ_iff [Nonempty A] : body T = Set.univ ↔ T = ⊤ := by
  refine ⟨fun h => top_le_iff.1 fun l _ => ?_, fun h => h ▸ body_top⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  have hx : (fun i => l.getD i a) ∈ body T := h ▸ Set.mem_univ _
  have hl : initialSegment (fun i => l.getD i a) l.length = l :=
    List.ext_getElem (by simp) fun i _ hi => by simp [hi]
  have h := mem_body.1 hx l.length
  rwa [hl] at h

/-- The full tree on `A` is well-founded if and only if `A` is empty. -/
@[simp]
theorem isWellFounded_top_iff : IsWellFounded (⊤ : tree A) ↔ IsEmpty A := by
  rw [isWellFounded_iff_body_eq_empty, body_top, Set.univ_eq_empty_iff, isEmpty_fun]
  exact and_iff_right inferInstance

/-- The body of a tree is the intersection of the sets of sequences with a given initial segment
in the tree. -/
theorem body_eq_iInter (T : tree A) : body T = ⋂ n, {x | initialSegment x n ∈ T} := by
  ext x
  simp

/-- Over a discrete alphabet, the set of sequences whose length-`n` initial segment lies in `T` is
closed. -/
theorem isClosed_setOf_initialSegment_mem [TopologicalSpace A] [DiscreteTopology A]
    (T : tree A) (n : ℕ) : IsClosed {x : ℕ → A | initialSegment x n ∈ T} :=
  (isClosed_discrete {v : Fin n → A | List.ofFn v ∈ T}).preimage
    (f := fun (x : ℕ → A) (i : Fin n) => x i)
    (continuous_pi fun i : Fin n => continuous_apply (i : ℕ))

/-- Over a discrete alphabet the body of a tree is closed. -/
theorem isClosed_body [TopologicalSpace A] [DiscreteTopology A] (T : tree A) :
    IsClosed (body T) :=
  body_eq_iInter T ▸ isClosed_iInter (isClosed_setOf_initialSegment_mem T)

/-- **Compactness for antitone sequences of infinite trees over a finite alphabet.** Over a finite
alphabet, any decreasing sequence of infinite descriptive trees shares a common infinite branch. -/
theorem nonempty_iInter_body_of_antitone_infinite [Finite A] {T : ℕ → tree A}
    (hanti : Antitone T) (hinf : ∀ e, (T e : Set (List A)).Infinite) :
    (⋂ e, body (T e)).Nonempty := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : CompactSpace A := Finite.compactSpace
  have hA : Nonempty A := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hinf 0 ((finite_iff_exists_forall_length_notMem (T 0)).2
      ⟨1, fun w hlen _ => by cases w with | nil => simp at hlen | cons a _ => exact hemp.false a⟩)
  obtain ⟨a₀⟩ := hA
  let K : ℕ → Set (ℕ → A) := fun n => {x | initialSegment x n ∈ T n}
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := fun n x hx =>
    mem_of_prefix (initialSegment_prefix_initialSegment x n.le_succ) (hanti n.le_succ hx)
  have hK_ne : ∀ n, (K n).Nonempty := fun n => by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hinf n
    rw [finite_iff_exists_forall_length_notMem]
    refine ⟨n, fun w hlen hw => ?_⟩
    let x : ℕ → A := fun i => w.getD i a₀
    have hseg : initialSegment x n = w := List.ext_getElem (by simp [hlen]) fun i _ hi => by
      simp [initialSegment, x, hi]
    have hx : x ∈ K n := by simp [K, hseg, hw]
    rw [hemp] at hx
    exact hx
  have hK_closed : ∀ n, IsClosed (K n) := fun n => isClosed_setOf_initialSegment_mem (T n) n
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_closed 0).isCompact hK_closed
  refine ⟨f, Set.mem_iInter.2 fun e => mem_body.2 fun n => ?_⟩
  have hm : initialSegment f (max e n) ∈ T (max e n) := Set.mem_iInter.1 hf (max e n)
  exact mem_of_prefix (initialSegment_prefix_initialSegment f (le_max_right e n))
    (hanti (le_max_left e n) hm)

/-- **Kőnig's lemma for trees over a finite alphabet.** Every infinite descriptive tree over a
finite alphabet has an infinite branch. -/
theorem nonempty_body_of_infinite [Finite A] (hinf : (T : Set (List A)).Infinite) :
    (body T).Nonempty := by
  simpa only [Set.iInter_const] using
    nonempty_iInter_body_of_antitone_infinite (T := fun _ => T) antitone_const fun _ => hinf

/-! ### The tree of initial segments of a set -/

/-- The tree of initial segments of the points of a set `C` of sequences. -/
def initialSegmentTree (C : Set (ℕ → A)) : tree A :=
  ⟨{l | ∃ x ∈ C, initialSegment x l.length = l}, by
    rintro l a ⟨x, hx, hxl⟩
    refine ⟨x, hx, ?_⟩
    rw [List.length_append, List.length_singleton, initialSegment_succ] at hxl
    exact List.append_inj_left' hxl rfl⟩

/-- Membership in `Descriptive.Tree.initialSegmentTree`. -/
@[simp]
theorem mem_initialSegmentTree {C : Set (ℕ → A)} {l : List A} :
    l ∈ initialSegmentTree C ↔ ∃ x ∈ C, initialSegment x l.length = l :=
  Iff.rfl

/-- Every point of `C` is a branch of the tree of initial segments of `C`. -/
theorem subset_body_initialSegmentTree (C : Set (ℕ → A)) : C ⊆ body (initialSegmentTree C) :=
  fun x hx n => ⟨x, hx, by rw [length_initialSegment]⟩

/-- Over a discrete alphabet, the body of the tree of initial segments of a set is its closure. -/
theorem body_initialSegmentTree [TopologicalSpace A] [DiscreteTopology A] (C : Set (ℕ → A)) :
    body (initialSegmentTree C) = closure C := by
  refine Subset.antisymm (fun x hx => ?_)
    (closure_minimal (subset_body_initialSegmentTree C) (isClosed_body _))
  choose y hyC hy using fun n => mem_initialSegmentTree.1 (hx n)
  refine mem_closure_of_tendsto (tendsto_pi_nhds.2 fun i => ?_)
    (Eventually.of_forall (f := atTop) hyC)
  refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn => ?_
  have h := hy n
  rw [length_initialSegment, initialSegment_eq_initialSegment_iff] at h
  exact h i (by omega)

/-- Over a discrete alphabet, every closed set of sequences is the body of the tree of initial
segments of its points. -/
theorem _root_.IsClosed.body_initialSegmentTree [TopologicalSpace A] [DiscreteTopology A]
    {C : Set (ℕ → A)} (hC : IsClosed C) : body (initialSegmentTree C) = C := by
  rw [Descriptive.Tree.body_initialSegmentTree, hC.closure_eq]

/-! ### Strict extension and bodies -/

/-- **Strict extension and bodies.** A tree has no infinite branch exactly when strict extension
is well-founded on its nodes. No finiteness of the branching is needed. -/
theorem wellFounded_strictExt_iff (T : tree A) : WellFounded (StrictExt T) ↔ body T = ∅ := by
  refine ⟨fun hwf => eq_empty_of_forall_notMem fun x hx => ?_, fun h =>
    (isWellFounded_iff_body_eq_empty.2 h).wellFounded_strictExt⟩
  let c : ℕ → T := fun n => ⟨initialSegment x n, hx n⟩
  have hstep (n : ℕ) : StrictExt T (c (n + 1)) (c n) :=
    strictExt_iff.2 ⟨initialSegment_prefix_initialSegment x n.le_succ, fun h => by
      simpa [c] using congrArg List.length h⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨c, hstep⟩

end Descriptive.Tree

namespace MeasureTheory

open Descriptive Descriptive.Tree

/-- **Tree representation of analytic sets in Cantor space.** Every analytic set `A ⊆ ℕ → Bool` is
the projection of the body of a tree on `Bool × ℕ`: `x ∈ A` iff some `y : ℕ → ℕ` makes the paired
sequence `n ↦ (x n, y n)` a branch. -/
theorem exists_tree_of_analyticSet_cantor {A : Set (ℕ → Bool)} (hA : AnalyticSet A) :
    ∃ T : tree (Bool × ℕ), A = {x | ∃ y : ℕ → ℕ, (fun n => (x n, y n)) ∈ body T} := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, by simp⟩
  obtain ⟨f, hf, rfl⟩ := hA.exists_nat_nat_continuous_range_eq hne
  let G : Set (ℕ → Bool × ℕ) := {z | f (fun n => (z n).2) = fun n => (z n).1}
  have hG : IsClosed G := isClosed_eq
    (hf.comp (continuous_pi fun n => continuous_snd.comp (continuous_apply n)))
    (continuous_pi fun n => continuous_fst.comp (continuous_apply n))
  refine ⟨initialSegmentTree G, ?_⟩
  rw [hG.body_initialSegmentTree]
  ext x
  simp [G, eq_comm]

end MeasureTheory
