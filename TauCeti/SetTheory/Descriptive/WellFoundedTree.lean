/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.Tree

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

* `Descriptive.Tree.isWellFounded_iff_body_eq_empty` and
  `Descriptive.Tree.wellFounded_strictExt_iff`: a tree is well-founded iff its body is empty iff
  strict extension is well-founded on its nodes.
* `Descriptive.Tree.isClosed_body` and `Descriptive.Tree.body_initialSegmentTree`: bodies are
  closed, and the body of the tree of initial segments of a set is its closure.
* `Descriptive.Tree.infinite_iff_forall_exists_length`,
  `Descriptive.Tree.body_nonempty_of_infinite`, and `Descriptive.Tree.infinite_iInf_of_antitone`:
  König's lemma and compactness for infinite trees on a finite alphabet.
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

/-- Passing from length `n` to length `n + 1` appends the next coordinate. -/
lemma initialSegment_succ (x : ℕ → A) (n : ℕ) :
    initialSegment x (n + 1) = initialSegment x n ++ [x n] := by
  simpa [initialSegment] using List.ofFn_succ' (fun i : Fin (n + 1) ↦ x i)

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

/-- An infinite sequence is a branch when every finite initial segment belongs to the tree. -/
def IsBranch (T : tree A) (x : ℕ → A) : Prop :=
  ∀ n, initialSegment x n ∈ T

/-- Unfolding lemma for `Descriptive.Tree.IsBranch`. -/
theorem isBranch_iff {x : ℕ → A} : IsBranch T x ↔ ∀ n, initialSegment x n ∈ T :=
  Iff.rfl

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

/-- A tree is well-founded exactly when it has no infinite branch. -/
theorem isWellFounded_iff_body_eq_empty : IsWellFounded T ↔ body T = ∅ := by
  rw [isWellFounded_iff_forall_exists_notMem, eq_empty_iff_forall_notMem]
  simp only [mem_body, not_forall]
  rfl

/-- The body of a tree is the intersection of the sets of sequences with a given initial segment
in the tree. -/
theorem body_eq_iInter (T : tree A) : body T = ⋂ n, {x | initialSegment x n ∈ T} := by
  ext x
  simp

/-- Over a discrete alphabet the body of a tree is closed. -/
theorem isClosed_body [TopologicalSpace A] [DiscreteTopology A] (T : tree A) :
    IsClosed (body T) := by
  rw [body_eq_iInter]
  refine isClosed_iInter fun n => ?_
  have hc : Continuous fun (x : ℕ → A) (i : Fin n) => x i :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  exact (isClosed_discrete {v : Fin n → A | List.ofFn v ∈ T}).preimage hc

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

/-! ### Compactness and König's lemma on finite alphabets -/

private lemma finite_length_eq [Finite A] (n : ℕ) : ({σ : List A | σ.length = n}).Finite := by
  refine ((Set.finite_univ : (Set.univ : Set (Fin n → A)).Finite).image List.ofFn).subset ?_
  rintro σ (rfl : σ.length = n)
  exact ⟨fun i => σ[i.val], Set.mem_univ _, by simp⟩

/-- Over a finite alphabet, a descriptive tree is infinite if and only if it contains nodes of
every length. -/
theorem infinite_iff_forall_exists_length [Finite A] :
    (T : Set (List A)).Infinite ↔ ∀ n : ℕ, ∃ σ ∈ T, σ.length = n := by
  constructor
  · intro hT n
    by_contra! hno
    have hsub : (T : Set (List A)) ⊆ ⋃ m < n, {σ : List A | σ.length = m} := by
      intro σ hσ
      by_cases hlt : σ.length < n
      · exact Set.mem_iUnion₂.2 ⟨σ.length, hlt, rfl⟩
      · exact False.elim (hno (σ.take n) (mem_of_prefix (σ.take_prefix n) hσ)
          (List.length_take_of_le (Nat.le_of_not_lt hlt)))
    exact hT (((Set.finite_lt_nat n).biUnion fun m _ => finite_length_eq m).subset hsub)
  · intro h
    exact Set.infinite_of_injective_forall_mem
      (fun m n hmn => by
        simpa [(h m).choose_spec.2, (h n).choose_spec.2] using congrArg List.length hmn)
      fun n => (h n).choose_spec.1

/-- In a finite-alphabet tree, if `subAt T σ` is infinite then `subAt T (σ ++ [a])` is infinite for
some `a : A`. -/
theorem exists_infinite_subAt_concat [Finite A] {σ : List A}
    (hσ : (subAt T σ : Set (List A)).Infinite) :
    ∃ a : A, (subAt T (σ ++ [a]) : Set (List A)).Infinite := by
  by_contra! hno
  have hsub : (subAt T σ : Set (List A)) ⊆
      {[]} ∪ ⋃ a : A, (a :: ·) '' (subAt T (σ ++ [a]) : Set (List A)) := by
    rintro (_ | ⟨a, τ⟩) hτ
    · exact Or.inl rfl
    · refine Or.inr <| Set.mem_iUnion.2 ⟨a, τ, ?_, rfl⟩
      simp only [SetLike.mem_coe, mem_subAt, List.append_assoc, List.singleton_append]
      exact hτ
  have hfin : (subAt T σ : Set (List A)).Finite :=
    ((Set.finite_singleton []).union (Set.finite_iUnion fun a => (hno a).image _)).subset hsub
  exact hσ hfin

/-- **König's lemma** for finite-alphabet descriptive trees: every infinite tree over a finite
alphabet has a nonempty body (an infinite branch). -/
theorem body_nonempty_of_infinite [Finite A] (hT : (T : Set (List A)).Infinite) :
    (body T).Nonempty := by
  let step : {σ : List A // (subAt T σ : Set (List A)).Infinite} →
      {σ : List A // (subAt T σ : Set (List A)).Infinite} :=
    fun σ => ⟨σ.val ++ [(exists_infinite_subAt_concat σ.property).choose],
      (exists_infinite_subAt_concat σ.property).choose_spec⟩
  let p : ℕ → {σ : List A // (subAt T σ : Set (List A)).Infinite} :=
    Nat.rec ⟨[], by simpa using hT⟩ fun _ => step
  let f : ℕ → A := fun n => (exists_infinite_subAt_concat (p n).property).choose
  have hp : ∀ n, (p n).val = initialSegment f n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [p, step, ih, initialSegment_succ, f]
  refine ⟨f, fun n => ?_⟩
  obtain ⟨τ, hτ⟩ := (p n).property.nonempty
  rw [← hp n]
  exact mem_of_append hτ

/-- Compactness for antitone sequences of infinite finite-alphabet trees: their intersection is
still infinite. -/
theorem infinite_iInf_of_antitone [Finite A] {T : ℕ → tree A} (hanti : Antitone T)
    (hinf : ∀ k, (T k : Set (List A)).Infinite) :
    ((⨅ k, T k : tree A) : Set (List A)).Infinite := by
  classical
  rw [infinite_iff_forall_exists_length]
  intro n
  by_contra! hno
  let S : Finset (List A) := (finite_length_eq (A := A) n).toFinset
  have hmem : ∀ σ ∈ S, ∃ k, σ ∉ T k := fun σ hσ =>
    not_forall.1 fun hk => hno σ (CompleteSublattice.mem_iInf.2 hk)
      ((finite_length_eq n).mem_toFinset.1 hσ)
  choose k hk using hmem
  let K : ℕ := S.sup (fun σ => if h : σ ∈ S then k σ h else 0)
  obtain ⟨σ, hσK, hσlen⟩ := (infinite_iff_forall_exists_length.1 (hinf K)) n
  have hσS : σ ∈ S := (finite_length_eq n).mem_toFinset.2 hσlen
  have hle : k σ hσS ≤ K := by
    simpa [dite_eq_left hσS] using Finset.le_sup (f := fun σ => if h : σ ∈ S then k σ h else 0) hσS
  exact hk σ hσS (hanti hle hσK)

end Descriptive.Tree

namespace MeasureTheory

open Descriptive Descriptive.Tree

/-- **Tree representation of analytic sets in Cantor space.** Every analytic set `A ⊆ ℕ → Bool` is
the projection of the body of a tree on `Bool × ℕ`: `x ∈ A` iff some `y : ℕ → ℕ` makes the paired
sequence `n ↦ (x n, y n)` a branch. -/
theorem exists_tree_of_analyticSet_cantor {A : Set (ℕ → Bool)} (hA : AnalyticSet A) :
    ∃ T : tree (Bool × ℕ), A = {x | ∃ y : ℕ → ℕ, (fun n => (x n, y n)) ∈ body T} := by
  obtain ⟨β, _, _, f₀, hf₀, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hA
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact ⟨⊥, by simpa using hβ⟩
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  have hrange : range f₀ = range (f₀ ∘ g) := (hgs.range_comp f₀).symm
  rw [hrange]
  have hf : Continuous (f₀ ∘ g) := hf₀.comp hg
  set f := f₀ ∘ g
  let G : Set (ℕ → Bool × ℕ) := {z | f (fun n => (z n).2) = fun n => (z n).1}
  have hG : IsClosed G := isClosed_eq
    (hf.comp (continuous_pi fun n => continuous_snd.comp (continuous_apply n)))
    (continuous_pi fun n => continuous_fst.comp (continuous_apply n))
  refine ⟨initialSegmentTree G, ?_⟩
  rw [hG.body_initialSegmentTree]
  ext x
  simp [G, eq_comm]

end MeasureTheory
