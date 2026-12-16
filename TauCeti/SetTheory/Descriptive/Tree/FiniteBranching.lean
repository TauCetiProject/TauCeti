/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Data.Fintype.EquivFin

/-!
# Finitely branching descriptive trees and König's lemma

A descriptive tree `T : Descriptive.tree A` is **finitely branching**
(`Descriptive.Tree.IsFinitelyBranching T`) when every node `σ ∈ T` has only finitely many immediate
children `σ ++ [a] ∈ T`.

Over any alphabet `A`, an infinite finitely branching tree is ill-founded
(`Descriptive.Tree.IsFinitelyBranching.not_isWellFounded_of_infinite`) and hence admits an infinite
branch (`Descriptive.Tree.IsFinitelyBranching.exists_isBranch_of_infinite`, **König's lemma**).
Consequently, a finitely branching tree is infinite if and only if it contains nodes of every
length (`Descriptive.Tree.IsFinitelyBranching.infinite_iff_forall_exists_length`).

## Main definitions

* `Descriptive.Tree.IsFinitelyBranching`: each node has finitely many immediate children.

## Main results

* `Descriptive.Tree.IsFinitelyBranching.not_isWellFounded_of_infinite`,
  `Descriptive.Tree.IsFinitelyBranching.exists_isBranch_of_infinite`,
  `Descriptive.Tree.exists_isBranch_of_infinite_of_finite`: König's lemma for finitely branching
  trees and trees on finite alphabets.
* `Descriptive.Tree.IsFinitelyBranching.infinite_iff_forall_exists_length`,
  `Descriptive.Tree.IsFinitelyBranching.infinite_subAt_iff_forall_exists_length`: level-existence
  characterizations of infinite finitely branching trees and residual subtrees.
* `Descriptive.Tree.initialSegment_eq_of_step`, `Descriptive.Tree.isBranch_of_step`,
  `Descriptive.Tree.IsBranch.infinite_subAt_initialSegment`: step-sequence branch construction and
  infinite residual subtrees along a branch.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Sections 2.A–2.B.
-/

public section

universe u

namespace Descriptive.Tree

variable {A : Type u} {T : tree A}

/-- A descriptive tree `T` is **finitely branching** if every node has finitely many immediate
children. -/
def IsFinitelyBranching (T : tree A) : Prop :=
  ∀ σ ∈ T, {a : A | σ ++ [a] ∈ T}.Finite

/-- Unfolding lemma for `Descriptive.Tree.IsFinitelyBranching`. -/
theorem isFinitelyBranching_iff :
    IsFinitelyBranching T ↔ ∀ σ ∈ T, {a : A | σ ++ [a] ∈ T}.Finite :=
  Iff.rfl

/-- Every descriptive tree on a finite alphabet is finitely branching. -/
theorem isFinitelyBranching_of_finite [Finite A] (T : tree A) : IsFinitelyBranching T :=
  fun _ _ => Set.toFinite _

/-- Finite branching passes to residual subtrees `Tree.subAt T σ`. -/
theorem IsFinitelyBranching.subAt (hfb : IsFinitelyBranching T) (σ : List A) :
    IsFinitelyBranching (Tree.subAt T σ) :=
  fun τ hτ => by simpa only [mem_subAt, List.append_assoc] using hfb (σ ++ τ) hτ

/-- In a finitely branching tree, if `Tree.subAt T σ` is infinite, then some immediate extension
`σ ++ [a]` also has an infinite residual subtree. -/
theorem IsFinitelyBranching.exists_infinite_subAt_concat (hfb : IsFinitelyBranching T)
    {σ : List A} (hσ : (Tree.subAt T σ : Set (List A)).Infinite) :
    ∃ a : A, (Tree.subAt T (σ ++ [a]) : Set (List A)).Infinite := by
  by_contra! hno
  obtain ⟨τ₀, hτ₀⟩ := hσ.nonempty
  have hσ_mem : σ ∈ T := mem_of_append hτ₀
  have hsub : (Tree.subAt T σ : Set (List A)) ⊆
      {[]} ∪ ⋃ a ∈ {a : A | σ ++ [a] ∈ T},
        (a :: ·) '' (Tree.subAt T (σ ++ [a]) : Set (List A)) := by
    rintro (_ | ⟨a, τ⟩) hτ
    · exact Or.inl rfl
    · have hτ' : (σ ++ [a]) ++ τ ∈ T := by
        rw [List.append_assoc]
        exact (Tree.mem_subAt T σ (a :: τ)).1 hτ
      exact Or.inr <| Set.mem_iUnion₂.2 ⟨a, mem_of_append hτ', τ,
        (Tree.mem_subAt T (σ ++ [a]) τ).2 hτ', rfl⟩
  have hfin : (Tree.subAt T σ : Set (List A)).Finite :=
    ((Set.finite_singleton []).union
      ((hfb σ hσ_mem).biUnion fun a _ => (hno a).image _)).subset hsub
  exact hσ hfin

/-- **König's lemma** (ill-foundedness form): an infinite finitely branching descriptive tree is not
well-founded. -/
theorem IsFinitelyBranching.not_isWellFounded_of_infinite (hfb : IsFinitelyBranching T)
    (hinf : (T : Set (List A)).Infinite) : ¬ IsWellFounded T := by
  intro hwf
  let S : Set T := {u : T | (Tree.subAt T u.val : Set (List A)).Infinite}
  obtain ⟨σ₀, hσ₀⟩ := hinf.nonempty
  have hnil : [] ∈ T := mem_of_prefix List.nil_prefix hσ₀
  have hS_ne : S.Nonempty :=
    ⟨⟨[], hnil⟩, show (Tree.subAt T ([] : List A) : Set (List A)).Infinite by rwa [Tree.subAt_nil]⟩
  obtain ⟨u, huS, hmin⟩ := (isWellFounded_iff.1 hwf).has_min S hS_ne
  obtain ⟨a, ha⟩ := hfb.exists_infinite_subAt_concat huS
  obtain ⟨τ, hτ⟩ := ha.nonempty
  have hua : u.val ++ [a] ∈ T := mem_of_append ((Tree.mem_subAt T (u.val ++ [a]) τ).1 hτ)
  exact hmin ⟨u.val ++ [a], hua⟩ ha (childRel_iff.2 ⟨a, rfl⟩)

/-- **König's lemma** for finitely branching trees: every infinite finitely branching descriptive
tree admits an infinite branch. -/
theorem IsFinitelyBranching.exists_isBranch_of_infinite (hfb : IsFinitelyBranching T)
    (hinf : (T : Set (List A)).Infinite) : ∃ f : ℕ → A, IsBranch T f := by
  obtain ⟨f, hf⟩ := not_isWellFounded_iff.1 (hfb.not_isWellFounded_of_infinite hinf)
  exact ⟨f, isBranch_iff.2 fun n => initialSegment_def f n ▸ hf n⟩

/-- Every infinite descriptive tree on a finite alphabet admits an infinite branch. -/
theorem exists_isBranch_of_infinite_of_finite [Finite A]
    (hinf : (T : Set (List A)).Infinite) : ∃ f : ℕ → A, IsBranch T f :=
  (isFinitelyBranching_of_finite T).exists_isBranch_of_infinite hinf

/-- A finitely branching tree is infinite if and only if it contains nodes of every length. -/
theorem IsFinitelyBranching.infinite_iff_forall_exists_length (hfb : IsFinitelyBranching T) :
    (T : Set (List A)).Infinite ↔ ∀ n : ℕ, ∃ σ ∈ T, σ.length = n := by
  constructor
  · intro hinf n
    obtain ⟨f, hf⟩ := hfb.exists_isBranch_of_infinite hinf
    exact ⟨initialSegment f n, isBranch_iff.1 hf n, length_initialSegment f n⟩
  · intro hlen hfin
    have hsurj : List.length '' (T : Set (List A)) = Set.univ := by
      ext n
      simpa using hlen n
    exact Set.infinite_univ (hsurj ▸ hfin.image List.length)

/-- In a finitely branching tree `T`, `Tree.subAt T σ` is infinite if and only if `σ` has
extensions of every length in `T`. -/
theorem IsFinitelyBranching.infinite_subAt_iff_forall_exists_length (hfb : IsFinitelyBranching T)
    (σ : List A) :
    (Tree.subAt T σ : Set (List A)).Infinite ↔
      ∀ n : ℕ, ∃ τ : List A, τ.length = n ∧ σ ++ τ ∈ T := by
  simpa [and_comm] using (hfb.subAt σ).infinite_iff_forall_exists_length

/-- A sequence of prefixes built iteratively from `[]` by appending `f n` at step `n` equals
`initialSegment f n`. -/
theorem initialSegment_eq_of_step {f : ℕ → A} {p : ℕ → List A} (hp0 : p 0 = [])
    (hp_succ : ∀ n, p (n + 1) = p n ++ [f n]) (n : ℕ) :
    p n = initialSegment f n := by
  induction n with
  | zero => simp [hp0]
  | succ n ih => rw [hp_succ, ih, initialSegment_succ]

/-- If `p 0 = []`, `p (n + 1) = p n ++ [f n]`, and every `p n` belongs to `T`, then `f` is a
branch of `T`. -/
theorem isBranch_of_step {f : ℕ → A} {p : ℕ → List A} (hp0 : p 0 = [])
    (hp_succ : ∀ n, p (n + 1) = p n ++ [f n]) (hmem : ∀ n, p n ∈ T) :
    IsBranch T f :=
  isBranch_iff.2 fun n => initialSegment_eq_of_step hp0 hp_succ n ▸ hmem n

/-- Along an infinite branch `g` of `T`, every initial segment `initialSegment g n` has an infinite
residual subtree `Tree.subAt T (initialSegment g n)`. -/
theorem IsBranch.infinite_subAt_initialSegment {g : ℕ → A} (hg : IsBranch T g) (n : ℕ) :
    (Tree.subAt T (initialSegment g n) : Set (List A)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => (initialSegment g (n + k)).drop n)
    (fun k₁ k₂ h => ?_) (fun k => ?_)
  · have hlen := congrArg List.length h
    simpa [List.length_drop, length_initialSegment] using hlen
  · change (initialSegment g (n + k)).drop n ∈ Tree.subAt T (initialSegment g n)
    rw [Tree.mem_subAt]
    have htake : (initialSegment g (n + k)).take n = initialSegment g n := by
      have hp := List.prefix_iff_eq_take.1
        (initialSegment_prefix_initialSegment g (Nat.le_add_right n k))
      rw [length_initialSegment] at hp
      exact hp.symm
    rw [← htake, List.take_append_drop]
    exact isBranch_iff.1 hg (n + k)

/-- Over a nonempty alphabet, `(⊤ : tree A)` is infinite. -/
theorem infinite_top [Nonempty A] : ((⊤ : tree A) : Set (List A)).Infinite :=
  Set.infinite_univ

/-- Every sequence is a branch of `(⊤ : tree A)`. -/
theorem isBranch_top (f : ℕ → A) : IsBranch (⊤ : tree A) f :=
  isBranch_iff.2 fun _ => Set.mem_univ _

end Descriptive.Tree
