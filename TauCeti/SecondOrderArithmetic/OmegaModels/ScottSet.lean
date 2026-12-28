/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree

/-!
# Scott sets

A **Scott set** is a Turing ideal `S : Set (Set ℕ)` that is closed under taking infinite paths
through coded infinite binary trees: whenever `T : Set (List Bool)` is an infinite binary tree
with `encodeTree T ∈ S`, there is an infinite path `f : ℕ → Bool` through `T` whose characteristic
set `pathSet f = {n | f n = true}` lies in `S`. Classically, Scott sets are precisely the
second-order parts of `ω`-models of weak König's lemma `WKL₀`.

This file defines `TauCeti.SecondOrderArithmetic.IsScottSet` and establishes its basic closure
properties and examples: every Scott set has no greatest Turing degree (using the relativized
Kleene tree), so no principal ideal `{Y | Y ≤ᵀ X}`—and in particular not `REC`—is a Scott set;
the full powerset `Set.univ` is a Scott set (by König's lemma); and directed unions of Scott sets
are Scott sets.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsScottSet`: a Turing ideal containing a coded infinite path
  through every infinite binary tree whose code belongs to it.

## Main results

* `TauCeti.SecondOrderArithmetic.isScottSet_iff`: characterization as a Turing ideal together
  with closure under paths through coded infinite binary trees.
* `TauCeti.SecondOrderArithmetic.IsScottSet.has_path_of_turingReducible`: every infinite binary
  tree computable from a member of a Scott set has a path coded in the Scott set.
* `TauCeti.SecondOrderArithmetic.IsScottSet.exists_isBranch`: `Descriptive.tree Bool` version of
  `IsScottSet.has_path`.
* `TauCeti.SecondOrderArithmetic.IsScottSet.exists_mem_not_turingReducible`: a Scott set has no
  greatest Turing degree.
* `TauCeti.SecondOrderArithmetic.isScottSet_univ`: `Set.univ` is a Scott set.
* `TauCeti.SecondOrderArithmetic.isScottSet_sUnion_of_directedOn`,
  `TauCeti.SecondOrderArithmetic.isScottSet_iUnion_of_directed`: directed unions of Scott sets
  are Scott sets.
* `TauCeti.SecondOrderArithmetic.not_isScottSet_empty`,
  `TauCeti.SecondOrderArithmetic.not_isScottSet_setOf_turingReducible`,
  `TauCeti.SecondOrderArithmetic.not_isScottSet_REC`: negative examples.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§2.8, 4.6.3.
-/

public section

open scoped Computability

namespace TauCeti.SecondOrderArithmetic

/-- A **Scott set** is a Turing ideal closed under taking infinite paths through coded infinite
binary trees. -/
structure IsScottSet (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- Every infinite binary tree coded in `S` has an infinite path coded in `S`. -/
  has_path {T : Set (List Bool)} : IsInfiniteBinaryTree T → encodeTree T ∈ S →
    ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S

/-- Characterization of `IsScottSet` as a Turing ideal closed under paths through coded infinite
binary trees. -/
theorem isScottSet_iff {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧
      ∀ {T : Set (List Bool)}, IsInfiniteBinaryTree T → encodeTree T ∈ S →
        ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S :=
  ⟨fun h => ⟨h.toIsTuringIdeal, @h.has_path⟩, fun ⟨h1, h2⟩ => ⟨h1, @h2⟩⟩

namespace IsScottSet

variable {S : Set (Set ℕ)}

/-- Every infinite binary tree whose code is Turing reducible to a member of a Scott set has an
infinite path coded in that Scott set. -/
theorem has_path_of_turingReducible (hS : IsScottSet S) {X : Set ℕ} (hX : X ∈ S)
    {T : Set (List Bool)} (hT : IsInfiniteBinaryTree T) (hTc : (encodeTree T).oracle ≤ᵀ X.oracle) :
    ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S :=
  hS.has_path hT (hS.mem_of_turingReducible hX hTc)

/-- Formulation of `IsScottSet.has_path` for a bundled `Descriptive.tree Bool`. -/
theorem exists_isBranch (hS : IsScottSet S) {T : Descriptive.tree Bool}
    (hinf : (T : Set (List Bool)).Infinite) (hTS : encodeTree (T : Set (List Bool)) ∈ S) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ pathSet f ∈ S := by
  have hTree : IsTree (T : Set (List Bool)) := isTree_def.2 T.prop
  obtain ⟨f, hf, hfS⟩ := hS.has_path (isInfiniteTree_iff.2 ⟨hTree, hinf⟩) hTS
  exact ⟨f, (isPath_iff_isBranch hTree).1 hf, hfS⟩

/-- No member of a Scott set computes every member: for each `X ∈ S` there is `Y ∈ S` with
`Y ≰ᵀ X`. Equivalently, a Scott set has no greatest Turing degree. -/
theorem exists_mem_not_turingReducible (hS : IsScottSet S) {X : Set ℕ} (hX : X ∈ S) :
    ∃ Y ∈ S, ¬ Y.oracle ≤ᵀ X.oracle := by
  obtain ⟨T, hinf, hred, hno⟩ :=
    exists_turingReducible_infinite_tree_bool_not_turingReducible_branch X
  rw [← encodeTree_def] at hred
  obtain ⟨f, hf, hfS⟩ := hS.exists_isBranch hinf (hS.mem_of_turingReducible hX hred)
  exact ⟨pathSet f, hfS, fun h => hno f hf (pathSet_def f ▸ h)⟩

end IsScottSet

/-! ### Examples and constructions -/

/-- The full powerset of `ℕ` is a Scott set. -/
@[simp]
theorem isScottSet_univ : IsScottSet (Set.univ : Set (Set ℕ)) where
  toIsTuringIdeal := isTuringIdeal_univ
  has_path hT _ :=
    let ⟨f, hf⟩ := hT.exists_isPath_of_finite
    ⟨f, hf, Set.mem_univ _⟩

/-- The union of a nonempty collection of Scott sets, directed under inclusion, is a Scott set. -/
theorem isScottSet_sUnion_of_directedOn {C : Set (Set (Set ℕ))} (hC : C.Nonempty)
    (hS : ∀ S ∈ C, IsScottSet S) (hdir : DirectedOn (· ⊆ ·) C) :
    IsScottSet (⋃₀ C) where
  toIsTuringIdeal := isTuringIdeal_sUnion_of_directedOn hC
    (fun S h => (hS S h).toIsTuringIdeal) hdir
  has_path hT hTS := by
    obtain ⟨S, hSC, hTS⟩ := hTS
    obtain ⟨f, hf, hfS⟩ := (hS S hSC).has_path hT hTS
    exact ⟨f, hf, S, hSC, hfS⟩

/-- The union of a nonempty directed family of Scott sets is a Scott set. -/
theorem isScottSet_iUnion_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsScottSet (S i)) (hd : Directed (· ⊆ ·) S) :
    IsScottSet (⋃ i, S i) :=
  isScottSet_sUnion_of_directedOn (Set.range_nonempty S) (Set.forall_mem_range.2 hS)
    hd.directedOn_range

/-- The empty collection is not a Scott set. -/
@[simp]
theorem not_isScottSet_empty : ¬ IsScottSet ∅ := fun h =>
  not_isTuringIdeal_empty h.toIsTuringIdeal

/-- No principal Turing ideal `{Y | Y ≤ᵀ X}` is a Scott set, since the relativized Kleene tree
for `X` has no `X`-computable infinite path. -/
@[simp]
theorem not_isScottSet_setOf_turingReducible (X : Set ℕ) :
    ¬ IsScottSet {Y : Set ℕ | Y.oracle ≤ᵀ X.oracle} := fun hS =>
  let ⟨_, hY, hnot⟩ := hS.exists_mem_not_turingReducible (TuringReducible.refl _)
  hnot hY

/-- The collection `REC` of computable sets is not a Scott set. -/
@[simp]
theorem not_isScottSet_REC : ¬ IsScottSet REC := by
  rw [REC_eq_setOf_turingReducible_empty]
  exact not_isScottSet_setOf_turingReducible ∅

end TauCeti.SecondOrderArithmetic
