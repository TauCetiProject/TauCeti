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
# Scott sets for `ω`-models

A **Scott set** is a Turing ideal `S : Set (Set ℕ)` that is closed under infinite paths through
coded infinite binary trees: whenever `T ⊆ List Bool` is an infinite binary tree whose encoding
`encodeTree T` belongs to `S`, there is an infinite path `f : ℕ → Bool` through `T` whose coded
set `pathSet f = {n | f n = true}` belongs to `S`. Classically, the `ω`-models of weak König's
lemma `WKL₀` are precisely those whose second-order part is a Scott set.

This file defines `IsScottSet`, develops its basic API (including formulations via Turing
reducibility and `Descriptive.tree Bool`), proves closure under directed unions, and uses the
relativized Kleene tree (`TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree`) to show that no
Scott set has a greatest Turing degree. Consequently, no principal Turing ideal—and in particular
not `REC`—is a Scott set.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsScottSet`: a Turing ideal closed under infinite paths through
  coded infinite binary trees.

## Main results

* `TauCeti.SecondOrderArithmetic.isScottSet_iff`: explicit conjunction characterization of
  `IsScottSet`.
* `TauCeti.SecondOrderArithmetic.IsScottSet.exists_isPath_of_turingReducible`: every infinite
  binary tree computable from a member of a Scott set has a path coded in the Scott set.
* `TauCeti.SecondOrderArithmetic.IsScottSet.exists_isBranch`: `Descriptive.tree Bool` version of
  `IsScottSet.has_path`.
* `TauCeti.SecondOrderArithmetic.IsScottSet.exists_not_turingReducible`: no Scott set has a
  greatest Turing degree.
* `TauCeti.SecondOrderArithmetic.isScottSet_univ`: the full powerset `Set.univ` is a Scott set.
* `TauCeti.SecondOrderArithmetic.isScottSet_sUnion_of_directedOn`,
  `TauCeti.SecondOrderArithmetic.isScottSet_iUnion_of_directed`: directed unions of Scott sets are
  Scott sets.
* `TauCeti.SecondOrderArithmetic.not_isScottSet_empty`,
  `TauCeti.SecondOrderArithmetic.not_isScottSet_setOf_turingReducible`,
  `TauCeti.SecondOrderArithmetic.not_isScottSet_REC`: the empty collection, principal Turing
  ideals, and `REC` are not Scott sets.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§2.8, 4.6.
-/

public section

open scoped Computability

namespace TauCeti.SecondOrderArithmetic

/-- A **Scott set** is a Turing ideal `S` of sets of naturals such that every infinite binary tree
coded in `S` has an infinite path coded in `S`. -/
structure IsScottSet (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- Every infinite binary tree coded in `S` has an infinite path coded in `S`. -/
  has_path {T : Set (List Bool)} : IsInfiniteBinaryTree T → encodeTree T ∈ S →
    ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S

/-- Explicit characterization of `IsScottSet`. -/
theorem isScottSet_iff {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧
      ∀ T : Set (List Bool), IsInfiniteBinaryTree T → encodeTree T ∈ S →
        ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S :=
  ⟨fun h => ⟨h.toIsTuringIdeal, fun _ => h.has_path⟩,
    fun ⟨hI, hP⟩ => ⟨hI, fun hT hTS => hP _ hT hTS⟩⟩

namespace IsScottSet

variable {S : Set (Set ℕ)}

/-- Every infinite binary tree Turing reducible to a member of a Scott set has an infinite path
coded in the Scott set. -/
theorem exists_isPath_of_turingReducible (hS : IsScottSet S) {T : Set (List Bool)} {X : Set ℕ}
    (hT : IsInfiniteBinaryTree T) (hX : X ∈ S) (hTX : (encodeTree T).oracle ≤ᵀ X.oracle) :
    ∃ f : ℕ → Bool, IsPath f T ∧ pathSet f ∈ S :=
  hS.has_path hT (hS.mem_of_turingReducible hX hTX)

/-- Formulation of `IsScottSet.has_path` for a bundled `Descriptive.tree Bool`. -/
theorem exists_isBranch (hS : IsScottSet S) {T : Descriptive.tree Bool}
    (hinf : (T : Set (List Bool)).Infinite) (hTS : encodeTree (T : Set (List Bool)) ∈ S) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ pathSet f ∈ S := by
  have hTree : IsTree (T : Set (List Bool)) := isTree_def.2 T.prop
  obtain ⟨f, hf, hfS⟩ := hS.has_path (isInfiniteTree_iff.2 ⟨hTree, hinf⟩) hTS
  exact ⟨f, (isPath_iff_isBranch hTree).1 hf, hfS⟩

/-- **No Scott set has a greatest Turing degree.** For every member `X` of a Scott set `S`, the
relativized Kleene tree yields a member `Y ∈ S` not Turing reducible to `X`. -/
theorem exists_not_turingReducible (hS : IsScottSet S) {X : Set ℕ} (hX : X ∈ S) :
    ∃ Y ∈ S, ¬ Y.oracle ≤ᵀ X.oracle := by
  obtain ⟨T, hinf, hred, hno⟩ :=
    exists_turingReducible_infinite_tree_bool_not_turingReducible_branch X
  rw [← encodeTree_def] at hred
  obtain ⟨f, hf, hfS⟩ := hS.exists_isBranch hinf (hS.mem_of_turingReducible hX hred)
  refine ⟨pathSet f, hfS, ?_⟩
  rw [pathSet_def]
  exact hno f hf

end IsScottSet

/-! ### Examples, closure, and non-examples -/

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
  toIsTuringIdeal := isTuringIdeal_sUnion_of_directedOn hC (fun S hSC => (hS S hSC).toIsTuringIdeal)
    hdir
  has_path hT := by
    rintro ⟨S, hSC, hTS⟩
    obtain ⟨f, hf, hfS⟩ := (hS S hSC).has_path hT hTS
    exact ⟨f, hf, S, hSC, hfS⟩

/-- The union of a nonempty directed family of Scott sets is a Scott set. -/
theorem isScottSet_iUnion_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsScottSet (S i)) (hd : Directed (· ⊆ ·) S) : IsScottSet (⋃ i, S i) where
  toIsTuringIdeal := isTuringIdeal_iUnion_of_directed (fun i => (hS i).toIsTuringIdeal) hd
  has_path hT hTU := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hTU
    obtain ⟨f, hf, hfS⟩ := (hS i).has_path hT hi
    exact ⟨f, hf, Set.mem_iUnion.2 ⟨i, hfS⟩⟩

/-- The empty collection is not a Scott set. -/
@[simp]
theorem not_isScottSet_empty : ¬ IsScottSet ∅ :=
  fun h => not_isTuringIdeal_empty h.toIsTuringIdeal

/-- No principal Turing ideal `{Y | Y ≤ᵀ X}` is a Scott set. -/
theorem not_isScottSet_setOf_turingReducible (X : Set ℕ) :
    ¬ IsScottSet {Y : Set ℕ | Y.oracle ≤ᵀ X.oracle} := by
  intro hS
  obtain ⟨Y, hY, hnot⟩ := hS.exists_not_turingReducible (X := X) .rfl
  exact hnot hY

/-- The computable sets `REC` do not form a Scott set. -/
@[simp]
theorem not_isScottSet_REC : ¬ IsScottSet REC :=
  REC_eq_setOf_turingReducible_empty ▸ not_isScottSet_setOf_turingReducible ∅

end TauCeti.SecondOrderArithmetic
