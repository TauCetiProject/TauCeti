/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Jump.Low
public import TauCeti.Computability.Problem.KonigLemma
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
import TauCeti.SecondOrderArithmetic.OmegaModels.ConeAvoidance
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree
import TauCeti.SecondOrderArithmetic.OmegaModels.LowBasis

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
the full powerset `Set.univ` is a Scott set (by König's lemma); directed unions of Scott sets
are Scott sets; and iterating basis theorems via dovetailing yields countable Scott sets inside
suitable Turing-downward-closed classes, including low Scott sets (via the relativized Low Basis
Theorem) and cone-avoiding Scott sets (via the Relativized Simultaneous Cone Avoidance Basis
Theorem).

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsScottSet`: a Turing ideal containing a coded infinite path
  through every infinite binary tree whose code belongs to it.

## Main results

* `TauCeti.SecondOrderArithmetic.isScottSet_iff`: characterization as a Turing ideal together
  with closure under paths through coded infinite binary trees.
* `TauCeti.ReverseMathematics.modelsProblem_wkl_iff_isScottSet`,
  `TauCeti.ReverseMathematics.isScottSet_iff_modelsProblem_wkl`: `ω`-model characterization of
  `Problem.wkl`.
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
* `TauCeti.SecondOrderArithmetic.exists_isScottSet_mem_subset`: general basis-preserving
  construction of a countable Scott set inside a Turing-downward-closed class.
* `TauCeti.SecondOrderArithmetic.exists_isScottSet_mem_forall_jump_turingReducible`,
  `TauCeti.SecondOrderArithmetic.exists_low_scottSet_mem`,
  `TauCeti.SecondOrderArithmetic.exists_low_scottSet`: countable Scott sets bounded in jump, and
  low Scott sets.
* `TauCeti.SecondOrderArithmetic.exists_isScottSet_mem_forall_notMem`,
  `TauCeti.SecondOrderArithmetic.exists_isScottSet_mem_notMem`: countable cone-avoiding Scott
  sets.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§2.8, 4.6, 5.6.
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

end TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

open TauCeti.SecondOrderArithmetic

/-- A Turing ideal satisfies `Problem.wkl` iff it is a Scott set. -/
theorem modelsProblem_wkl_iff_isScottSet {S : Set (Set ℕ)} (hS : IsTuringIdeal S) :
    ModelsProblem S Problem.wkl ↔ IsScottSet S := by
  refine ⟨fun h => isScottSet_iff.2 ⟨hS, fun {T} hT hTS => ?_⟩,
    fun h => modelsProblem_iff.2 fun X hX hXS => ?_⟩
  · obtain ⟨Y, hY, hYS⟩ := modelsProblem_iff.1 h (encodeTree T)
      (Problem.encodeTree_mem_instances_wkl.2 hT) hTS
    obtain ⟨T', -, hT'eq, f, hf, rfl⟩ := Problem.mem_solutions_wkl.1 hY
    exact ⟨f, encodeTree_injective hT'eq ▸ hf, hYS⟩
  · obtain ⟨T, hT, rfl⟩ := Problem.mem_instances_wkl.1 hX
    obtain ⟨f, hf, hfS⟩ := h.has_path hT hXS
    exact ⟨pathSet f, Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hfS⟩

/-- A collection of sets is a Scott set iff it is a Turing ideal satisfying `Problem.wkl`. -/
theorem isScottSet_iff_modelsProblem_wkl {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧ ModelsProblem S Problem.wkl :=
  ⟨fun h => ⟨h.toIsTuringIdeal, (modelsProblem_wkl_iff_isScottSet h.toIsTuringIdeal).2 h⟩,
   fun ⟨hT, hW⟩ => (modelsProblem_wkl_iff_isScottSet hT).1 hW⟩

end TauCeti.ReverseMathematics

namespace TauCeti.SecondOrderArithmetic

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

/-! ### Basis-preserving, low, and cone-avoiding Scott sets -/

/-- **Basis-preserving Scott set construction**: if `C` is downward closed under Turing
reducibility, contains `A₀`, and for every `A ∈ C` and every infinite `A`-computable binary tree
`T` contains `(pathSet f).join A` for some infinite path `f` of `T`, then there is a countable
Scott set `S ⊆ C` containing `A₀` [S, VIII.2.18, VIII.2.24; DM, 4.6.13, 5.6.14(3)]. -/
theorem exists_isScottSet_mem_subset {C : Set (Set ℕ)} {A₀ : Set ℕ} (hA₀ : A₀ ∈ C)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hstep : ∀ ⦃A : Set ℕ⦄, A ∈ C → ∀ ⦃T : Set (List Bool)⦄, IsInfiniteBinaryTree T →
      (encodeTree T).oracle ≤ᵀ A.oracle →
      ∃ f : ℕ → Bool, IsPath f T ∧ (pathSet f).join A ∈ C) :
    ∃ S : Set (Set ℕ), IsScottSet S ∧ S.Countable ∧ A₀ ∈ S ∧ S ⊆ C := by
  obtain ⟨S, hTI, hcnt, hA₀S, hSC, hclosed⟩ :=
    exists_isTuringIdeal_mem_subset (P := ReverseMathematics.Problem.wkl) hA₀ hdown
      (fun A X hA hX hXA => by
        obtain ⟨T, hT, rfl⟩ := ReverseMathematics.Problem.mem_instances_wkl.1 hX
        obtain ⟨f, hf, hC⟩ := hstep hA hT hXA
        exact ⟨pathSet f, ReverseMathematics.Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hf⟩, hC⟩)
  exact ⟨S, (ReverseMathematics.modelsProblem_wkl_iff_isScottSet hTI).1 hclosed, hcnt, hA₀S, hSC⟩

/-- Every set `A` with `A' ≤ᵀ g` belongs to a countable Scott set whose members all satisfy
`Y' ≤ᵀ g`, obtained by iterating the relativized Low Basis Theorem
[S, VIII.2.18; DM, 5.6.14(3)]. -/
theorem exists_isScottSet_mem_forall_jump_turingReducible {A : Set ℕ} {g : ℕ →. ℕ}
    (hAg : A.jump.oracle ≤ᵀ g) :
    ∃ S : Set (Set ℕ), IsScottSet S ∧ S.Countable ∧ A ∈ S ∧
      ∀ Y ∈ S, Y.jump.oracle ≤ᵀ g := by
  refine exists_isScottSet_mem_subset (C := {Y : Set ℕ | Y.jump.oracle ≤ᵀ g}) hAg
    (fun _ _ hY hle => (Set.turingReducible_jump_jump hle).trans hY) ?_
  intro B hB T hT hTB
  let T' : Descriptive.tree Bool := ⟨T, isTree_def.1 hT.isTree⟩
  obtain ⟨f, hf, hred⟩ := low_basis_theorem B T' hT.infinite (encodeTree_def (T := T) ▸ hTB)
  exact ⟨f, isPath_iff.2 (Descriptive.Tree.mem_body.1 hf), by
    rw [pathSet_def]
    exact hred.trans hB⟩

/-- Every low set belongs to a countable Scott set consisting entirely of low sets
[S, VIII.2.18; DM, 5.6.14(3)]. -/
theorem exists_low_scottSet_mem {A : Set ℕ} (hA : A.Low) :
    ∃ S : Set (Set ℕ), IsScottSet S ∧ S.Countable ∧ A ∈ S ∧ ∀ X ∈ S, X.Low := by
  obtain ⟨S, hS, hcnt, hAS, hbound⟩ :=
    exists_isScottSet_mem_forall_jump_turingReducible (Set.low_iff_jump_turingReducible.1 hA)
  exact ⟨S, hS, hcnt, hAS, fun X hX => Set.low_iff_jump_turingReducible.2 (hbound X hX)⟩

/-- There exists a Scott set consisting entirely of low sets [S, VIII.2.18; DM, 5.6.14(3)]. -/
theorem exists_low_scottSet :
    ∃ S : Set (Set ℕ), IsScottSet S ∧ ∀ X ∈ S, X.Low :=
  let ⟨S, hS, _, _, hlow⟩ := exists_low_scottSet_mem Set.low_empty
  ⟨S, hS, hlow⟩

/-- **Cone-avoiding Scott set** (Simpson, Theorem VIII.2.24): given an oracle `X` and a countable
family `C : ι → Set ℕ` with `∀ i, ¬ (C i ≤ᵀ X)`, there is a countable Scott set containing `X` and
omitting every `C i`. -/
theorem exists_isScottSet_mem_forall_notMem {ι : Type*} [Countable ι] {X : Set ℕ}
    {C : ι → Set ℕ} (hCX : ∀ i : ι, ¬ (C i).oracle ≤ᵀ X.oracle) :
    ∃ S : Set (Set ℕ), IsScottSet S ∧ S.Countable ∧ X ∈ S ∧ ∀ i : ι, C i ∉ S := by
  let 𝒞 : Set (Set ℕ) := {Y : Set ℕ | ∀ i : ι, ¬ (C i).oracle ≤ᵀ Y.oracle}
  obtain ⟨S, hS, hcnt, hXS, hsub⟩ :=
    exists_isScottSet_mem_subset (C := 𝒞) hCX
      (fun _ _ hY hle i h => hY i (h.trans hle))
      (fun A hA T hT hTA => by
        let T' : Descriptive.tree Bool := ⟨T, isTree_def.1 hT.isTree⟩
        obtain ⟨f, hf, havoid⟩ := exists_path_forall_not_turingReducible_join A C hA T'
          hT.infinite (encodeTree_def (T := T) ▸ hTA)
        exact ⟨f, isPath_iff.2 (Descriptive.Tree.mem_body.1 hf), by
          rw [pathSet_def]
          exact havoid⟩)
  exact ⟨S, hS, hcnt, hXS, fun i hi => hsub hi i (TuringReducible.refl _)⟩

/-- If `C` is not Turing reducible to `X`, there is a countable Scott set containing `X` and
omitting `C`. -/
theorem exists_isScottSet_mem_notMem {X C : Set ℕ} (hCX : ¬ C.oracle ≤ᵀ X.oracle) :
    ∃ S : Set (Set ℕ), IsScottSet S ∧ S.Countable ∧ X ∈ S ∧ C ∉ S :=
  let ⟨S, hS, hcnt, hXS, hnot⟩ :=
    exists_isScottSet_mem_forall_notMem (C := fun _ : Unit => C) (fun _ => hCX)
  ⟨S, hS, hcnt, hXS, hnot ()⟩

end TauCeti.SecondOrderArithmetic
