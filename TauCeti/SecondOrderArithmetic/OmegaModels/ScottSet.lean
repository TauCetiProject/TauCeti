/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.RecursiveIn
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
public import TauCeti.SetTheory.Descriptive.Tree.FiniteBranching
import TauCeti.Computability.Hierarchy.Basic

/-!
# Tree encodings and Scott sets

Building on the generic descriptive-tree and König's lemma API in
`TauCeti.SetTheory.Descriptive.Tree.FiniteBranching`, we define tree encodings `encodeTree` into
`ℕ` via `Encodable.encode` and path encodings `pathSet f = {n | f n = true}`, together with the
Turing-reducibility bridge `computableIn_iff_turingReducible_pathSet`.

A **Scott set** is a Turing ideal `S : Set (Set ℕ)` such that every infinite binary tree whose
encoding belongs to `S` has an infinite branch whose coded set `pathSet f` belongs to `S`.
Equivalently, Scott sets are the second-order parts of `ω`-models of `WKL₀`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.encodeTree`, `encodeNatTree`, `pathSet`: encodings of descriptive
  trees and infinite binary branches into `ℕ` and `Set ℕ`.
* `TauCeti.SecondOrderArithmetic.IsScottSet`: Turing ideals in which every coded infinite binary
  tree has an infinite branch whose coded set belongs to the ideal.

## Main results

* `TauCeti.SecondOrderArithmetic.computableIn_iff_turingReducible_pathSet`: a binary sequence
  `f : ℕ → Bool` is `P`-computable if and only if `pathSet f` is Turing reducible to `P`.
* `TauCeti.SecondOrderArithmetic.isScottSet_univ`: `Set.univ` is a Scott set.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §4.6.3.
-/

public section

namespace TauCeti.SecondOrderArithmetic

/-! ### Tree and branch encodings -/

/-- Encode a descriptive tree `T : Descriptive.tree α` as a subset of `ℕ` via `Encodable.encode`.
-/
def encodeTree {α : Type*} [Encodable α] (T : Descriptive.tree α) : Set ℕ :=
  Encodable.encode '' (T : Set (List α))

/-- Encode a tree `T : Descriptive.tree ℕ` as a subset of `ℕ`. -/
abbrev encodeNatTree : Descriptive.tree ℕ → Set ℕ :=
  encodeTree

/-- Code an infinite binary branch `f : ℕ → Bool` as `{n | f n = true}`. -/
def pathSet (f : ℕ → Bool) : Set ℕ :=
  {n | f n = true}

/-- Membership in `encodeTree T` unfolds to image under `Encodable.encode`. -/
theorem mem_encodeTree {α : Type*} [Encodable α] {T : Descriptive.tree α} {n : ℕ} :
    n ∈ encodeTree T ↔ ∃ σ ∈ T, Encodable.encode σ = n :=
  Iff.rfl

/-- The code of a finite sequence lies in `encodeTree T` if and only if the sequence lies in `T`. -/
@[simp]
theorem encode_mem_encodeTree_iff {α : Type*} [Encodable α] {T : Descriptive.tree α}
    {σ : List α} : Encodable.encode σ ∈ encodeTree T ↔ σ ∈ T :=
  Encodable.encode_injective.mem_set_image

/-- Membership in `pathSet f` means `f n = true`. -/
@[simp]
theorem mem_pathSet {f : ℕ → Bool} {n : ℕ} : n ∈ pathSet f ↔ f n = true :=
  Iff.rfl

/-- A sequence `f : ℕ → Bool` is computable relative to `P` if and only if its coded set
`pathSet f` is Turing reducible to `P`. -/
theorem computableIn_iff_turingReducible_pathSet {P : Set ℕ} {f : ℕ → Bool} :
    ComputableIn {P.oracle} f ↔ TuringReducible (pathSet f).oracle P.oracle := by
  rw [← TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible,
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
  refine ⟨fun hf => ⟨f, hf, fun _ => mem_pathSet.symm⟩, ?_⟩
  rintro ⟨b, hb, hbf⟩
  have hbeq : b = f := funext fun n => Bool.eq_iff_iff.2 ((hbf n).trans mem_pathSet)
  exact hbeq ▸ hb

/-! ### Scott sets -/

/-- A **Scott set**: a Turing ideal in which every infinite binary tree whose encoding belongs to
the ideal has an infinite branch whose coded set belongs to the ideal [S, VIII.2; DM, 4.6.3]. -/
structure IsScottSet (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- Every infinite binary tree coded in `S` has an infinite branch coded in `S`. -/
  has_path : ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite → encodeTree T ∈ S →
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ pathSet f ∈ S

/-- The full powerset `Set.univ` of `ℕ` is a Scott set. -/
theorem isScottSet_univ : IsScottSet Set.univ where
  toIsTuringIdeal := isTuringIdeal_univ
  has_path _ hT _ :=
    let ⟨f, hf⟩ := Descriptive.Tree.exists_isBranch_of_infinite_of_finite hT
    ⟨f, hf, Set.mem_univ _⟩

end TauCeti.SecondOrderArithmetic
