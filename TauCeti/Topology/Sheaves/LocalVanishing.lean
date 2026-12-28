/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.LocallyInjective

/-!
# Simultaneous local vanishing of presheaf sections

For presheaves with zero-preserving restrictions, a common vanishing neighbourhood at each point
gives a covering sieve on which all the sections restrict to zero.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace TopCat.Presheaf

/-- If each point of `V` has a neighbourhood in `V` on which all sections of the family restrict
to zero, there is a covering sieve of `V` on which they all restrict to zero. -/
theorem exists_sieve_map_eq_zero {X : Type*} [TopologicalSpace X] {V : Opens X}
    {A : Type*} [Category* A] {FC : A → A → Type*} {CC : A → Type*}
    [∀ M N, FunLike (FC M N) (CC M) (CC N)] [ConcreteCategory A FC]
    [∀ M, Zero (CC M)] [∀ M N, ZeroHomClass (FC M N) (CC M) (CC N)]
    {ι : Type*} (P : ι → (Opens X)ᵒᵖ ⥤ A)
    (y : ∀ k, CC ((P k).obj (op V)))
    (h : ∀ x ∈ V, ∃ W, x ∈ W ∧ ∃ h : W ≤ V, ∀ k,
      (P k).map (homOfLE h).op (y k) = 0) :
    ∃ S ∈ Opens.grothendieckTopology X V, ∀ ⦃W⦄ (f : W ⟶ V), S f → ∀ k,
      (P k).map f.op (y k) = 0 := by
  let S : Sieve V :=
    { arrows := fun _ f ↦ ∀ k, CategoryTheory.Presheaf.equalizerSieve (F := P k)
        (X := op V) (y k) 0 f
      downward_closed := fun {W W'} _ hf g k ↦ Sieve.downward_closed _ (hf k) g }
  refine ⟨S, fun x hx ↦ ?_, fun _ _ hf k ↦ ?_⟩
  · obtain ⟨W, hxW, h, hW⟩ := h x hx
    refine ⟨W, homOfLE h, fun k ↦ ?_, hxW⟩
    simpa [CategoryTheory.Presheaf.equalizerSieve_apply] using hW k
  · simpa [CategoryTheory.Presheaf.equalizerSieve_apply] using hf k

end TopCat.Presheaf
