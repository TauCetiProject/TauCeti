/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic

/-!
# Acyclicity from a strictly decreasing rank

A function on the vertices of a quiver with values in a preorder that decreases strictly along
every arrow does not increase along any path, so a closed path of positive length would give a
value strictly below itself. Hence a quiver with such a rank function is acyclic.

## Main statements

* `TauCeti.Quiver.isAcyclic_of_forall_hom_lt`: a quiver with a function on its vertices that
  decreases strictly along every arrow is acyclic.
-/

public section

namespace TauCeti.Quiver

open _root_.Quiver

universe u v

variable {V : Type u} [_root_.Quiver.{v} V] {α : Type*} [Preorder α] {f : V → α}

/-- A quiver with a function on its vertices, with values in a preorder, that decreases strictly
along every arrow is acyclic. -/
theorem isAcyclic_of_forall_hom_lt (hf : ∀ ⦃a b : V⦄, (a ⟶ b) → f b < f a) :
    IsAcyclic V := by
  -- Along a path, `f` does not increase.
  have hle {a b : V} (p : Path a b) : f b ≤ f a := by
    induction p with
    | nil => exact le_rfl
    | cons _ e ih => exact (hf e).le.trans ih
  refine isAcyclic_def.2 fun a p ↦ ?_
  cases p with
  | nil => rfl
  | cons p e => exact absurd ((hf e).trans_le (hle p)) (lt_irrefl _)

end TauCeti.Quiver
