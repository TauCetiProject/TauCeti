/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Morphisms out of tensor products of representations

This file records the equivariance of a morphism out of a tensor product of representations
carrying the diagonal action, evaluated on pure tensors.
-/

public section

universe u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- A morphism out of a tensor product of representations intertwines the diagonal action on
pure tensors with the action on the target. -/
theorem ρ_hom_tmul {M N P : Rep.{u} k G} (μ : M ⊗ N ⟶ P) (x : G) (a : M) (b : N) :
    P.ρ x (μ.hom (a ⊗ₜ[k] b)) = μ.hom (M.ρ x a ⊗ₜ[k] N.ρ x b) := by
  rw [← hom_comm_apply]
  simp [tensor_ρ, Representation.tprod_apply]

end Rep
