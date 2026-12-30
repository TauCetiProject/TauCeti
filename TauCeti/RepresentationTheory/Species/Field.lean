/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Cartan
public import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Basis.MulOpposite
import Mathlib.LinearAlgebra.Dimension.Free
-- The public matrix characterization needs finite indices. The definition does not.
import all Mathlib.LinearAlgebra.Matrix.Symmetrizable

/-!
# Species over a common field

The ground field acts through the center of every vertex division algebra. Its actions
on each arrow through the two endpoints agree. Consequently, weighting each rank of an
arrow by the dimension of the corresponding division algebra gives the same number,
the ground-field dimension of the arrow. The vertex dimensions therefore symmetrize
the Cartan matrix, even if both orientations occur.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, Definition 3.3
and Proposition 3.6 (arXiv:1109.2107v1, Definition 2.3 and Proposition 2.6).
-/

public section

open Module

universe u v w

namespace TauCeti

/-- A species over a central field. The ground action on every bimodule agrees
with the actions through both division algebras. -/
structure FieldSpecies (k : Type w) [Field k] (ι : Type v) extends Species.{u} ι where
  [algebra : ∀ i, Algebra k (D i)]
  [finiteDivision : ∀ i, Module.Finite k (D i)]
  [groundModule : ∀ i j, Module k (M i j)]
  [leftTower : ∀ i j, IsScalarTower k (D j) (M i j)]
  [rightTower : ∀ i j, IsScalarTower k (D i)ᵐᵒᵖ (M i j)]

attribute [instance] FieldSpecies.algebra FieldSpecies.finiteDivision
  FieldSpecies.groundModule FieldSpecies.leftTower FieldSpecies.rightTower

namespace FieldSpecies

variable {k ι : Type*} [Field k] (S : FieldSpecies k ι)

/-- Arrow spaces are finite over the ground field by restriction of scalars. -/
instance finiteArrow (i j : ι) : Module.Finite k (S.M i j) :=
  Module.Finite.trans (S.D j) _

/-- The source weight times the right rank counts the arrow over the ground field. -/
theorem finrank_mul_finrank_right (i j : ι) :
    finrank k (S.D i) * finrank (S.D i)ᵐᵒᵖ (S.M i j) = finrank k (S.M i j) := by
  simpa only [MulOpposite.finrank] using finrank_mul_finrank k (S.D i)ᵐᵒᵖ (S.M i j)

/-- The two endpoint weights balance the relative valuation of every arrow. -/
theorem valuation_balance (i j : ι) :
    finrank k (S.D i) * (S.valuation i j).1 =
      finrank k (S.D j) * (S.valuation i j).2 := by
  rw [Species.valuation_fst, Species.valuation_snd, finrank_mul_finrank_right,
    finrank_mul_finrank]

variable [DecidableEq ι]

/-- The weighted Cartan entry counts both ordered pairs over the ground field. -/
theorem finrank_mul_cartanMatrix_apply (i j : ι) :
    (finrank k (S.D i) : ℤ) * S.cartanMatrix i j =
      (if i = j then 2 * (finrank k (S.D i) : ℤ) else 0) -
        ((finrank k (S.M i j) + finrank k (S.M j i) : ℕ) : ℤ) := by
  rw [Species.cartanMatrix_apply, mul_sub, ← Nat.cast_mul, Nat.mul_add,
    Species.valuation_fst, Species.valuation_snd, finrank_mul_finrank_right,
    finrank_mul_finrank]
  simp [mul_comm]

/-- Vertex dimensions symmetrize the Cartan matrix. -/
theorem finrank_mul_cartanMatrix (i j : ι) :
    (finrank k (S.D i) : ℤ) * S.cartanMatrix i j =
      (finrank k (S.D j) : ℤ) * S.cartanMatrix j i := by
  by_cases h : i = j
  · subst j
    rfl
  simp [finrank_mul_cartanMatrix_apply, h, Ne.symm h, add_comm]

/-- The Cartan matrix of a field species is positively symmetrizable. -/
theorem isPosSymmetrizable_cartanMatrix : S.cartanMatrix.IsPosSymmetrizable :=
  ⟨fun i ↦ finrank k (S.D i), fun _ ↦ Int.natCast_pos.mpr (Module.finrank_pos),
    S.finrank_mul_cartanMatrix⟩

end FieldSpecies

end TauCeti
