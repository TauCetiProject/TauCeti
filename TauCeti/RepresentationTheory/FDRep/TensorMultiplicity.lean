/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character

/-!
# Tensor product multiplicities from characters

For a finite group whose order is invertible in the field `k`, the dimension of `X ⊗ Y ⟶ Z` for
finite-dimensional representations `X`, `Y`, `Z` is the average of `χ_X(g) χ_Y(g) χ_Z(g⁻¹)`, as an
element of `k`.

## Main results

* `FDRep.card_inv_mul_sum_char_mul_char_mul_char_inv`: this formula.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.3.
-/

public section

open CategoryTheory MonoidalCategory

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]

/-- **Tensor product multiplicities from characters**: the average of `χ_X(g) χ_Y(g) χ_Z(g⁻¹)`
over the group is the dimension of `X ⊗ Y ⟶ Z`. -/
theorem card_inv_mul_sum_char_mul_char_mul_char_inv (X Y Z : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, X.character g * Y.character g * Z.character g⁻¹ =
      Module.finrank k (X ⊗ Y ⟶ Z) := by
  rw [← scalar_product_char_eq_finrank_equivariant, ← Equiv.sum_comp (Equiv.inv G)]
  simp [mul_comm]

end FDRep
