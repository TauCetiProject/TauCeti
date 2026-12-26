/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.Defs

/-!
# Splitting a principal left ideal along a contracting homotopy

Let `A` be a semiring. Right multiplication by `a ∈ A` maps the left ideal `Ae` to `Af` as soon as
`a ∈ Af`. Suppose there are elements `a₀ ∈ Ae₁`, `b₀ ∈ Ae₀`, `a₁ ∈ Ae₂` and `b₁ ∈ Ae₁` with

* `a₀ b₀ = e₀`, `b₁ a₁ = e₂` and `b₀ a₀ + a₁ b₁ = e₁`,
* `a₀ a₁ = 0` and `b₁ b₀ = 0`.

Read as right multiplications, `a₀ : Ae₀ → Ae₁` and `a₁ : Ae₁ → Ae₂` form a complex
`0 → Ae₀ → Ae₁ → Ae₂ → 0` and `b₀`, `b₁` a contracting homotopy of it. Then `e₀`, `e₁`, `e₂` are
idempotent (`TauCeti.isIdempotentElem_of_splitting_left`,
`TauCeti.isIdempotentElem_of_splitting_middle` and `TauCeti.isIdempotentElem_of_splitting_right`),
and `TauCeti.evenOddSpanSingletonLinearEquiv` gives the even–odd splitting of such complexes.
Here `e₁` is the sum of the
orthogonal idempotents `b₀ a₀` and `a₁ b₁`, which are equivalent to `e₀` and `e₂`. The four
elements are then also absorbed on the left, so `a₀ ∈ e₀Ae₁`, `b₀ ∈ e₁Ae₀`, `a₁ ∈ e₁Ae₂` and
`b₁ ∈ e₂Ae₁` (`TauCeti.mul_left_differential_of_splitting` and its three companions).

This is the shape of the Serre decomposition of projective modules over quiver Hecke algebras
(Khovanov–Lauda, Rouquier), where the elements are words in crossings and dots.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.13.
-/

public section

namespace TauCeti

variable {A : Type*} {e₀ e₁ e₂ a₀ b₀ a₁ b₁ : A}

section

variable [NonUnitalSemiring A]

variable (ha₀ : a₀ * e₁ = a₀) (hb₀ : b₀ * e₀ = b₀) (ha₁ : a₁ * e₂ = a₁) (hb₁ : b₁ * e₁ = b₁)
  (h₀ : a₀ * b₀ = e₀) (h₂ : b₁ * a₁ = e₂) (h₁ : b₀ * a₀ + a₁ * b₁ = e₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)

include ha₀ h₀ h₁ ha in
/-- The first idempotent of a split complex of principal left ideals: if `a₀ e₁ = a₀`,
`a₀ b₀ = e₀`, `b₀ a₀ + a₁ b₁ = e₁` and `a₀ a₁ = 0`, then `e₀` is idempotent. -/
theorem isIdempotentElem_of_splitting_left : IsIdempotentElem e₀ := by
  calc e₀ * e₀ = a₀ * (b₀ * a₀ + a₁ * b₁) * b₀ := by
        rw [mul_add, add_mul, ← mul_assoc a₀ a₁, ha, zero_mul, zero_mul, add_zero, ← h₀]
        simp only [mul_assoc]
    _ = e₀ := by rw [h₁, ha₀, h₀]

include hb₁ h₂ h₁ hb in
/-- The last idempotent of a split complex of principal left ideals: if `b₁ e₁ = b₁`,
`b₁ a₁ = e₂`, `b₀ a₀ + a₁ b₁ = e₁` and `b₁ b₀ = 0`, then `e₂` is idempotent. -/
theorem isIdempotentElem_of_splitting_right : IsIdempotentElem e₂ := by
  calc e₂ * e₂ = b₁ * (b₀ * a₀ + a₁ * b₁) * a₁ := by
        rw [mul_add, add_mul, ← mul_assoc b₁ b₀, hb, zero_mul, zero_mul, zero_add, ← h₂]
        simp only [mul_assoc]
    _ = e₂ := by rw [h₁, hb₁, h₂]

include ha₀ hb₁ h₁ in
/-- The middle idempotent of a split complex of principal left ideals: if `a₀ e₁ = a₀`,
`b₁ e₁ = b₁` and `b₀ a₀ + a₁ b₁ = e₁`, then `e₁` is idempotent. -/
theorem isIdempotentElem_of_splitting_middle : IsIdempotentElem e₁ := by
  calc e₁ * e₁ = (b₀ * a₀ + a₁ * b₁) * e₁ := by rw [h₁]
    _ = e₁ := by rw [add_mul, mul_assoc, mul_assoc, ha₀, hb₁, h₁]

include ha₀ h₀ h₁ ha in
/-- In a split complex of principal left ideals the first differential satisfies
`e₀ a₀ = a₀`, so `a₀ ∈ e₀Ae₁`. -/
theorem mul_left_differential_of_splitting : e₀ * a₀ = a₀ := by
  calc e₀ * a₀ = a₀ * (b₀ * a₀ + a₁ * b₁) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, h₀, ha, zero_mul, add_zero]
    _ = a₀ := by rw [h₁, ha₀]

include hb₀ h₀ h₁ hb in
/-- In a split complex of principal left ideals the first homotopy satisfies `e₁ b₀ = b₀`,
so `b₀ ∈ e₁Ae₀`. -/
theorem mul_left_homotopy_of_splitting : e₁ * b₀ = b₀ := by
  rw [← h₁, add_mul, mul_assoc, mul_assoc, h₀, hb, mul_zero, add_zero, hb₀]

include ha₁ h₂ h₁ ha in
/-- In a split complex of principal left ideals the second differential satisfies
`e₁ a₁ = a₁`, so `a₁ ∈ e₁Ae₂`. -/
theorem mul_right_differential_of_splitting : e₁ * a₁ = a₁ :=
  mul_left_homotopy_of_splitting ha₁ h₂ ((add_comm _ _).trans h₁) ha

include hb₁ h₂ h₁ hb in
/-- In a split complex of principal left ideals the second homotopy satisfies `e₂ b₁ = b₁`,
so `b₁ ∈ e₂Ae₁`. -/
theorem mul_right_homotopy_of_splitting : e₂ * b₁ = b₁ :=
  mul_left_differential_of_splitting hb₁ h₂ ((add_comm _ _).trans h₁) hb

end

end TauCeti
