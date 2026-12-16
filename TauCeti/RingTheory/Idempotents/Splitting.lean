/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic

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
and `TauCeti.prodSpanSingletonLinearEquiv` identifies `Ae₀ × Ae₂` with `Ae₁`, by
`(x, z) ↦ x a₀ + z b₁`, with inverse `w ↦ (w b₀, w a₁)`. Equivalently, `e₁` is the sum of the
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

variable {A : Type*} [Semiring A] {e₀ e₁ e₂ a₀ b₀ a₁ b₁ : A}

section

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

include hb₀ ha₁ h₀ h₂ h₁ ha hb in
/-- The middle idempotent of a split complex of principal left ideals: if `b₀ e₀ = b₀`,
`a₁ e₂ = a₁`, `a₀ b₀ = e₀`, `b₁ a₁ = e₂`, `b₀ a₀ + a₁ b₁ = e₁`, `a₀ a₁ = 0` and `b₁ b₀ = 0`, then
`e₁` is idempotent. -/
theorem isIdempotentElem_of_splitting_middle : IsIdempotentElem e₁ := by
  rw [IsIdempotentElem, ← h₁]
  calc (b₀ * a₀ + a₁ * b₁) * (b₀ * a₀ + a₁ * b₁)
      = b₀ * (a₀ * b₀) * a₀ + b₀ * (a₀ * a₁) * b₁ + a₁ * (b₁ * b₀) * a₀ +
          a₁ * (b₁ * a₁) * b₁ := by
        simp only [mul_add, add_mul, mul_assoc]
        abel
    _ = b₀ * a₀ + a₁ * b₁ := by
        rw [h₀, h₂, ha, hb, hb₀, ha₁]
        simp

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
theorem mul_right_differential_of_splitting : e₁ * a₁ = a₁ := by
  rw [← h₁, add_mul, mul_assoc, mul_assoc, ha, h₂, mul_zero, zero_add, ha₁]

include hb₁ h₂ h₁ hb in
/-- In a split complex of principal left ideals the second homotopy satisfies `e₂ b₁ = b₁`,
so `b₁ ∈ e₂Ae₁`. -/
theorem mul_right_homotopy_of_splitting : e₂ * b₁ = b₁ := by
  calc e₂ * b₁ = b₁ * (b₀ * a₀ + a₁ * b₁) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hb, h₂, zero_mul, zero_add]
    _ = b₁ := by rw [h₁, hb₁]

/-- **Splitting `Ae₁` as `Ae₀ ⊕ Ae₂`.** Given `a₀ ∈ Ae₁`, `b₀ ∈ Ae₀`, `a₁ ∈ Ae₂` and `b₁ ∈ Ae₁`
with `a₀ b₀ = e₀`, `b₁ a₁ = e₂`, `b₀ a₀ + a₁ b₁ = e₁`, `a₀ a₁ = 0` and `b₁ b₀ = 0`, the map
`(x, z) ↦ x a₀ + z b₁` is an isomorphism of left modules `Ae₀ × Ae₂ ≃ Ae₁`, with inverse
`w ↦ (w b₀, w a₁)`. -/
def prodSpanSingletonLinearEquiv :
    ((Ideal.span {e₀} : Ideal A) × (Ideal.span {e₂} : Ideal A)) ≃ₗ[A]
      (Ideal.span {e₁} : Ideal A) where
  toFun x := ⟨x.1 * a₀ + x.2 * b₁, Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨a₀, ha₀⟩))
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨b₁, hb₁⟩))⟩
  map_add' x x' := Subtype.ext (by simp [add_mul, add_add_add_comm])
  map_smul' c x := Subtype.ext (by simp [mul_add, mul_assoc])
  invFun w := (⟨w * b₀, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨b₀, hb₀⟩)⟩,
    ⟨w * a₁, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨a₁, ha₁⟩)⟩)
  left_inv x := by
    have hx₁ := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).1 x.1.property
    have hx₂ := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).1 x.2.property
    ext
    · simp [add_mul, mul_assoc, h₀, hb, hx₁]
    · simp [add_mul, mul_assoc, ha, h₂, hx₂]
  right_inv w := by
    have hw := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_splitting_middle hb₀ ha₁ h₀ h₂ h₁ ha hb)).1 w.property
    ext
    simp [mul_assoc, ← mul_add, h₁, hw]

@[simp]
theorem coe_prodSpanSingletonLinearEquiv_apply
    (x : (Ideal.span {e₀} : Ideal A) × (Ideal.span {e₂} : Ideal A)) :
    (prodSpanSingletonLinearEquiv ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb x : A) =
      (x.1 : A) * a₀ + (x.2 : A) * b₁ :=
  (rfl)

@[simp]
theorem coe_prodSpanSingletonLinearEquiv_symm_apply_fst (w : (Ideal.span {e₁} : Ideal A)) :
    ((prodSpanSingletonLinearEquiv ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb).symm w).1 = (w : A) * b₀ :=
  (rfl)

@[simp]
theorem coe_prodSpanSingletonLinearEquiv_symm_apply_snd (w : (Ideal.span {e₁} : Ideal A)) :
    ((prodSpanSingletonLinearEquiv ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb).symm w).2 = (w : A) * a₁ :=
  (rfl)

end

end TauCeti
