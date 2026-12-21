/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.Length

/-!
# Lengths in a cyclic six-term exact sequence

The alternating sum of lengths in a cyclic six-term exact sequence vanishes, including for
infinite lengths when expressed as an equality of sums in `ℕ∞`. When the two outer pairs have
finite length, the remaining two terms have finite length and the signed Euler characteristic
is additive. This is the length calculation in the additivity of the Herbrand quotient of a
short exact sequence of two-periodic complexes.

Adapted from Paul-Lez/GromovWitten, `GromovWitten/Algebra/Herbrand.lean` (Apache 2.0).

## References

* Stacks Project, Lemma 42.2.3 (periodic complexes).
-/

public section

namespace TauCeti

variable {R A₀ B₀ C₀ A₁ B₁ C₁ : Type*} [Ring R]
  [AddCommGroup A₀] [Module R A₀] [AddCommGroup B₀] [Module R B₀]
  [AddCommGroup C₀] [Module R C₀] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup C₁] [Module R C₁]

variable {f₀ : A₀ →ₗ[R] B₀} {g₀ : B₀ →ₗ[R] C₀} {δ₀ : C₀ →ₗ[R] A₁}
  {f₁ : A₁ →ₗ[R] B₁} {g₁ : B₁ →ₗ[R] C₁} {δ₁ : C₁ →ₗ[R] A₀}

/-- In a cyclic six-term exact sequence, the sum of the lengths at alternate positions equals
that at the remaining positions, without a finite-length hypothesis. -/
theorem length_add_length_add_length_eq_of_cyclic_exact
    (h₀ : Function.Exact f₀ g₀) (h₁ : Function.Exact g₀ δ₀) (h₂ : Function.Exact δ₀ f₁)
    (h₃ : Function.Exact f₁ g₁) (h₄ : Function.Exact g₁ δ₁) (h₅ : Function.Exact δ₁ f₀) :
    Module.length R A₀ + Module.length R C₀ + Module.length R B₁ =
      Module.length R B₀ + Module.length R A₁ + Module.length R C₁ := by
  rw [f₀.length_eq_length_ker_add_length_range, g₀.length_eq_length_ker_add_length_range,
    δ₀.length_eq_length_ker_add_length_range, f₁.length_eq_length_ker_add_length_range,
    g₁.length_eq_length_ker_add_length_range, δ₁.length_eq_length_ker_add_length_range,
    h₀.linearMap_ker_eq, h₁.linearMap_ker_eq, h₂.linearMap_ker_eq,
    h₃.linearMap_ker_eq, h₄.linearMap_ker_eq, h₅.linearMap_ker_eq]
  ac_rfl

/-- In a cyclic exact sequence `A₀ → B₀ → C₀ → A₁ → B₁ → C₁ → A₀`, if the `A` and `C`
terms have finite length, the `B` terms do as well and their signed difference is the sum of
those of `A` and `C`. -/
theorem length_difference_of_cyclic_exact
    (h₀ : Function.Exact f₀ g₀) (h₁ : Function.Exact g₀ δ₀) (h₂ : Function.Exact δ₀ f₁)
    (h₃ : Function.Exact f₁ g₁) (h₄ : Function.Exact g₁ δ₁) (h₅ : Function.Exact δ₁ f₀)
    (ha₀ : Module.length R A₀ ≠ ⊤) (ha₁ : Module.length R A₁ ≠ ⊤)
    (hc₀ : Module.length R C₀ ≠ ⊤) (hc₁ : Module.length R C₁ ≠ ⊤) :
    Module.length R B₀ ≠ ⊤ ∧ Module.length R B₁ ≠ ⊤ ∧
      ((Module.length R B₀).toNat : ℤ) - (Module.length R B₁).toNat =
        ((Module.length R A₀).toNat : ℤ) - (Module.length R A₁).toNat +
          (((Module.length R C₀).toNat : ℤ) - (Module.length R C₁).toNat) := by
  have hb₀ : Module.length R B₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simpa [ENat.add_eq_top] using And.intro ha₀ hc₀)
      (length_le_add_of_exact h₀)
  have hb₁ : Module.length R B₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simpa [ENat.add_eq_top] using And.intro ha₁ hc₁)
      (length_le_add_of_exact h₃)
  refine ⟨hb₀, hb₁, ?_⟩
  have h := congrArg ENat.toNat
    (length_add_length_add_length_eq_of_cyclic_exact h₀ h₁ h₂ h₃ h₄ h₅)
  rw [ENat.toNat_add (by simp [ENat.add_eq_top, ha₀, hc₀]) hb₁,
    ENat.toNat_add ha₀ hc₀, ENat.toNat_add (by simp [ENat.add_eq_top, hb₀, ha₁]) hc₁,
    ENat.toNat_add hb₀ ha₁] at h
  omega

end TauCeti
