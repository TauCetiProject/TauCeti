/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Multiplication by kernel elements on square-zero surjections

For a surjective ring homomorphism `π : B →+* T` whose kernel has square zero (`(ker π)² = ⊥`)
and an element `μ ∈ ker π`, multiplication by `μ` in `B` descends along `π` to a well-defined
additive homomorphism `RingHom.squareZeroMul : T →+ B` sending `π x ↦ μ * x`.

## Main declarations

* `RingHom.squareZeroMul`: the additive map `T →+ B` sending `π x ↦ μ * x`.
* `RingHom.squareZeroMul_apply`, `RingHom.map_squareZeroMul`, `RingHom.mul_squareZeroMul`:
  evaluation on `π x`, kernel membership, and compatibility with multiplication in `B`.
* `RingHom.squareZeroMul_eq_of_eq_mul`: if `μ₁ = c * μ₂` in `B`, then `squareZeroMul` for `μ₁` at
  `t` equals `squareZeroMul` for `μ₂` at `π c * t`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/GenericFibre.lean` (`New.Variety.thickeningOver.mulMu`,
`New.Variety.thickeningOver.mulMu_proj_mul`, `New.Variety.thickeningOver.exact_mulMu_proj`) and
commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean` (`New.Variety.thickeningOver.mulMu_twist`).
-/

public section

namespace RingHom

section SquareZeroMul

variable {B T : Type*} [CommRing B] [CommRing T]

section Mul

variable (π : B →+* T) (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)
  (μ : B) (hμ : π μ = 0)

/-- For a surjective ring homomorphism `π : B →+* T` with `(ker π)² = ⊥` and `μ ∈ ker π`, the
additive map `T →+ B` sending `π x ↦ μ * x`. -/
noncomputable def squareZeroMul : T →+ B :=
  π.toAddMonoidHom.liftOfSurjective hπ
    ⟨AddMonoidHom.mulLeft μ, fun x hx ↦ by
      rw [AddMonoidHom.mem_ker] at hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft]
      have h := Ideal.mul_mem_mul (RingHom.mem_ker.mpr hμ) ((RingHom.mem_ker (f := π)).mpr hx)
      rwa [← pow_two, hsq, Ideal.mem_bot] at h⟩

@[simp]
theorem squareZeroMul_apply (x : B) :
    π.squareZeroMul hπ hsq μ hμ (π x) = μ * x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- The image of `squareZeroMul` lies in the kernel of `π`. -/
@[simp]
theorem map_squareZeroMul (t : T) :
    π (π.squareZeroMul hπ hsq μ hμ t) = 0 := by
  obtain ⟨x, rfl⟩ := hπ t
  rw [squareZeroMul_apply, map_mul, hμ, zero_mul]

/-- Multiplication in `B` acts on `squareZeroMul` through `π`. -/
@[simp]
theorem mul_squareZeroMul (b : B) (t : T) :
    b * π.squareZeroMul hπ hsq μ hμ t = π.squareZeroMul hπ hsq μ hμ (π b * t) := by
  obtain ⟨y, rfl⟩ := hπ t
  rw [← map_mul, squareZeroMul_apply, squareZeroMul_apply, mul_left_comm]

end Mul

/-- If `μ₁ = c * μ₂` in `B`, then `squareZeroMul` for `μ₁` at `t` equals `squareZeroMul` for `μ₂`
at `π c * t`. -/
theorem squareZeroMul_eq_of_eq_mul (π : B →+* T) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π ^ 2 = ⊥) {μ₁ μ₂ c : B} (hμ₁ : π μ₁ = 0) (hμ₂ : π μ₂ = 0)
    (h : μ₁ = c * μ₂) (t : T) :
    π.squareZeroMul hπ hsq μ₁ hμ₁ t = π.squareZeroMul hπ hsq μ₂ hμ₂ (π c * t) := by
  obtain ⟨y, rfl⟩ := hπ t
  rw [← mul_squareZeroMul, squareZeroMul_apply, squareZeroMul_apply, h, mul_assoc]

end SquareZeroMul

end RingHom
