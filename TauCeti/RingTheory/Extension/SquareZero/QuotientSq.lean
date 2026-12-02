/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Extension.SquareZero.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Square-zero extensions from quotients by squared kernels

For an `A`-algebra map `θ : R →ₐ[A] B` of commutative rings, `R ⧸ (ker θ)²` projects to `B` with
square-zero kernel. When `θ` is surjective and `θ μ = 0`, multiplication by `μ` descends to
`B →+ R ⧸ (ker θ)²`, compatible with the quotient action. When `ker θ = Ideal.span {ξ}` with `ξ`
regular and `IsUnit (θ τ)`, multiplication by `ξ * τ` identifies `B` with the kernel, assembling
`R ⧸ (ker θ)²` into a `TauCeti.SquareZeroExtension A B B`.

## Main definitions and results

* `TauCeti.SquareZeroExtension.quotientSqProj`, `quotientSqProj_mk`, `quotientSqProj_surjective`,
  `ker_quotientSqProj_sq`: the projection `R ⧸ (ker θ)² →ₐ[A] B`, its surjectivity when `θ` is
  surjective, and its square-zero kernel.
* `TauCeti.SquareZeroExtension.quotientSqMul`, `quotientSqMul_apply`,
  `quotientSqProj_quotientSqMul`, `mul_quotientSqMul`, `quotientSqMul_eq_mk_mul_iff`: the additive
  map `B →+ R ⧸ (ker θ)²` induced by multiplication by `μ ∈ ker θ` and its kernel-generator
  characterization when `ker θ = Ideal.span {ξ}` with `ξ` regular.
* `TauCeti.SquareZeroExtension.ofPrincipalKer`, `ofPrincipalKer_π`, `ofPrincipalKer_ι_apply`: the
  `SquareZeroExtension A B B` on `R ⧸ (ker θ)²` for a surjective `θ` with principal regular kernel
  `Ideal.span {ξ}` and `IsUnit (θ τ)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/GenericFibre.lean` (`New.Variety.PadicTest.thickeningProj`,
`New.Variety.PadicTest.ker_thickeningProj_sq`, `New.Variety.thickeningOver.mulMu`,
`New.Variety.thickeningOver.mulMu_proj_mul`, `New.Variety.thickeningOver.exact_mulMu_proj`).
-/

public section

noncomputable section

universe u v w

namespace TauCeti.SquareZeroExtension

variable {A : Type u} {R : Type w} {B : Type v} [CommRing A] [CommRing R] [CommRing B]
  [Algebra A R] [Algebra A B]

/-- The `A`-algebra homomorphism `R ⧸ (ker θ)² →ₐ[A] B` induced by `θ : R →ₐ[A] B`. -/
def quotientSqProj (θ : R →ₐ[A] B) : R ⧸ RingHom.ker θ.toRingHom ^ 2 →ₐ[A] B :=
  Ideal.Quotient.liftₐ (RingHom.ker θ.toRingHom ^ 2) θ fun _ ha ↦
    Ideal.pow_le_self (by decide : 2 ≠ 0) ha

@[simp]
theorem quotientSqProj_mk (θ : R →ₐ[A] B) (x : R) :
    quotientSqProj θ (Ideal.Quotient.mk _ x) = θ x := by
  dsimp only [quotientSqProj, Ideal.Quotient.liftₐ]
  exact Ideal.Quotient.lift_mk _ _ _

theorem quotientSqProj_surjective {θ : R →ₐ[A] B} (hθ : Function.Surjective θ) :
    Function.Surjective (quotientSqProj θ) :=
  fun b ↦ let ⟨x, hx⟩ := hθ b; ⟨Ideal.Quotient.mk _ x, hx⟩

/-- The kernel of `R ⧸ (ker θ)² → B` has square zero. -/
theorem ker_quotientSqProj_sq (θ : R →ₐ[A] B) :
    RingHom.ker (quotientSqProj θ).toRingHom ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two (RingHom.ker (quotientSqProj θ).toRingHom), Ideal.mul_le]
  intro a ha b hb
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact Ideal.mul_mem_mul
    (RingHom.mem_ker.mpr ((quotientSqProj_mk θ x).symm.trans (RingHom.mem_ker.mp ha)))
    (RingHom.mem_ker.mpr ((quotientSqProj_mk θ y).symm.trans (RingHom.mem_ker.mp hb)))

section Mul

variable (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) (μ : R) (hμ : θ μ = 0)

/-- For surjective `θ : R →ₐ[A] B` and `μ ∈ ker θ`, the map `B →+ R ⧸ (ker θ)²`, `θ x ↦ ⟦μ * x⟧`. -/
def quotientSqMul : B →+ R ⧸ RingHom.ker θ.toRingHom ^ 2 :=
  θ.toAddMonoidHom.liftOfSurjective hθ
    ⟨(Ideal.Quotient.mkₐ A (RingHom.ker θ.toRingHom ^ 2)).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft μ), fun _ hx ↦ by
      rw [AddMonoidHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (pow_two (RingHom.ker θ.toRingHom) ▸ Ideal.mul_mem_mul (RingHom.mem_ker.mpr hμ)
          (RingHom.mem_ker.mpr hx))⟩

@[simp]
theorem quotientSqMul_apply (x : R) :
    quotientSqMul θ hθ μ hμ (θ x) = Ideal.Quotient.mk _ (μ * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

@[simp]
theorem quotientSqProj_quotientSqMul (t : B) :
    quotientSqProj θ (quotientSqMul θ hθ μ hμ t) = 0 := by
  obtain ⟨x, rfl⟩ := hθ t
  rw [quotientSqMul_apply, quotientSqProj_mk, map_mul, hμ, zero_mul]

/-- Multiplication in `R ⧸ (ker θ)²` acts on `quotientSqMul` through `quotientSqProj`. -/
theorem mul_quotientSqMul (b : R ⧸ RingHom.ker θ.toRingHom ^ 2) (t : B) :
    b * quotientSqMul θ hθ μ hμ t = quotientSqMul θ hθ μ hμ (quotientSqProj θ b * t) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨y, rfl⟩ := hθ t
  rw [quotientSqProj_mk, ← map_mul, quotientSqMul_apply, quotientSqMul_apply, ← map_mul,
    mul_left_comm]

end Mul

/-- When `ker θ = (ξ)` with `ξ` regular, `quotientSqMul` for `ξ * τ` sends `a` to the class of
`ξ * y` if and only if `θ τ * a = θ y`. -/
theorem quotientSqMul_eq_mk_mul_iff {θ : R →ₐ[A] B} (hθ : Function.Surjective θ) {ξ τ : R}
    (hker : RingHom.ker θ.toRingHom = Ideal.span {ξ}) (hξ : IsRegular ξ) (y : R) (a : B) :
    quotientSqMul θ hθ (ξ * τ)
        (by rw [map_mul, RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self ξ),
          zero_mul]) a = Ideal.Quotient.mk _ (ξ * y) ↔ θ τ * a = θ y := by
  obtain ⟨x, rfl⟩ := hθ a
  rw [quotientSqMul_apply, Ideal.Quotient.eq, hker, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_two, mul_assoc, ← mul_sub, hξ.left.dvd_cancel_left,
    ← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_sub, map_mul, sub_eq_zero]

section Principal

variable (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) {ξ τ : R}
  (hker : RingHom.ker θ.toRingHom = Ideal.span {ξ}) (hξ : IsRegular ξ) (hτ : IsUnit (θ τ))

/-- If `θ : R →ₐ[A] B` is surjective with `ker θ = (ξ)` for a regular `ξ` and `IsUnit (θ τ)`,
then `R ⧸ (ker θ)²` is a square-zero extension of `B` by `B` over `A` via `ξ * τ`. -/
@[expose]
def ofPrincipalKer : SquareZeroExtension.{w} A B B where
  Ring := R ⧸ RingHom.ker θ.toRingHom ^ 2
  π := quotientSqProj θ
  π_surjective := quotientSqProj_surjective hθ
  ι := quotientSqMul θ hθ (ξ * τ)
    (by rw [map_mul, RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self ξ), zero_mul])
  ι_injective := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have h0 := (quotientSqMul_eq_mk_mul_iff (τ := τ) hθ hker hξ 0 a).mp
      (ha.trans (by rw [mul_zero, map_zero]))
    rw [map_zero] at h0
    exact hτ.mul_right_eq_zero.mp h0
  exact b := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨fun hr ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ quotientSqProj_quotientSqMul θ hθ (ξ * τ) _ a⟩
    have hr' : r ∈ Ideal.span {ξ} := hker ▸ RingHom.mem_ker.mpr hr
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hr'
    obtain ⟨u, hu⟩ := hτ
    refine ⟨(u⁻¹ : Bˣ) * θ y, (quotientSqMul_eq_mk_mul_iff hθ hker hξ y _).mpr ?_⟩
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  mul_ι := mul_quotientSqMul θ hθ (ξ * τ) _

@[simp]
theorem ofPrincipalKer_π : (ofPrincipalKer θ hθ hker hξ hτ).π = quotientSqProj θ := rfl

@[simp]
theorem ofPrincipalKer_ι_apply (x : R) :
    (ofPrincipalKer θ hθ hker hξ hτ).ι (θ x) = Ideal.Quotient.mk _ (ξ * τ * x) := by
  dsimp only [ofPrincipalKer]
  exact quotientSqMul_apply ..

end Principal

end TauCeti.SquareZeroExtension
