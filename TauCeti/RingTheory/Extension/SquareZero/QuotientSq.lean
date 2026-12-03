/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.Extension.SquareZero.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Square-zero extensions from quotients by squared kernels

For a surjective `A`-algebra map `θ : R →ₐ[A] B` of commutative rings and `μ ∈ ker θ`,
multiplication by `μ` descends to an additive map `B →+ R ⧸ (ker θ)²` compatible with the
projection `θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B`. When `ker θ = Ideal.span {ξ}` with `ξ`
regular and `IsUnit (θ τ)`, multiplication by `ξ * τ` identifies `B` with the kernel, assembling
`R ⧸ (ker θ)²` into a `TauCeti.SquareZeroExtension A B B`.

## Main definitions and results

* `AlgHom.kerSquareMul`, `AlgHom.kerSquareMul_apply`, `AlgHom.kerSquareLift_kerSquareMul`,
  `AlgHom.mul_kerSquareMul`: for surjective `θ : R →ₐ[A] B` and `μ ∈ ker θ`, the additive map
  `B →+ R ⧸ (ker θ)²` induced by multiplication by `μ`.
* `AlgHom.map_mul_eq_zero_of_ker_eq_span`, `AlgHom.mk_mul_eq_mk_mul_iff`,
  `AlgHom.kerSquareMul_eq_mk_mul_iff`: kernel-generator characterization of `AlgHom.kerSquareMul`
  when `ker θ = Ideal.span {ξ}` with `ξ` regular.
* `TauCeti.SquareZeroExtension.ofPrincipalKer`, `ofPrincipalKer_π`, `ofPrincipalKer_ι_apply`: the
  `SquareZeroExtension A B B` on `R ⧸ (ker θ)²` for a surjective `θ` with principal regular kernel
  `Ideal.span {ξ}` and `IsUnit (θ τ)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/HodgeTate/GenericFibre.lean` (`New.Variety.thickeningOver.mulMu`,
`New.Variety.thickeningOver.mulMu_proj_mul`, `New.Variety.thickeningOver.exact_mulMu_proj`).
-/

public section

noncomputable section

universe u v w

namespace AlgHom

variable {A : Type u} {R : Type w} {B : Type v} [CommRing A] [CommRing R] [CommRing B]
  [Algebra A R] [Algebra A B]

section Mul

variable (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) (μ : R) (hμ : θ μ = 0)

/-- For surjective `θ : R →ₐ[A] B` and `μ ∈ ker θ`, the map `B →+ R ⧸ (ker θ)²`, `θ x ↦ ⟦μ * x⟧`. -/
def kerSquareMul : B →+ R ⧸ RingHom.ker (θ : R →+* B) ^ 2 :=
  θ.toAddMonoidHom.liftOfSurjective hθ
    ⟨(Ideal.Quotient.mkₐ A (RingHom.ker (θ : R →+* B) ^ 2)).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft μ), fun _ hx ↦ by
      rw [AddMonoidHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (pow_two (RingHom.ker (θ : R →+* B)) ▸ Ideal.mul_mem_mul (RingHom.mem_ker.mpr hμ)
          (RingHom.mem_ker.mpr hx))⟩

@[simp]
theorem kerSquareMul_apply (x : R) :
    θ.kerSquareMul hθ μ hμ (θ x) = Ideal.Quotient.mk _ (μ * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- The image of `kerSquareMul` lies in the kernel of `AlgHom.kerSquareLift`. -/
theorem kerSquareLift_kerSquareMul (t : B) :
    θ.kerSquareLift (θ.kerSquareMul hθ μ hμ t) = 0 := by
  obtain ⟨x, rfl⟩ := hθ t
  rw [kerSquareMul_apply]
  exact (AlgHom.kerSquareLift_mk θ (μ * x)).trans (by rw [map_mul, hμ, zero_mul])

/-- Multiplication in `R ⧸ (ker θ)²` acts on `kerSquareMul` through `AlgHom.kerSquareLift`. -/
theorem mul_kerSquareMul (b : R ⧸ RingHom.ker (θ : R →+* B) ^ 2) (t : B) :
    b * θ.kerSquareMul hθ μ hμ t = θ.kerSquareMul hθ μ hμ (θ.kerSquareLift b * t) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨y, rfl⟩ := hθ t
  have hx : θ.kerSquareLift (Ideal.Quotient.mk (RingHom.ker (θ : R →+* B) ^ 2) x) = θ x :=
    AlgHom.kerSquareLift_mk θ x
  rw [hx, ← map_mul, kerSquareMul_apply, kerSquareMul_apply, ← map_mul, mul_left_comm]

end Mul

/-- If `ker θ = (ξ)`, then `θ` annihilates every multiple `ξ * τ`. -/
theorem map_mul_eq_zero_of_ker_eq_span {θ : R →ₐ[A] B} {ξ : R}
    (hker : RingHom.ker θ = Ideal.span {ξ}) (τ : R) : θ (ξ * τ) = 0 := by
  rw [map_mul, RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self ξ), zero_mul]

/-- When `ker θ = (ξ)` with `ξ` regular, `ξ * x` and `ξ * y` have the same image in
`R ⧸ (ker θ)²` if and only if `θ x = θ y`. -/
theorem mk_mul_eq_mk_mul_iff {θ : R →ₐ[A] B} {ξ : R}
    (hker : RingHom.ker θ = Ideal.span {ξ}) (hξ : IsRegular ξ) (x y : R) :
    Ideal.Quotient.mk (RingHom.ker (θ : R →+* B) ^ 2) (ξ * x) =
      Ideal.Quotient.mk _ (ξ * y) ↔ θ x = θ y := by
  have hsub : Ideal.Quotient.mk (RingHom.ker (θ : R →+* B) ^ 2) (ξ * x) =
      Ideal.Quotient.mk _ (ξ * y) ↔ ξ ∣ x - y := by
    rw [Ideal.Quotient.eq, RingHom.ker_coe_toRingHom, hker, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two, ← mul_sub, hξ.left.dvd_cancel_left]
  rw [hsub, ← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- When `ker θ = (ξ)` with `ξ` regular, `kerSquareMul` for `ξ * τ` sends `a` to the class of
`ξ * y` if and only if `θ τ * a = θ y`. -/
theorem kerSquareMul_eq_mk_mul_iff {θ : R →ₐ[A] B} (hθ : Function.Surjective θ) {ξ τ : R}
    (hker : RingHom.ker θ = Ideal.span {ξ}) (hξ : IsRegular ξ) (y : R) (a : B) :
    θ.kerSquareMul hθ (ξ * τ) (θ.map_mul_eq_zero_of_ker_eq_span hker τ) a =
      Ideal.Quotient.mk _ (ξ * y) ↔ θ τ * a = θ y := by
  obtain ⟨x, rfl⟩ := hθ a
  rw [kerSquareMul_apply, mul_assoc, mk_mul_eq_mk_mul_iff hker hξ, map_mul]

end AlgHom

namespace TauCeti.SquareZeroExtension

variable {A : Type u} {R : Type w} {B : Type v} [CommRing A] [CommRing R] [CommRing B]
  [Algebra A R] [Algebra A B]

section Principal

variable (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) {ξ τ : R}
  (hker : RingHom.ker θ = Ideal.span {ξ}) (hξ : IsRegular ξ) (hτ : IsUnit (θ τ))

/-- If `θ : R →ₐ[A] B` is surjective with `ker θ = (ξ)` for a regular `ξ` and `IsUnit (θ τ)`,
then `R ⧸ (ker θ)²` is a square-zero extension of `B` by `B` over `A` via `ξ * τ`. -/
@[expose]
def ofPrincipalKer : SquareZeroExtension.{w} A B B where
  Ring := R ⧸ RingHom.ker (θ : R →+* B) ^ 2
  π := θ.kerSquareLift
  π_surjective := Ideal.Quotient.lift_surjective_of_surjective _ _ hθ
  ι := θ.kerSquareMul hθ (ξ * τ) (θ.map_mul_eq_zero_of_ker_eq_span hker τ)
  ι_injective := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have h0 := (AlgHom.kerSquareMul_eq_mk_mul_iff (τ := τ) hθ hker hξ 0 a).mp
      (ha.trans (by rw [mul_zero, map_zero]))
    rw [map_zero] at h0
    exact hτ.mul_right_eq_zero.mp h0
  exact b := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨fun hr ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ θ.kerSquareLift_kerSquareMul hθ (ξ * τ) _ a⟩
    have hr' : r ∈ Ideal.span {ξ} := hker ▸ RingHom.mem_ker.mpr hr
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hr'
    obtain ⟨u, hu⟩ := hτ
    refine ⟨(u⁻¹ : Bˣ) * θ y, (AlgHom.kerSquareMul_eq_mk_mul_iff hθ hker hξ y _).mpr ?_⟩
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  mul_ι := θ.mul_kerSquareMul hθ (ξ * τ) _

@[simp]
theorem ofPrincipalKer_π : (ofPrincipalKer θ hθ hker hξ hτ).π = θ.kerSquareLift := rfl

@[simp]
theorem ofPrincipalKer_ι_apply (x : R) :
    (ofPrincipalKer θ hθ hker hξ hτ).ι (θ x) = Ideal.Quotient.mk _ (ξ * τ * x) := by
  dsimp only [ofPrincipalKer]
  exact θ.kerSquareMul_apply ..

end Principal

end TauCeti.SquareZeroExtension
