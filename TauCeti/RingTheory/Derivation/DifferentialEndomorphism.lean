/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# Endomorphisms of a ring with a derivation

Let `d : A → Ω` be a derivation. A *differential endomorphism* is an endomorphism `σ` of `A` with a
`σ`-semilinear map `dσ : Ω → Ω` of one-forms such that `dσ (d a) = d (σ a)`. The map `dσ` is part of
the data, because `σ` determines it only on the submodule that the image of `d` generates.

An example is the Frobenius lift `σ` of a Robba ring with the derivation `d/dt`. There
`dσ a = u * σ a`, where `u` is the derivative of `σ t`.

## Main definitions

* `TauCeti.DifferentialEndomorphism d`: the pairs `(σ, dσ)`.
* `TauCeti.DifferentialEndomorphism.ofDerivation`: for a derivation `∂ : A → A` with
  `∂ (σ a) = u * σ (∂ a)`, the pair with `dσ a = u * σ a`.
-/

public section

namespace TauCeti

/-- An endomorphism `σ` of the ring `A` together with a `σ`-semilinear map `dσ` on the target `Ω`
of the derivation `d : A → Ω` such that `dσ (d a) = d (σ a)`. -/
structure DifferentialEndomorphism {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] (d : Derivation R A Ω) where
  /-- The endomorphism `σ` of `A`. -/
  ringHom : A →+* A
  /-- The `σ`-semilinear map `dσ` on one-forms. -/
  formMap : Ω →ₛₗ[ringHom] Ω
  /-- The relation `dσ (d a) = d (σ a)`. -/
  formMap_d (a : A) : formMap (d a) = d (ringHom a)

attribute [simp] DifferentialEndomorphism.formMap_d

namespace DifferentialEndomorphism

/-- Two differential endomorphisms are equal if they agree on the ring and on the one-forms. -/
@[ext]
theorem ext {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid Ω]
    [Module A Ω] [Module R Ω] {d : Derivation R A Ω} {φ ψ : DifferentialEndomorphism d}
    (hring : ∀ a, φ.ringHom a = ψ.ringHom a) (hform : ∀ ω, φ.formMap ω = ψ.formMap ω) : φ = ψ := by
  obtain ⟨σ, f, _⟩ := φ
  obtain ⟨τ, g, _⟩ := ψ
  obtain rfl : σ = τ := RingHom.ext hring
  obtain rfl : f = g := LinearMap.ext hform
  rfl

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (D : Derivation R A A)
  (σ : A →+* A) (u : A) (h : ∀ a, D (σ a) = u * σ (D a))

/-- **The chain rule in one variable.** An endomorphism `σ` of `A` with `D (σ a) = u * σ (D a)` for
a derivation `D` of `A` is a differential endomorphism with `dσ a = u * σ a`. For `D = d/dt` the
element `u` is the derivative of `σ t`. -/
@[expose]
def ofDerivation : DifferentialEndomorphism D where
  ringHom := σ
  formMap := u • σ.toSemilinearMap
  formMap_d a := (h a).symm

@[simp]
theorem ofDerivation_ringHom : (ofDerivation D σ u h).ringHom = σ := (rfl)

@[simp]
theorem ofDerivation_formMap_apply (a : A) : (ofDerivation D σ u h).formMap a = u * σ a := (rfl)

end DifferentialEndomorphism

end TauCeti
