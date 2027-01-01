/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The constant coefficient and the change of coefficients

The change of coefficients `PowerSeries.mapAlgHom φ : R⟦X⟧ → S⟦X⟧` along a homomorphism `φ : R → S`
of algebras commutes with the evaluation at `X = 0`, on elements
(`PowerSeries.constantCoeff_mapAlgHom`) and as an equality of homomorphisms
(`PowerSeries.constantCoeffAlgHom_comp_mapAlgHom`).
-/

public section

namespace PowerSeries

variable {A R S : Type*} [CommSemiring A] [Semiring R] [Semiring S] [Algebra A R] [Algebra A S]

/-- The constant coefficient of the series with changed coefficients is the image of the constant
coefficient. -/
@[simp]
theorem constantCoeff_mapAlgHom (φ : R →ₐ[A] S) (f : R⟦X⟧) :
    constantCoeff (mapAlgHom φ f) = φ (constantCoeff f) := by
  simp [mapAlgHom_apply]

/-- Evaluation at `X = 0` commutes with the change of coefficients along a homomorphism. -/
@[simp]
theorem constantCoeffAlgHom_comp_mapAlgHom (φ : R →ₐ[A] S) :
    (constantCoeffAlgHom A).comp (mapAlgHom φ) = φ.comp (constantCoeffAlgHom A) :=
  AlgHom.ext fun f ↦ by simp

end PowerSeries
