/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.IntegralOrder.Basic
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.TensorProduct.Subalgebra

/-!
# Scalar extension of an order and of its ambient algebra

Let `R` be a domain with fraction field `F`, and `Λ` an `R`-order in an `F`-algebra `B`. Then `B` is
the scalar extension `F ⊗[R] Λ` of `Λ` (`Subalgebra.isBaseChange_val`), and for every `F`-algebra
`K` the scalar extensions `K ⊗[R] Λ` and `K ⊗[F] B` agree
(`TauCeti.IntegralOrder.IsOrder.baseChangeAlgEquiv`).
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

variable {R F B : Type*} [CommRing R] [Field F] [Ring B] [Algebra R F] [IsFractionRing R F]
  [Algebra F B] [Algebra R B] [IsScalarTower R F B] {Λ : Subalgebra R B}

/-- For an algebra `K` over the fraction field, an order and its ambient algebra have the same
scalar extension to `K`. -/
noncomputable def baseChangeAlgEquiv (hΛ : IsOrder F Λ) (K : Type*) [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] : K ⊗[R] Λ ≃ₐ[K] K ⊗[F] B :=
  (Algebra.TensorProduct.baseChangeTowerAlgEquiv R F Λ K).symm.trans
    (Algebra.TensorProduct.congr .refl (Λ.isBaseChange_val R⁰ hΛ.span_eq_top).algEquiv)

@[simp]
theorem baseChangeAlgEquiv_tmul (hΛ : IsOrder F Λ) {K : Type*} [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] (a : K) (x : Λ) :
    hΛ.baseChangeAlgEquiv K (a ⊗ₜ x) = a ⊗ₜ (x : B) := by
  simp [baseChangeAlgEquiv]

end TauCeti.IntegralOrder.IsOrder
