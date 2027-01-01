/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.IntegralOrder.Basic
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Scalar extension of an order and of its ambient algebra

Let `R` be a domain with fraction field `F`, and `Λ` an `R`-order in an `F`-algebra `B`. Then `B` is
the scalar extension `F ⊗[R] Λ` of `Λ` (`TauCeti.IntegralOrder.IsOrder.fractionAlgEquiv`), and for
every `F`-algebra `K` the scalar extensions `K ⊗[R] Λ` and `K ⊗[F] B` agree
(`TauCeti.IntegralOrder.IsOrder.baseChangeAlgEquiv`).
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

variable {R F B : Type*} [CommRing R] [Field F] [Ring B] [Algebra R F] [IsFractionRing R F]
  [Algebra F B] [Algebra R B] [IsScalarTower R F B] {Λ : Subalgebra R B}

/-- The inclusion of an order in its ambient algebra is an extension of scalars to the fraction
field. -/
theorem isBaseChange_subtype (hΛ : IsOrder F Λ) :
    IsBaseChange F (Subalgebra.toSubmodule Λ).subtype :=
  (isLocalizedModule_iff_isBaseChange R⁰ F _).mp <|
    (Subalgebra.toSubmodule Λ).isLocalizedModule_subtype_of_span_eq_top R⁰ hΛ.span_eq_top

/-- An algebra is the scalar extension to the fraction field of every order in it. -/
noncomputable def fractionAlgEquiv (hΛ : IsOrder F Λ) : F ⊗[R] Λ ≃ₐ[F] B :=
  AlgEquiv.ofLinearEquiv hΛ.isBaseChange_subtype.equiv <|
    LinearMap.map_mul_of_map_mul_tmul fun a b x y ↦ by
      simp [smul_smul, mul_comm a b]

@[simp]
theorem fractionAlgEquiv_tmul (hΛ : IsOrder F Λ) (a : F) (x : Λ) :
    hΛ.fractionAlgEquiv (a ⊗ₜ x) = a • (x : B) :=
  hΛ.isBaseChange_subtype.equiv_tmul a x

/-- For an algebra `K` over the fraction field, an order and its ambient algebra have the same
scalar extension to `K`. -/
noncomputable def baseChangeAlgEquiv (hΛ : IsOrder F Λ) (K : Type*) [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] : K ⊗[R] Λ ≃ₐ[K] K ⊗[F] B :=
  (Algebra.TensorProduct.baseChangeTowerAlgEquiv R F Λ K).symm.trans
    (Algebra.TensorProduct.congr .refl hΛ.fractionAlgEquiv)

@[simp]
theorem baseChangeAlgEquiv_tmul (hΛ : IsOrder F Λ) {K : Type*} [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] (a : K) (x : Λ) :
    hΛ.baseChangeAlgEquiv K (a ⊗ₜ x) = a ⊗ₜ (x : B) := by
  simp [baseChangeAlgEquiv]

end TauCeti.IntegralOrder.IsOrder
