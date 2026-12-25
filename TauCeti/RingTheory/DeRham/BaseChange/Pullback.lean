/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.BaseChange

/-!
# Naturality of the base change of differential forms

The isomorphism `A' ⊗[A] Ωⁿ_(B/A) ≃ Ωⁿ_(B'/A')` for `B' = A' ⊗[A] B` commutes with pullback along
a homomorphism `f : B → C` of `A`-algebras and its base change `f' : B' → C'`.
-/

public section

namespace TauCeti.DeRham

open TensorProduct

variable {A A' B B' C C' : Type*} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [CommRing C] [CommRing C'] [Algebra A A'] [Algebra A B] [Algebra A B'] [Algebra A' B']
  [Algebra B B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra.IsPushout A A' B B']
  [Algebra A C] [Algebra A C'] [Algebra A' C'] [Algebra C C'] [IsScalarTower A A' C']
  [IsScalarTower A C C'] [Algebra.IsPushout A A' C C']

/-- **Base change of differential forms is natural** in the algebra. -/
theorem pullback_baseChangeEquiv (f : B →ₐ[A] C) (f' : B' →ₐ[A'] C')
    (h : ∀ b, f' (algebraMap B B' b) = algebraMap C C' (f b)) {n : ℕ} (x : A' ⊗[A] Forms A B n) :
    pullback f' n (baseChangeEquiv A A' B B' n x) =
      baseChangeEquiv A A' C C' n ((pullbackLinear f n).baseChange A' x) := by
  have H : pullbackLinear f' n ∘ₗ (baseChangeEquiv A A' B B' n).toLinearMap =
      (baseChangeEquiv A A' C C' n).toLinearMap ∘ₗ (pullbackLinear f n).baseChange A' :=
    baseChange_forms_hom_ext fun c v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
        pullbackLinear_apply, baseChangeEquiv_tmul_elementary, pullback_elementary, map_one,
        one_mul, h]
      congr 1
      exact funext fun i ↦ h (v i)
  simpa using LinearMap.congr_fun H x

end TauCeti.DeRham
