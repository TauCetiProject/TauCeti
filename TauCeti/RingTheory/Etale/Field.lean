/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field

/-!
# Finite separable algebras over a field are étale

Mathlib's `Algebra.FormallyEtale.of_formallyUnramified_of_field` shows that a formally unramified
algebra of finite type over a field is formally étale. This file shows that a finite algebra `L`
over a field `K` in which every element is separable is étale (`Algebra.Etale.of_isSeparable`);
`L` need not be a field, so this covers finite products of finite separable field extensions.
-/

public section

namespace Algebra.Etale

open Polynomial in
/-- **A finite separable algebra over a field is étale.** Here `L` is any commutative
`K`-algebra, finite as a `K`-module, in which every element is separable over `K`. -/
theorem of_isSeparable (K L : Type*) [Field K] [CommRing L] [Algebra K L] [Module.Finite K L]
    [Algebra.IsSeparable K L] : Algebra.Etale K L := by
  have : FormallyUnramified K L := by
    -- Two lifts `f₁, f₂` of the same map to a square-zero quotient agree on each `x`: expanding
    -- the minimal polynomial `p` of `x` at `f₂ x + (f₁ x - f₂ x)` gives
    -- `p'(f₂ x) * (f₁ x - f₂ x) = 0`, and `p'(x)` is a unit because `p` is separable.
    rw [FormallyUnramified.iff_comp_injective]
    intro B _ _ I hI f₁ f₂ e
    ext x
    have hsub : f₁ x - f₂ x ∈ I := by
      simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using congr($e x)
    have hsep : IsCoprime (minpoly K x) (derivative (minpoly K x)) :=
      Algebra.IsSeparable.isSeparable K x
    have hunit : IsUnit (aeval x (derivative (minpoly K x))) := by
      simpa [isCoprime_zero_left] using hsep.map (aeval x).toRingHom
    have := eval_add_of_sq_eq_zero ((minpoly K x).map (algebraMap K B)) (f₂ x)
      (f₁ x - f₂ x) (show (f₁ x - f₂ x) ^ 2 ∈ ⊥ from hI ▸ Ideal.pow_mem_pow hsub 2)
    simp only [add_sub_cancel, eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero,
      derivative_map, zero_add] at this
    rwa [eq_comm, (hunit.map f₂).mul_right_eq_zero, sub_eq_zero] at this
  exact ⟨.of_formallyUnramified_of_field K L, FinitePresentation.of_finiteType.mp inferInstance⟩

end Algebra.Etale
