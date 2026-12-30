/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.RingTheory.IntegralClosure.TensorProduct

/-!
# Finiteness of integral closures in algebraic algebras

Let `K` be the fraction field of `A`, and `L` a commutative algebraic `K`-algebra with a compatible
`A`-algebra structure. If `L` is infinite-dimensional over `K`, its integral closure over `A`
is neither finite as an `A`-module nor of finite type as an `A`-algebra.
-/

public section

namespace TauCeti

variable {A K L : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L]

/-- If the algebraic algebra `L` over the fraction field `K` of `A` is infinite-dimensional over
`K`, the integral closure of `A` in `L` is not a finite `A`-module. -/
theorem not_finite_integralClosure_of_not_finite (hL : ¬ Module.Finite K L) :
    ¬ Module.Finite A (integralClosure A L) := by
  intro hModule
  have hGenerators : (integralClosure A L).toSubmodule.FG := Module.Finite.iff_fg.mp hModule
  have hSpan : (Submodule.span K ((integralClosure A L).toSubmodule : Set L)).FG := hGenerators.span
  rw [Subalgebra.coe_toSubmodule, span_integralClosure_eq_top] at hSpan
  exact hL ⟨hSpan⟩

/-- If the algebraic algebra `L` over the fraction field `K` of `A` is infinite-dimensional over
`K`, the integral closure of `A` in `L` is not of finite type over `A`. -/
theorem not_finiteType_integralClosure_of_not_finite (hL : ¬ Module.Finite K L) :
    ¬ Algebra.FiniteType A (integralClosure A L) := fun hType ↦
  not_finite_integralClosure_of_not_finite hL (Algebra.IsIntegral.finite (h' := hType))

end TauCeti
