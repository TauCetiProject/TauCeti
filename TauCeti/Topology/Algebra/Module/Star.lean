/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.Star

/-!
# Continuity of real and imaginary parts in complex star modules

In a topological complex star module `A`, the Cartesian decomposition `a = ℜ a + I • ℑ a` uses
the real and imaginary part maps `realPart : A →ₗ[ℝ] selfAdjoint A` and
`imaginaryPart : A →ₗ[ℝ] selfAdjoint A`. Since `realPart = selfAdjointPart ℝ` and
`imaginaryPart` is `skewAdjointPart ℝ` followed by multiplication by `-I`, both are continuous.

## Main results

* `continuous_realPart`: `realPart` is continuous on a topological complex star module.
* `continuous_imaginaryPart`: `imaginaryPart` is continuous on a topological complex star module.
-/

public section

section ComplexStarModule

variable (A : Type*) [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  [TopologicalSpace A]

/-- The real part map `ℜ : A → selfAdjoint A` on a topological complex star module is
continuous. -/
@[fun_prop]
theorem continuous_realPart [ContinuousAdd A] [ContinuousStar A] [ContinuousConstSMul ℝ A] :
    Continuous (realPart (A := A)) :=
  continuous_selfAdjointPart ℝ A

/-- The imaginary part map `ℑ : A → selfAdjoint A` on a topological complex star module is
continuous. -/
@[fun_prop]
theorem continuous_imaginaryPart [ContinuousSub A] [ContinuousStar A] [ContinuousConstSMul ℂ A] :
    Continuous (imaginaryPart (A := A)) :=
  haveI : ContinuousConstSMul ℝ A := IsScalarTower.continuousConstSMul ℝ ℂ A
  ((continuous_const_smul (-Complex.I)).comp
    (continuous_subtypeVal.comp (continuous_skewAdjointPart ℝ A))).subtype_mk _

end ComplexStarModule
